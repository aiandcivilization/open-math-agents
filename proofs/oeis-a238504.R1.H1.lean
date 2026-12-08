import OMAReductions.R_oeis_a238504_R1

/-!
Kernel-verified finite-range proof for `oeis-a238504.R1.H1` (`3 ≤ n ≤ 1000`).
Proves `isPrime6 k = true ↔ k.Prime`, relates `countPrimesAux` to `Nat.primeCounting'`,
verifies all required `π` checkpoints across 16 contiguous segments up to `157501`,
and checks all 998 minimal-prime witnesses via `decide +kernel`.
-/

namespace A238504H1

open OMA.S_oeis_a238504

private lemma set_finite (n : ℕ) : {t : ℕ | P n t}.Finite := by
  have hsub : {t : ℕ | P n t} ⊆ (Finset.range (n + 1) : Set ℕ) :=
    fun t ⟨_, hle, _⟩ => Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  exact (Finset.finite_toSet _).subset hsub

private def noDiv6 (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d =>
    Nat.blt p (d * d) ||
      (!(Nat.beq (p % d) 0) &&
        (Nat.blt p ((d + 2) * (d + 2)) ||
          (!(Nat.beq (p % (d + 2)) 0) && noDiv6 p f (d + 6))))

private lemma noDiv6_sound (p : ℕ) (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0) :
    ∀ f d, d % 6 = 5 → noDiv6 p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d _ h; simp [noDiv6] at h
  | succ f ih =>
    intro d hd6 h m hdm hmm hdvd
    simp only [noDiv6, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    rcases h with hlt | ⟨hnd1, hrest⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases hrest with hlt2 | ⟨hnd2, hrec⟩
      · have hmlt : m < d + 2 := by
          by_contra hmge
          have hge : d + 2 ≤ m := by omega
          have : (d + 2) * (d + 2) ≤ m * m := Nat.mul_le_mul hge hge
          omega
        rcases (show m = d ∨ m = d + 1 by omega) with rfl | rfl
        · have : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [this] at hnd1
        · have hdvd2 : 2 ∣ p := Nat.dvd_trans ⟨(d + 1) / 2, by omega⟩ hdvd
          exact hp2 (Nat.mod_eq_zero_of_dvd hdvd2)
      · by_cases hm6 : d + 6 ≤ m
        · exact ih (d + 6) (by omega) hrec m hm6 hmm hdvd
        · rcases (show m = d ∨ m = d + 1 ∨ m = d + 2 ∨ m = d + 3 ∨ m = d + 4 ∨ m = d + 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · have : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [this] at hnd1
          · have hdvd2 : 2 ∣ p := Nat.dvd_trans ⟨(d + 1) / 2, by omega⟩ hdvd
            exact hp2 (Nat.mod_eq_zero_of_dvd hdvd2)
          · have : p % (d + 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [this] at hnd2
          · have hdvd2 : 2 ∣ p := Nat.dvd_trans ⟨(d + 3) / 2, by omega⟩ hdvd
            exact hp2 (Nat.mod_eq_zero_of_dvd hdvd2)
          · have hdvd3 : 3 ∣ p := Nat.dvd_trans ⟨(d + 4) / 3, by omega⟩ hdvd
            exact hp3 (Nat.mod_eq_zero_of_dvd hdvd3)
          · have hdvd2 : 2 ∣ p := Nat.dvd_trans ⟨(d + 5) / 2, by omega⟩ hdvd
            exact hp2 (Nat.mod_eq_zero_of_dvd hdvd2)

private lemma noDiv6_complete (p : ℕ) (hp : p.Prime) :
    ∀ f d, 5 ≤ d → p < d + 6 * f → 0 < f → noDiv6 p f d = true := by
  intro f
  induction f with
  | zero => intro d _ _ hf; omega
  | succ f ih =>
    intro d hd5 hlt _
    unfold noDiv6
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq]
    by_cases h1 : p < d * d
    · exact Or.inl h1
    right
    have hdlt : d < p := by nlinarith
    have hnd1 : Nat.beq (p % d) 0 = false := by
      refine Bool.eq_false_iff.mpr fun h0 => ?_
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
    refine ⟨hnd1, ?_⟩
    by_cases h2 : p < (d + 2) * (d + 2)
    · exact Or.inl h2
    right
    have hd2lt : d + 2 < p := by nlinarith
    have hnd2 : Nat.beq (p % (d + 2)) 0 = false := by
      refine Bool.eq_false_iff.mpr fun h0 => ?_
      have hdvd : d + 2 ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)
      rcases hp.eq_one_or_self_of_dvd (d + 2) hdvd with h | h <;> omega
    refine ⟨hnd2, ?_⟩
    have hfpos : 0 < f := by
      by_contra hf0
      have hfz : f = 0 := by omega
      subst hfz
      have hsq : d + 6 ≤ (d + 2) * (d + 2) := by nlinarith
      omega
    exact ih (d + 6) (by omega) (by omega) hfpos

private def isPrime6 (p : ℕ) : Bool :=
  p == 2 || p == 3 || (Nat.ble 5 p && !(Nat.beq (p % 2) 0) && !(Nat.beq (p % 3) 0) && noDiv6 p p 5)

private lemma isPrime6_sound (p : ℕ) (h : isPrime6 p = true) : p.Prime := by
  simp only [isPrime6, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq,
    beq_iff_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hp5, hp2⟩, hp3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · have hp2' : p % 2 ≠ 0 := fun h0 => by simp [h0] at hp2
    have hp3' : p % 3 ≠ 0 := fun h0 => by simp [h0] at hp3
    by_contra hnp
    have hmp := Nat.minFac_prime (by omega : p ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_ge2 : 2 ≤ p.minFac := hmp.two_le
    have hne2 : p.minFac ≠ 2 := fun h2 => hp2' (Nat.mod_eq_zero_of_dvd (h2 ▸ Nat.minFac_dvd p))
    have hne3 : p.minFac ≠ 3 := fun h3 => hp3' (Nat.mod_eq_zero_of_dvd (h3 ▸ Nat.minFac_dvd p))
    have hne4 : p.minFac ≠ 4 := fun h4 => by
      have hd4 : 4 ∣ p := h4 ▸ Nat.minFac_dvd p
      exact hp2' (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨2, rfl⟩ hd4))
    exact noDiv6_sound p hp2' hp3' p 5 rfl hnd p.minFac (by omega) (by simpa [sq] using hsq)
      (Nat.minFac_dvd p)

private lemma isPrime6_complete {p : ℕ} (hp : p.Prime) : isPrime6 p = true := by
  unfold isPrime6
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq]
  rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
    have h2 := hp.two_le
    by_cases hp4 : p = 4
    · subst hp4; exact absurd hp (by decide)
    · omega) with rfl | rfl | hp5
  · left; left; rfl
  · left; right; rfl
  · right
    have hp2 : Nat.beq (p % 2) 0 = false := by
      refine Bool.eq_false_iff.mpr fun h0 => ?_
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
    have hp3 : Nat.beq (p % 3) 0 = false := by
      refine Bool.eq_false_iff.mpr fun h0 => ?_
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
    exact ⟨⟨⟨hp5, hp2⟩, hp3⟩, noDiv6_complete p hp p 5 le_rfl (by omega) (by omega)⟩

private lemma isPrime6_iff {p : ℕ} : isPrime6 p = true ↔ p.Prime :=
  ⟨isPrime6_sound p, isPrime6_complete⟩

private def countPrimesAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, k, acc => countPrimesAux f (k + 1) (if isPrime6 k then acc + 1 else acc)

private lemma countPrimesAux_spec (b a acc : ℕ) :
    countPrimesAux b a acc + Nat.primeCounting' a = Nat.primeCounting' (a + b) + acc := by
  induction b generalizing a acc with
  | zero => simp [countPrimesAux, Nat.add_comm]
  | succ b ih =>
    simp only [countPrimesAux]
    have hsucc : Nat.primeCounting' (a + 1) =
        Nat.primeCounting' a + if a.Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime a
    rw [show a + (b + 1) = a + 1 + b by omega]
    by_cases hp : a.Prime
    · have ht : isPrime6 a = true := isPrime6_iff.mpr hp
      have ih' := ih (a + 1) (acc + 1)
      simp only [ht, ↓reduceIte]
      rw [hsucc, if_pos hp] at ih'
      omega
    · have hf : isPrime6 a = false := Bool.eq_false_iff.mpr fun h => hp (isPrime6_iff.mp h)
      have ih' := ih (a + 1) acc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [hsucc, if_neg hp] at ih'
      omega

private def checkSegs (a piA : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (len, piB) :: rest =>
    Nat.beq (countPrimesAux len a piA) piB && checkSegs (a + len) piB rest

private def segEnd (a piA : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (a, piA)
  | (len, piB) :: rest => segEnd (a + len) piB rest

private def segCheck (a piA aEnd piEnd : ℕ) (segs : List (ℕ × ℕ)) : Bool :=
  checkSegs a piA segs && (Nat.beq (segEnd a piA segs).1 aEnd && Nat.beq (segEnd a piA segs).2 piEnd)

private lemma checkSegs_end : ∀ segs a piA,
    checkSegs a piA segs = true → Nat.primeCounting' a = piA →
    Nat.primeCounting' (segEnd a piA segs).1 = (segEnd a piA segs).2
  | [], _, _, _, hpi => hpi
  | (len, piB) :: rest, a, piA, h, hpi => by
    simp only [checkSegs, Bool.and_eq_true] at h
    have hcnt := Nat.eq_of_beq_eq_true h.1
    have hspec := countPrimesAux_spec len a piA
    have hpiB : Nat.primeCounting' (a + len) = piB := by omega
    exact checkSegs_end rest (a + len) piB h.2 hpiB

private lemma segCheck_left {a piA aEnd piEnd : ℕ} {segs : List (ℕ × ℕ)}
    (h : segCheck a piA aEnd piEnd segs = true) : checkSegs a piA segs = true := by
  simp only [segCheck, Bool.and_eq_true] at h
  exact h.1

private lemma segCheck_end {a piA aEnd piEnd : ℕ} {segs : List (ℕ × ℕ)}
    (h : segCheck a piA aEnd piEnd segs = true) (hpi : Nat.primeCounting' a = piA) :
    Nat.primeCounting' aEnd = piEnd := by
  simp only [segCheck, Bool.and_eq_true] at h
  have hend := checkSegs_end segs a piA h.1 hpi
  rw [Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2] at hend
  exact hend

private def segMem (a : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | (len, piB) :: rest, pos, val =>
    (Nat.beq (a + len) pos && Nat.beq piB val) || segMem (a + len) rest pos val

private lemma segMem_sound : ∀ segs a piA pos val,
    checkSegs a piA segs = true → Nat.primeCounting' a = piA →
    segMem a segs pos val = true → Nat.primeCounting' pos = val
  | [], _, _, _, _, _, _, h => by simp [segMem] at h
  | (len, piB) :: rest, a, piA, pos, val, hc, hpi, hm => by
    simp only [checkSegs, Bool.and_eq_true] at hc
    have hcnt := Nat.eq_of_beq_eq_true hc.1
    have hspec := countPrimesAux_spec len a piA
    have hpiB : Nat.primeCounting' (a + len) = piB := by omega
    simp only [segMem, Bool.or_eq_true, Bool.and_eq_true] at hm
    rcases hm with ⟨hpos, hval⟩ | hm'
    · have h1 := Nat.eq_of_beq_eq_true hpos
      have h2 := Nat.eq_of_beq_eq_true hval
      rw [← h1, ← h2]
      exact hpiB
    · exact segMem_sound rest (a + len) piB pos val hc.2 hpiB hm'

private def segs0 : List (ℕ × ℕ) := [
  (4, 2), (1, 2), (1, 3), (1, 3), (1, 4), (1, 4), (1, 4), (1, 4),
  (1, 5), (1, 5), (1, 6), (1, 6), (1, 6), (1, 6), (1, 7), (1, 7),
  (13, 11), (1, 11), (1, 11), (1, 11), (1, 11), (1, 11), (1, 12), (1, 12),
  (1, 12), (1, 12), (1, 13), (1, 13), (17, 17), (1, 17), (1, 18), (1, 18),
  (1, 18), (1, 18), (1, 18), (1, 18), (1, 19), (1, 19), (1, 19), (1, 19),
  (13, 23), (1, 23), (1, 23), (1, 23), (1, 23), (1, 23), (21, 29), (1, 29),
  (1, 29), (1, 29), (15, 31), (1, 31), (1, 31), (1, 31), (1, 32), (1, 32),
  (1, 32), (1, 32), (1, 32), (1, 32), (1, 33), (1, 33), (1, 34), (1, 34),
  (1, 34), (1, 34), (1, 34), (1, 34), (1, 34), (1, 34), (1, 34), (1, 34),
  (1, 35), (1, 35), (1, 36), (1, 36), (1, 36), (1, 36), (1, 36), (1, 36),
  (1, 37), (1, 37), (1, 37), (1, 37), (1, 37), (1, 37), (17, 41), (1, 41),
  (1, 42), (1, 42), (1, 42), (1, 42), (1, 42), (1, 42), (1, 42), (1, 42),
  (1, 42), (1, 42), (1, 43), (1, 43), (19, 47), (1, 47), (1, 47), (1, 47),
  (1, 47), (1, 47), (1, 47), (1, 47), (1, 47), (1, 47), (1, 47), (1, 47),
  (19, 53), (1, 53), (1, 53), (1, 53), (1, 53), (1, 53), (1, 53), (1, 53),
  (1, 53), (1, 53), (27, 59), (1, 59), (1, 59), (1, 59), (1, 60), (1, 60),
  (1, 61), (1, 61), (2, 61), (2, 61), (1, 61), (1, 61), (1, 61), (1, 61),
  (39, 67), (1, 67), (1, 67), (1, 67), (1, 67), (1, 67), (1, 68), (1, 68),
  (1, 68), (1, 68), (1, 68), (1, 68), (1, 68), (1, 68), (1, 68), (1, 68),
  (1, 69), (1, 69), (1, 70), (1, 70), (1, 70), (1, 70), (2, 71), (1, 71),
  (2, 71), (1, 71), (9, 73), (1, 73), (1, 73), (1, 73), (1, 73), (1, 73),
  (29, 79), (1, 79), (29, 83), (1, 83), (1, 84), (1, 84), (1, 84), (1, 84),
  (1, 84), (1, 84), (1, 85), (1, 85), (1, 85), (1, 85), (1, 86), (1, 86),
  (1, 86), (1, 86), (1, 86), (1, 86), (1, 87), (1, 87), (1, 87), (1, 87),
  (1, 87), (1, 87), (1, 87), (1, 87), (1, 88), (1, 88), (1, 88), (1, 88),
  (1, 89), (1, 89), (37, 95)
]

private theorem segOk0 : segCheck 0 0 500 95 segs0 = true := by decide +kernel

private def segs1 : List (ℕ × ℕ) := [
  (11, 97), (1, 97), (1, 97), (4, 97), (1, 97), (1, 97), (29, 101), (1, 101),
  (1, 101), (1, 101), (15, 103), (1, 103), (21, 107), (2, 107), (1, 107), (1, 107),
  (8, 109), (1, 109), (1, 110), (1, 110), (1, 110), (1, 110), (1, 110), (1, 110),
  (1, 111), (1, 111), (1, 111), (1, 111), (1, 111), (1, 111), (1, 112), (1, 112),
  (1, 112), (1, 112), (1, 113), (1, 113), (91, 127), (1, 127), (1, 127), (1, 127),
  (1, 127), (1, 127), (1, 127), (1, 127), (1, 127), (1, 127), (1, 128), (1, 128),
  (1, 128), (1, 128), (1, 128), (1, 128), (1, 128), (1, 128), (1, 129), (1, 129),
  (1, 129), (1, 129), (1, 129), (1, 129), (1, 130), (1, 130), (1, 130), (1, 130),
  (1, 130), (1, 130), (4, 131), (31, 137), (1, 137), (1, 137), (1, 137), (1, 137),
  (2, 137), (1, 137), (1, 137), (2, 137), (2, 137), (12, 139), (2, 139), (2, 139),
  (1, 139), (1, 139), (1, 139), (3, 139), (1, 139), (70, 151), (1, 151), (1, 151),
  (39, 157), (1, 157), (1, 157), (1, 157), (1, 157), (1, 157), (1, 157), (1, 157),
  (1, 157), (1, 157), (1, 158), (1, 158), (1, 158), (1, 158), (1, 158), (1, 158),
  (1, 158), (1, 158), (1, 159), (1, 159), (1, 159), (1, 159), (1, 160), (1, 160),
  (1, 160), (1, 160), (1, 160), (1, 160), (1, 161), (1, 161), (1, 161), (1, 161),
  (1, 161), (1, 161), (1, 162), (1, 162), (1, 162), (1, 162), (1, 162), (1, 162),
  (1, 162), (1, 162), (1, 162), (1, 162), (1, 162), (1, 162), (1, 162), (1, 162),
  (66, 173), (31, 179), (1, 179), (1, 179), (1, 179), (1, 179), (1, 179), (2, 180),
  (2, 180), (2, 180), (2, 180), (2, 180), (2, 180), (2, 180), (2, 180), (2, 180),
  (1, 181), (2, 181), (65, 191), (2, 191), (2, 191), (1, 191), (1, 191), (1, 191),
  (1, 191), (2, 192), (2, 192), (2, 192), (2, 192), (3, 193), (2, 193), (2, 193),
  (2, 193), (22, 197), (1, 197), (1, 197), (1, 197), (1, 197), (15, 199), (2, 199),
  (75, 211), (1, 211), (1, 211), (1, 211), (2, 212), (2, 213), (2, 213), (2, 214),
  (2, 214), (2, 214), (2, 214), (2, 214), (2, 214), (2, 215), (2, 216), (2, 216),
  (2, 216), (2, 217), (2, 217), (2, 217), (2, 217), (2, 217), (2, 217), (2, 217),
  (2, 217), (2, 217), (2, 217), (2, 217), (2, 217), (2, 217), (2, 217), (2, 217),
  (2, 217), (2, 217), (2, 218), (2, 218), (2, 218), (2, 219), (2, 219), (2, 219),
  (2, 220), (2, 220), (2, 220), (2, 220), (2, 221), (2, 221), (2, 221), (2, 221),
  (2, 221), (2, 221), (2, 221), (2, 221), (2, 221), (2, 222), (2, 222), (2, 222),
  (2, 222), (2, 222), (5, 223), (4, 223), (4, 223), (13, 227), (3, 227), (1, 227),
  (12, 229), (21, 233), (7, 233), (21, 239)
]

private theorem segOk1 : segCheck 500 95 1500 239 segs1 = true := by decide +kernel

private def segs2 : List (ℕ × ℕ) := [
  (1, 239), (3, 239), (2, 239), (3, 239), (16, 241), (2, 241), (1, 241), (1, 241),
  (2, 241), (2, 242), (2, 242), (2, 242), (2, 242), (2, 242), (2, 242), (2, 243),
  (2, 243), (2, 243), (2, 244), (2, 244), (2, 245), (2, 245), (2, 245), (2, 246),
  (2, 246), (2, 246), (2, 246), (2, 247), (2, 247), (2, 248), (2, 248), (2, 248),
  (2, 248), (2, 249), (2, 249), (2, 250), (2, 250), (2, 250), (2, 250), (2, 250),
  (2, 250), (2, 250), (1, 251), (2, 251), (1, 251), (25, 257), (44, 263), (2, 263),
  (1, 263), (3, 263), (1, 263), (47, 269), (7, 269), (11, 271), (2, 271), (3, 271),
  (41, 277), (1, 277), (2, 278), (2, 278), (2, 278), (2, 278), (2, 278), (2, 278),
  (2, 279), (2, 279), (2, 279), (2, 279), (2, 279), (2, 280), (2, 280), (2, 280),
  (2, 280), (2, 280), (2, 280), (1, 281), (3, 281), (3, 281), (18, 283), (1, 283),
  (4, 283), (1, 283), (1, 283), (1, 283), (2, 283), (3, 283), (6, 284), (6, 286),
  (6, 288), (6, 289), (4, 289), (2, 290), (6, 290), (6, 291), (6, 292), (2, 292),
  (6, 293), (3, 293), (2, 293), (1, 293), (1, 293), (1, 293), (1, 293), (4, 293),
  (135, 311), (1, 311), (17, 313), (18, 317), (2, 317), (2, 317), (2, 317), (3, 317),
  (1, 317), (113, 331), (1, 331), (2, 331), (2, 331), (4, 331), (2, 331), (2, 331),
  (2, 332), (2, 333), (4, 334), (4, 334), (2, 334), (2, 335), (4, 335), (4, 335),
  (2, 335), (2, 335), (4, 336), (73, 347), (1, 347), (2, 347), (2, 347), (6, 349),
  (29, 353), (3, 354), (4, 354), (4, 355), (8, 357), (6, 357), (6, 358), (66, 367),
  (2, 367), (4, 367), (4, 367), (2, 367), (2, 367), (4, 367), (4, 367), (2, 367),
  (2, 368), (4, 368), (2, 368), (2, 368), (2, 368), (2, 368), (4, 368), (4, 369),
  (2, 369), (2, 369), (2, 369), (2, 370), (4, 370), (2, 370), (2, 371), (4, 372),
  (4, 372), (63, 379), (1, 379), (2, 379), (36, 383), (2, 383), (31, 389), (2, 389),
  (36, 397), (3, 397), (1, 397), (2, 397), (23, 401), (1, 401), (9, 402), (43, 409),
  (1, 409), (1, 409), (4, 409), (1, 409), (3, 409), (5, 409), (82, 419), (9, 421),
  (90, 430)
]

private theorem segOk2 : segCheck 1500 239 3000 430 segs2 = true := by decide +kernel

private def segs3 : List (ℕ × ℕ) := [
  (5, 431), (2, 431), (2, 431), (4, 432), (4, 432), (2, 432), (59, 439), (92, 449),
  (3, 449), (1, 449), (5, 449), (54, 457), (6, 457), (4, 457), (18, 461), (4, 461),
  (4, 461), (2, 461), (2, 462), (4, 462), (4, 462), (2, 462), (2, 462), (4, 462),
  (4, 462), (2, 462), (2, 462), (175, 487), (98, 499), (36, 503), (43, 510), (4, 510),
  (2, 510), (2, 510), (4, 511), (4, 511), (4, 511), (4, 512), (28, 516), (2, 517),
  (6, 517), (6, 518), (230, 547), (4, 548), (4, 548), (4, 548), (4, 548), (4, 548),
  (4, 549), (4, 549), (4, 549), (4, 549), (4, 549), (4, 549), (4, 550), (4, 550),
  (4, 550), (92, 563), (8, 565), (10, 565), (10, 566), (34, 571), (126, 587), (10, 589),
  (10, 590), (12, 590), (22, 591), (7, 593), (69, 600), (144, 617), (6, 617), (4, 618),
  (2, 618), (3, 619), (1, 619), (8, 619), (90, 631), (112, 641), (330, 683), (171, 701),
  (12, 701), (119, 713), (220, 739), (16, 742), (53, 751), (2, 751), (3, 751), (71, 757),
  (26, 761), (67, 773), (4, 773), (2, 773), (4, 774), (6, 775), (4, 775), (2, 775),
  (6, 776), (2, 776), (4, 777), (6, 777), (6, 777), (4, 777), (8, 779), (2, 779),
  (10, 780), (10, 780), (2, 780), (12, 781), (12, 781), (12, 783), (4, 783), (7, 783)
]

private theorem segOk3 : segCheck 3000 430 6000 783 segs3 = true := by decide +kernel

private def segs4 : List (ℕ × ℕ) := [
  (1, 783), (20, 785), (100, 797), (12, 799), (12, 801), (12, 802), (12, 803), (12, 804),
  (12, 804), (12, 807), (12, 808), (98, 821), (514, 878), (4, 879), (8, 880), (414, 928),
  (6, 928), (12, 928), (80, 937), (757, 1019), (9, 1021), (114, 1032), (298, 1063), (10, 1065),
  (10, 1066), (10, 1066), (10, 1067), (10, 1068), (140, 1087), (10, 1087), (10, 1089), (580, 1153),
  (22, 1156), (8, 1158), (10, 1158), (12, 1159), (4, 1159), (2, 1160), (18, 1161), (72, 1173),
  (18, 1175), (18, 1177), (18, 1179), (218, 1201), (4, 1202), (6, 1203), (6, 1203), (4, 1203),
  (8, 1204), (2, 1205), (10, 1205), (120, 1220), (12, 1222), (6, 1222), (81, 1229)
]

private theorem segOk4 : segCheck 6000 783 10000 1229 segs4 = true := by decide +kernel

private def segs5 : List (ℕ × ℕ) := [
  (29, 1231), (604, 1297), (12, 1298), (4, 1298), (8, 1299), (31, 1303), (1113, 1413), (24, 1417),
  (16, 1421), (16, 1421), (112, 1434), (16, 1437), (16, 1438), (112, 1450), (194, 1471), (84, 1478),
  (172, 1500), (22, 1503), (22, 1505), (22, 1508), (8, 1508), (148, 1524), (16, 1526), (16, 1527),
  (16, 1530), (8, 1530), (632, 1597), (16, 1599), (16, 1600), (240, 1625), (446, 1669), (6, 1669),
  (16, 1671), (12, 1672), (10, 1672), (6, 1672), (12, 1675), (4, 1675), (16, 1675), (16, 1676),
  (194, 1697), (242, 1723), (44, 1730), (100, 1741), (18, 1743), (18, 1746), (18, 1746), (378, 1787),
  (342, 1823), (18, 1826), (18, 1829), (162, 1847), (18, 1847), (18, 1848), (18, 1852), (6, 1852),
  (4, 1853), (8, 1854), (6, 1855), (12, 1857), (630, 1916), (28, 1919), (2, 1919), (20, 1921),
  (10, 1922), (12, 1923), (14, 1924), (4, 1925), (26, 1929), (1328, 2064), (28, 2065), (148, 2082),
  (146, 2100), (22, 2102), (22, 2104), (22, 2106), (22, 2109), (18, 2110), (1170, 2223), (138, 2234),
  (259, 2262)
]

private theorem segOk5 : segCheck 10000 1229 20000 2262 segs5 = true := by decide +kernel

private def segs6 : List (ℕ × ℕ) := [
  (777, 2341), (28, 2342), (28, 2344), (28, 2346), (56, 2352), (4, 2352), (260, 2381), (1176, 2502),
  (1108, 2611), (26, 2612), (2, 2612), (28, 2614), (308, 2650), (28, 2652), (252, 2683), (12, 2685),
  (408, 2721), (28, 2724), (28, 2725), (28, 2727), (288, 2751), (4, 2751), (524, 2803), (12, 2804),
  (12, 2805), (18, 2809), (18, 2810), (32, 2810), (40, 2813), (40, 2818), (804, 2900), (92, 2909),
  (1750, 3077), (914, 3169), (30, 3172), (6, 3173), (36, 3178), (608, 3232), (60, 3238), (16, 3238),
  (36, 3242), (47, 3245)
]

private theorem segOk6 : segCheck 20000 2262 30000 3245 segs6 = true := by decide +kernel

private def segs7 : List (ℕ × ℕ) := [
  (2361, 3471), (972, 3569), (308, 3605), (3596, 3944), (1604, 4092), (628, 4154), (531, 4203)
]

private theorem segOk7 : segCheck 30000 3245 40000 4203 segs7 = true := by decide +kernel

private def segs8 : List (ℕ × ℕ) := [
  (873, 4280), (642, 4341), (2414, 4569), (12, 4570), (52, 4578), (936, 4668), (1272, 4780), (3576, 5110),
  (223, 5133)
]

private theorem segOk8 : segCheck 40000 4203 50000 5133 segs8 = true := by decide +kernel

private def segs9 : List (ℕ × ℕ) := [
  (1601, 5281), (120, 5293), (3768, 5632), (714, 5701), (8, 5703), (50, 5706), (698, 5777), (264, 5803),
  (738, 5870), (60, 5874), (12, 5876), (1967, 6057)
]

private theorem segOk9 : segCheck 50000 5133 60000 6057 segs9 = true := by decide +kernel

private def segs10 : List (ℕ × ℕ) := [
  (2947, 6314), (7053, 6935)
]

private theorem segOk10 : segCheck 60000 6057 70000 6935 segs10 = true := by decide +kernel

private def segs11 : List (ℕ × ℕ) := [
  (4537, 7352), (5463, 7837)
]

private theorem segOk11 : segCheck 70000 6935 80000 7837 segs11 = true := by decide +kernel

private def segs12 : List (ℕ × ℕ) := [
  (3041, 8109), (96, 8118), (6863, 8713)
]

private theorem segOk12 : segCheck 80000 7837 90000 8713 segs12 = true := by decide +kernel

private def segs13 : List (ℕ × ℕ) := [
  (6801, 9320), (3199, 9592)
]

private theorem segOk13 : segCheck 90000 8713 100000 9592 segs13 = true := by decide +kernel

private def segs14 : List (ℕ × ℕ) := [
  (5041, 10028), (4959, 10453)
]

private theorem segOk14 : segCheck 100000 9592 110000 10453 segs14 = true := by decide +kernel

private def segs15 : List (ℕ × ℕ) := [
  (2841, 10687), (7159, 11301)
]

private theorem segOk15 : segCheck 110000 10453 120000 11301 segs15 = true := by decide +kernel

private def segs16 : List (ℕ × ℕ) := [
  (10000, 12159)
]

private theorem segOk16 : segCheck 120000 11301 130000 12159 segs16 = true := by decide +kernel

private def segs17 : List (ℕ × ℕ) := [
  (10000, 13010)
]

private theorem segOk17 : segCheck 130000 12159 140000 13010 segs17 = true := by decide +kernel

private def segs18 : List (ℕ × ℕ) := [
  (10000, 13848)
]

private theorem segOk18 : segCheck 140000 13010 150000 13848 segs18 = true := by decide +kernel

private def segs19 : List (ℕ × ℕ) := [
  (7501, 14482)
]

private theorem segOk19 : segCheck 150000 13848 157501 14482 segs19 = true := by decide +kernel

private lemma pi_500 : Nat.primeCounting' 500 = 95 :=
  segCheck_end segOk0 (by simp [Nat.primeCounting'])

private lemma pi_1500 : Nat.primeCounting' 1500 = 239 :=
  segCheck_end segOk1 pi_500

private lemma pi_3000 : Nat.primeCounting' 3000 = 430 :=
  segCheck_end segOk2 pi_1500

private lemma pi_6000 : Nat.primeCounting' 6000 = 783 :=
  segCheck_end segOk3 pi_3000

private lemma pi_10000 : Nat.primeCounting' 10000 = 1229 :=
  segCheck_end segOk4 pi_6000

private lemma pi_20000 : Nat.primeCounting' 20000 = 2262 :=
  segCheck_end segOk5 pi_10000

private lemma pi_30000 : Nat.primeCounting' 30000 = 3245 :=
  segCheck_end segOk6 pi_20000

private lemma pi_40000 : Nat.primeCounting' 40000 = 4203 :=
  segCheck_end segOk7 pi_30000

private lemma pi_50000 : Nat.primeCounting' 50000 = 5133 :=
  segCheck_end segOk8 pi_40000

private lemma pi_60000 : Nat.primeCounting' 60000 = 6057 :=
  segCheck_end segOk9 pi_50000

private lemma pi_70000 : Nat.primeCounting' 70000 = 6935 :=
  segCheck_end segOk10 pi_60000

private lemma pi_80000 : Nat.primeCounting' 80000 = 7837 :=
  segCheck_end segOk11 pi_70000

private lemma pi_90000 : Nat.primeCounting' 90000 = 8713 :=
  segCheck_end segOk12 pi_80000

private lemma pi_100000 : Nat.primeCounting' 100000 = 9592 :=
  segCheck_end segOk13 pi_90000

private lemma pi_110000 : Nat.primeCounting' 110000 = 10453 :=
  segCheck_end segOk14 pi_100000

private lemma pi_120000 : Nat.primeCounting' 120000 = 11301 :=
  segCheck_end segOk15 pi_110000

private lemma pi_130000 : Nat.primeCounting' 130000 = 12159 :=
  segCheck_end segOk16 pi_120000

private lemma pi_140000 : Nat.primeCounting' 140000 = 13010 :=
  segCheck_end segOk17 pi_130000

private lemma pi_150000 : Nat.primeCounting' 150000 = 13848 :=
  segCheck_end segOk18 pi_140000

private def memPi (pos val : ℕ) : Bool :=
  if pos ≤ 500 then segMem 0 segs0 pos val
  else
  if pos ≤ 1500 then segMem 500 segs1 pos val
  else
  if pos ≤ 3000 then segMem 1500 segs2 pos val
  else
  if pos ≤ 6000 then segMem 3000 segs3 pos val
  else
  if pos ≤ 10000 then segMem 6000 segs4 pos val
  else
  if pos ≤ 20000 then segMem 10000 segs5 pos val
  else
  if pos ≤ 30000 then segMem 20000 segs6 pos val
  else
  if pos ≤ 40000 then segMem 30000 segs7 pos val
  else
  if pos ≤ 50000 then segMem 40000 segs8 pos val
  else
  if pos ≤ 60000 then segMem 50000 segs9 pos val
  else
  if pos ≤ 70000 then segMem 60000 segs10 pos val
  else
  if pos ≤ 80000 then segMem 70000 segs11 pos val
  else
  if pos ≤ 90000 then segMem 80000 segs12 pos val
  else
  if pos ≤ 100000 then segMem 90000 segs13 pos val
  else
  if pos ≤ 110000 then segMem 100000 segs14 pos val
  else
  if pos ≤ 120000 then segMem 110000 segs15 pos val
  else
  if pos ≤ 130000 then segMem 120000 segs16 pos val
  else
  if pos ≤ 140000 then segMem 130000 segs17 pos val
  else
  if pos ≤ 150000 then segMem 140000 segs18 pos val
  else
  segMem 150000 segs19 pos val

private lemma memPi_sound {pos val : ℕ} (h : memPi pos val = true) :
    Nat.primeCounting' pos = val := by
  unfold memPi at h
  by_cases h0 : pos ≤ 500
  · rw [if_pos h0] at h
    exact segMem_sound segs0 0 0 pos val (segCheck_left segOk0) (by simp [Nat.primeCounting']) h
  rw [if_neg h0] at h
  by_cases h1 : pos ≤ 1500
  · rw [if_pos h1] at h
    exact segMem_sound segs1 500 95 pos val (segCheck_left segOk1) pi_500 h
  rw [if_neg h1] at h
  by_cases h2 : pos ≤ 3000
  · rw [if_pos h2] at h
    exact segMem_sound segs2 1500 239 pos val (segCheck_left segOk2) pi_1500 h
  rw [if_neg h2] at h
  by_cases h3 : pos ≤ 6000
  · rw [if_pos h3] at h
    exact segMem_sound segs3 3000 430 pos val (segCheck_left segOk3) pi_3000 h
  rw [if_neg h3] at h
  by_cases h4 : pos ≤ 10000
  · rw [if_pos h4] at h
    exact segMem_sound segs4 6000 783 pos val (segCheck_left segOk4) pi_6000 h
  rw [if_neg h4] at h
  by_cases h5 : pos ≤ 20000
  · rw [if_pos h5] at h
    exact segMem_sound segs5 10000 1229 pos val (segCheck_left segOk5) pi_10000 h
  rw [if_neg h5] at h
  by_cases h6 : pos ≤ 30000
  · rw [if_pos h6] at h
    exact segMem_sound segs6 20000 2262 pos val (segCheck_left segOk6) pi_20000 h
  rw [if_neg h6] at h
  by_cases h7 : pos ≤ 40000
  · rw [if_pos h7] at h
    exact segMem_sound segs7 30000 3245 pos val (segCheck_left segOk7) pi_30000 h
  rw [if_neg h7] at h
  by_cases h8 : pos ≤ 50000
  · rw [if_pos h8] at h
    exact segMem_sound segs8 40000 4203 pos val (segCheck_left segOk8) pi_40000 h
  rw [if_neg h8] at h
  by_cases h9 : pos ≤ 60000
  · rw [if_pos h9] at h
    exact segMem_sound segs9 50000 5133 pos val (segCheck_left segOk9) pi_50000 h
  rw [if_neg h9] at h
  by_cases h10 : pos ≤ 70000
  · rw [if_pos h10] at h
    exact segMem_sound segs10 60000 6057 pos val (segCheck_left segOk10) pi_60000 h
  rw [if_neg h10] at h
  by_cases h11 : pos ≤ 80000
  · rw [if_pos h11] at h
    exact segMem_sound segs11 70000 6935 pos val (segCheck_left segOk11) pi_70000 h
  rw [if_neg h11] at h
  by_cases h12 : pos ≤ 90000
  · rw [if_pos h12] at h
    exact segMem_sound segs12 80000 7837 pos val (segCheck_left segOk12) pi_80000 h
  rw [if_neg h12] at h
  by_cases h13 : pos ≤ 100000
  · rw [if_pos h13] at h
    exact segMem_sound segs13 90000 8713 pos val (segCheck_left segOk13) pi_90000 h
  rw [if_neg h13] at h
  by_cases h14 : pos ≤ 110000
  · rw [if_pos h14] at h
    exact segMem_sound segs14 100000 9592 pos val (segCheck_left segOk14) pi_100000 h
  rw [if_neg h14] at h
  by_cases h15 : pos ≤ 120000
  · rw [if_pos h15] at h
    exact segMem_sound segs15 110000 10453 pos val (segCheck_left segOk15) pi_110000 h
  rw [if_neg h15] at h
  by_cases h16 : pos ≤ 130000
  · rw [if_pos h16] at h
    exact segMem_sound segs16 120000 11301 pos val (segCheck_left segOk16) pi_120000 h
  rw [if_neg h16] at h
  by_cases h17 : pos ≤ 140000
  · rw [if_pos h17] at h
    exact segMem_sound segs17 130000 12159 pos val (segCheck_left segOk17) pi_130000 h
  rw [if_neg h17] at h
  by_cases h18 : pos ≤ 150000
  · rw [if_pos h18] at h
    exact segMem_sound segs18 140000 13010 pos val (segCheck_left segOk18) pi_140000 h
  rw [if_neg h18] at h
  exact segMem_sound segs19 150000 13848 pos val (segCheck_left segOk19) pi_150000 h

private def ok (n : ℕ) : ℕ × ℕ × ℕ → Bool
  | (p, y, z) => isPrime6 p && Nat.ble p n && memPi ((p - 1) * n + 1) y && memPi (y + 1) z && isPrime6 z

private lemma ok_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : ok n w = true) : 0 < a n := by
  rcases w with ⟨p, y, z⟩
  simp only [ok, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hp, hpn⟩, hx⟩, hy⟩, hz⟩ := h
  have hpp : p.Prime := isPrime6_sound p hp
  have hzp : z.Prime := isPrime6_sound z hz
  have hx' : Nat.primeCounting ((p - 1) * n) = y := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact memPi_sound hx
  have hy' : Nat.primeCounting y = z := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact memPi_sound hy
  refine (Set.ncard_pos (set_finite n)).mpr ⟨p, hpp, hpn, ?_⟩
  rw [hx', hy']
  exact hzp

private def go : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => ok n w && go (n + 1) ws

private lemma go_sound : ∀ n ws, go n ws = true → ∀ m, n ≤ m → m < n + ws.length → 0 < a m
  | _, [], _, m, h1, h2 => by simp at h2; omega
  | n, w :: ws, h, m, h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    by_cases hmn : m = n
    · subst hmn; exact ok_sound h.1
    · have hlen : (w :: ws).length = ws.length + 1 := List.length_cons
      exact go_sound (n + 1) ws h.2 m (by omega) (by omega)

private lemma go_sound_block {n len : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (hlen : ws.length = len) (h : go n ws = true) :
    ∀ m, n ≤ m → m < n + len → 0 < a m := by
  intro m hm1 hm2
  exact go_sound n ws h m hm1 (hlen ▸ hm2)

private def c0 : List (ℕ × ℕ × ℕ) := [
  (3, 3, 2), (3, 4, 2), (2, 3, 2), (2, 3, 2), (2, 4, 2), (2, 4, 2),
  (2, 4, 2), (2, 4, 2), (2, 5, 3), (2, 5, 3), (2, 6, 3), (2, 6, 3),
  (2, 6, 3), (2, 6, 3), (3, 11, 5), (3, 11, 5), (3, 12, 5), (3, 12, 5),
  (17, 67, 19), (7, 32, 11), (7, 33, 11), (7, 34, 11), (7, 35, 11), (7, 36, 11),
  (17, 83, 23), (11, 59, 17), (13, 69, 19), (3, 17, 7), (2, 11, 5), (2, 11, 5),
  (2, 11, 5), (2, 11, 5), (2, 11, 5), (2, 11, 5), (2, 12, 5), (2, 12, 5),
  (2, 12, 5), (2, 12, 5), (19, 130, 31), (23, 157, 37), (23, 160, 37), (11, 85, 23),
  (5, 41, 13), (5, 42, 13), (5, 42, 13), (29, 217, 47), (23, 180, 41), (13, 109, 29),
  (13, 111, 29), (19, 158, 37), (19, 162, 37), (43, 336, 67), (29, 242, 53), (7, 67, 19),
  (7, 68, 19), (7, 69, 19), (2, 17, 7), (2, 17, 7), (2, 18, 7), (2, 18, 7),
  (2, 18, 7), (2, 18, 7), (2, 18, 7), (2, 18, 7), (3, 32, 11), (3, 32, 11),
  (3, 33, 11), (3, 34, 11), (3, 34, 11), (3, 34, 11), (3, 34, 11), (3, 34, 11),
  (3, 35, 11), (3, 36, 11), (3, 36, 11), (3, 36, 11), (13, 161, 37), (13, 162, 37),
  (29, 336, 67), (17, 214, 47), (5, 67, 19), (5, 67, 19), (5, 68, 19), (5, 68, 19),
  (5, 69, 19), (5, 70, 19), (13, 179, 41), (3, 41, 13), (3, 42, 13), (3, 42, 13),
  (3, 42, 13), (3, 42, 13), (3, 42, 13), (11, 162, 37), (13, 192, 43), (17, 247, 53),
  (17, 250, 53), (7, 109, 29), (7, 110, 29), (7, 111, 29)
]

private theorem cert0 : go 3 c0 = true := by decide +kernel

private def c1 : List (ℕ × ℕ × ℕ) := [
  (19, 283, 61), (19, 286, 61), (19, 290, 61), (19, 292, 61), (11, 180, 41), (5, 83, 23),
  (5, 84, 23), (5, 85, 23), (5, 86, 23), (5, 86, 23), (5, 87, 23), (5, 87, 23),
  (5, 88, 23), (11, 191, 43), (11, 192, 43), (17, 289, 61), (7, 127, 31), (7, 128, 31),
  (7, 128, 31), (7, 129, 31), (7, 130, 31), (19, 331, 67), (19, 334, 67), (19, 336, 67),
  (2, 31, 11), (2, 31, 11), (2, 31, 11), (2, 31, 11), (2, 32, 11), (2, 32, 11),
  (2, 32, 11), (2, 32, 11), (2, 32, 11), (2, 32, 11), (2, 33, 11), (2, 33, 11),
  (2, 34, 11), (2, 34, 11), (2, 34, 11), (2, 34, 11), (2, 34, 11), (2, 34, 11),
  (2, 34, 11), (2, 34, 11), (2, 34, 11), (2, 34, 11), (2, 35, 11), (2, 35, 11),
  (2, 36, 11), (2, 36, 11), (2, 36, 11), (2, 36, 11), (2, 36, 11), (2, 36, 11),
  (7, 160, 37), (7, 161, 37), (7, 162, 37), (7, 162, 37), (7, 162, 37), (59, 1161, 191),
  (29, 618, 113), (37, 777, 137), (37, 780, 137), (3, 67, 19), (3, 67, 19), (3, 67, 19),
  (3, 68, 19), (3, 68, 19), (3, 68, 19), (3, 68, 19), (3, 68, 19), (3, 69, 19),
  (3, 70, 19), (3, 70, 19), (71, 1478, 233), (5, 127, 31), (2, 41, 13), (2, 41, 13),
  (2, 42, 13), (2, 42, 13), (2, 42, 13), (2, 42, 13), (2, 42, 13), (2, 42, 13),
  (2, 42, 13), (2, 42, 13), (2, 42, 13), (2, 42, 13), (11, 292, 61), (97, 2110, 317),
  (7, 191, 43), (7, 192, 43), (7, 192, 43), (23, 590, 107), (23, 591, 107), (31, 780, 137),
  (13, 354, 71), (13, 357, 71), (13, 358, 71), (37, 928, 157)
]

private theorem cert1 : go 103 c1 = true := by decide +kernel

private def c2 : List (ℕ × ℕ × ℕ) := [
  (19, 510, 97), (17, 461, 89), (17, 462, 89), (17, 462, 89), (13, 367, 73), (13, 367, 73),
  (13, 368, 73), (13, 368, 73), (13, 370, 73), (13, 372, 73), (29, 781, 137), (29, 783, 137),
  (29, 785, 137), (3, 83, 23), (3, 84, 23), (3, 84, 23), (3, 84, 23), (3, 85, 23),
  (3, 85, 23), (3, 86, 23), (3, 86, 23), (3, 86, 23), (3, 87, 23), (3, 87, 23),
  (3, 87, 23), (3, 87, 23), (3, 88, 23), (3, 88, 23), (5, 157, 37), (5, 157, 37),
  (5, 158, 37), (5, 158, 37), (5, 159, 37), (5, 160, 37), (5, 161, 37), (5, 161, 37),
  (5, 162, 37), (5, 162, 37), (5, 162, 37), (31, 928, 157), (53, 1508, 239), (29, 879, 151),
  (19, 600, 109), (23, 713, 127), (17, 548, 101), (11, 367, 73), (11, 367, 73), (11, 367, 73),
  (11, 368, 73), (11, 368, 73), (11, 369, 73), (7, 241, 53), (7, 241, 53), (7, 242, 53),
  (7, 242, 53), (7, 243, 53), (7, 245, 53), (7, 246, 53), (7, 246, 53), (7, 248, 53),
  (7, 248, 53), (7, 250, 53), (7, 250, 53), (5, 179, 41), (5, 179, 41), (5, 180, 41),
  (5, 180, 41), (5, 180, 41), (5, 180, 41), (13, 461, 89), (13, 462, 89), (13, 462, 89),
  (11, 401, 79), (11, 402, 79), (2, 59, 17), (2, 59, 17), (2, 59, 17), (2, 59, 17),
  (2, 60, 17), (2, 60, 17), (89, 2751, 401), (53, 1730, 269), (17, 617, 113), (31, 1068, 179),
  (59, 1924, 293), (157, 4668, 631), (5, 191, 43), (5, 191, 43), (5, 192, 43), (5, 192, 43),
  (43, 1471, 233), (29, 1032, 173), (41, 1413, 223), (37, 1299, 211), (67, 2223, 331), (7, 277, 59),
  (7, 278, 59), (3, 109, 29), (3, 110, 29), (3, 110, 29)
]

private theorem cert2 : go 203 c2 = true := by decide +kernel

private def c3 : List (ℕ × ℕ × ℕ) := [
  (3, 110, 29), (3, 111, 29), (3, 111, 29), (3, 111, 29), (3, 112, 29), (3, 112, 29),
  (7, 283, 61), (7, 283, 61), (7, 284, 61), (7, 286, 61), (7, 288, 61), (7, 289, 61),
  (7, 290, 61), (7, 290, 61), (7, 291, 61), (7, 292, 61), (53, 1919, 293), (41, 1526, 241),
  (41, 1530, 241), (83, 2900, 419), (137, 4569, 619), (47, 1746, 271), (5, 211, 47), (5, 213, 47),
  (5, 214, 47), (5, 214, 47), (5, 214, 47), (5, 215, 47), (2, 67, 19), (2, 67, 19),
  (2, 67, 19), (2, 67, 19), (2, 67, 19), (2, 67, 19), (2, 68, 19), (2, 68, 19),
  (2, 68, 19), (2, 68, 19), (2, 68, 19), (2, 68, 19), (2, 68, 19), (2, 68, 19),
  (2, 68, 19), (2, 68, 19), (2, 69, 19), (2, 69, 19), (2, 70, 19), (2, 70, 19),
  (2, 70, 19), (2, 70, 19), (17, 742, 131), (29, 1222, 199), (3, 127, 31), (3, 127, 31),
  (3, 127, 31), (3, 127, 31), (3, 127, 31), (3, 128, 31), (3, 128, 31), (3, 128, 31),
  (3, 128, 31), (3, 129, 31), (3, 129, 31), (3, 129, 31), (3, 130, 31), (3, 130, 31),
  (3, 130, 31), (11, 516, 97), (7, 331, 67), (7, 331, 67), (7, 332, 67), (7, 334, 67),
  (7, 334, 67), (7, 335, 67), (7, 335, 67), (7, 336, 67), (43, 1855, 283), (13, 617, 113),
  (5, 241, 53), (5, 241, 53), (5, 242, 53), (5, 242, 53), (5, 242, 53), (5, 243, 53),
  (5, 243, 53), (5, 244, 53), (5, 245, 53), (5, 246, 53), (5, 246, 53), (5, 247, 53),
  (5, 248, 53), (5, 248, 53), (5, 249, 53), (5, 250, 53), (5, 250, 53), (5, 250, 53),
  (5, 250, 53), (7, 357, 71), (7, 357, 71), (7, 358, 71)
]

private theorem cert3 : go 303 c3 = true := by decide +kernel

private def c4 : List (ℕ × ℕ × ℕ) := [
  (19, 928, 157), (19, 928, 157), (59, 2612, 379), (73, 3178, 449), (103, 4341, 593), (137, 5632, 739),
  (37, 1723, 269), (11, 565, 103), (11, 565, 103), (11, 566, 103), (7, 367, 73), (7, 367, 73),
  (7, 367, 73), (7, 367, 73), (7, 367, 73), (7, 368, 73), (7, 368, 73), (7, 368, 73),
  (7, 369, 73), (7, 370, 73), (7, 370, 73), (7, 372, 73), (23, 1158, 191), (23, 1159, 191),
  (17, 879, 151), (11, 587, 107), (11, 589, 107), (11, 590, 107), (2, 83, 23), (2, 83, 23),
  (2, 84, 23), (2, 84, 23), (2, 84, 23), (2, 84, 23), (2, 84, 23), (2, 84, 23),
  (2, 85, 23), (2, 85, 23), (2, 85, 23), (2, 85, 23), (2, 86, 23), (2, 86, 23),
  (2, 86, 23), (2, 86, 23), (2, 86, 23), (2, 86, 23), (2, 87, 23), (2, 87, 23),
  (2, 87, 23), (2, 87, 23), (2, 87, 23), (2, 87, 23), (2, 87, 23), (2, 87, 23),
  (2, 88, 23), (2, 88, 23), (2, 88, 23), (2, 88, 23), (3, 157, 37), (3, 157, 37),
  (3, 157, 37), (3, 157, 37), (3, 158, 37), (3, 158, 37), (3, 158, 37), (3, 158, 37),
  (3, 159, 37), (3, 159, 37), (3, 160, 37), (3, 160, 37), (3, 160, 37), (3, 161, 37),
  (3, 161, 37), (3, 161, 37), (3, 162, 37), (3, 162, 37), (3, 162, 37), (3, 162, 37),
  (3, 162, 37), (3, 162, 37), (3, 162, 37), (23, 1298, 211), (19, 1087, 181), (47, 2502, 367),
  (59, 3077, 439), (103, 5110, 683), (53, 2803, 409), (13, 774, 137), (13, 775, 137), (13, 777, 137),
  (13, 777, 137), (13, 779, 137), (13, 780, 137), (13, 780, 137), (13, 781, 137), (13, 781, 137),
  (13, 783, 137), (13, 783, 137), (7, 431, 83), (7, 432, 83)
]

private theorem cert4 : go 403 c4 = true := by decide +kernel

private def c5 : List (ℕ × ℕ × ℕ) := [
  (7, 432, 83), (59, 3178, 449), (37, 2082, 313), (79, 4154, 571), (29, 1669, 263), (29, 1672, 263),
  (29, 1675, 263), (13, 797, 139), (13, 799, 139), (13, 801, 139), (13, 802, 139), (13, 803, 139),
  (13, 804, 139), (13, 804, 139), (13, 807, 139), (13, 808, 139), (19, 1156, 191), (19, 1158, 191),
  (19, 1160, 191), (19, 1161, 191), (41, 2352, 349), (79, 4280, 587), (89, 4780, 641), (19, 1173, 193),
  (19, 1175, 193), (19, 1177, 193), (19, 1179, 193), (31, 1852, 283), (29, 1741, 271), (3, 179, 41),
  (3, 179, 41), (3, 179, 41), (3, 180, 41), (3, 180, 41), (3, 180, 41), (3, 180, 41),
  (3, 180, 41), (3, 180, 41), (3, 180, 41), (3, 180, 41), (3, 180, 41), (7, 461, 89),
  (7, 461, 89), (7, 462, 89), (7, 462, 89), (7, 462, 89), (7, 462, 89), (19, 1220, 199),
  (19, 1222, 199), (31, 1916, 293), (31, 1919, 293), (31, 1922, 293), (31, 1925, 293), (5, 331, 67),
  (5, 331, 67), (5, 331, 67), (5, 331, 67), (5, 333, 67), (5, 334, 67), (5, 334, 67),
  (5, 335, 67), (5, 335, 67), (5, 335, 67), (5, 335, 67), (5, 336, 67), (29, 1853, 283),
  (13, 878, 151), (13, 880, 151), (23, 1500, 239), (23, 1503, 239), (23, 1505, 239), (23, 1508, 239),
  (53, 3238, 457), (47, 2909, 421), (3, 191, 43), (3, 191, 43), (3, 191, 43), (3, 191, 43),
  (3, 191, 43), (3, 192, 43), (3, 192, 43), (3, 192, 43), (3, 192, 43), (17, 1159, 191),
  (11, 773, 137), (11, 774, 137), (11, 775, 137), (11, 776, 137), (11, 777, 137), (11, 777, 137),
  (11, 779, 137), (11, 780, 137), (11, 780, 137), (5, 354, 71), (5, 354, 71), (5, 355, 71),
  (2, 109, 29), (2, 109, 29), (2, 110, 29), (2, 110, 29)
]

private theorem cert5 : go 503 c5 = true := by decide +kernel

private def c6 : List (ℕ × ℕ × ℕ) := [
  (2, 110, 29), (2, 110, 29), (2, 110, 29), (2, 110, 29), (2, 111, 29), (2, 111, 29),
  (2, 111, 29), (2, 111, 29), (2, 111, 29), (2, 111, 29), (2, 112, 29), (2, 112, 29),
  (2, 112, 29), (2, 112, 29), (7, 517, 97), (7, 517, 97), (7, 518, 97), (5, 367, 73),
  (5, 367, 73), (5, 367, 73), (5, 367, 73), (5, 367, 73), (5, 367, 73), (5, 368, 73),
  (5, 368, 73), (5, 368, 73), (5, 368, 73), (5, 368, 73), (5, 369, 73), (5, 369, 73),
  (5, 370, 73), (5, 370, 73), (5, 371, 73), (5, 372, 73), (5, 372, 73), (41, 2810, 409),
  (41, 2813, 409), (41, 2818, 409), (53, 3569, 499), (59, 3944, 547), (29, 2064, 311), (29, 2065, 311),
  (23, 1669, 263), (23, 1671, 263), (23, 1672, 263), (23, 1675, 263), (3, 211, 47), (3, 211, 47),
  (3, 212, 47), (3, 213, 47), (3, 213, 47), (3, 214, 47), (3, 214, 47), (3, 214, 47),
  (3, 214, 47), (3, 214, 47), (3, 214, 47), (3, 215, 47), (3, 216, 47), (3, 216, 47),
  (3, 216, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47),
  (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47),
  (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47), (3, 217, 47),
  (3, 218, 47), (3, 218, 47), (3, 218, 47), (3, 219, 47), (3, 219, 47), (3, 219, 47),
  (3, 220, 47), (3, 220, 47), (3, 220, 47), (3, 220, 47), (3, 221, 47), (3, 221, 47),
  (3, 221, 47), (3, 221, 47), (3, 221, 47), (3, 221, 47), (3, 221, 47), (3, 221, 47),
  (3, 221, 47), (3, 222, 47), (3, 222, 47), (3, 222, 47)
]

private theorem cert6 : go 603 c6 = true := by decide +kernel

private def c7 : List (ℕ × ℕ × ℕ) := [
  (3, 222, 47), (3, 222, 47), (29, 2234, 331), (31, 2381, 353), (37, 2805, 409), (37, 2810, 409),
  (2, 127, 31), (2, 127, 31), (2, 127, 31), (2, 127, 31), (2, 127, 31), (2, 127, 31),
  (2, 127, 31), (2, 127, 31), (2, 127, 31), (2, 127, 31), (2, 128, 31), (2, 128, 31),
  (2, 128, 31), (2, 128, 31), (2, 128, 31), (2, 128, 31), (2, 128, 31), (2, 128, 31),
  (2, 129, 31), (2, 129, 31), (2, 129, 31), (2, 129, 31), (2, 129, 31), (2, 129, 31),
  (2, 130, 31), (2, 130, 31), (2, 130, 31), (2, 130, 31), (2, 130, 31), (2, 130, 31),
  (17, 1417, 223), (17, 1421, 223), (17, 1421, 223), (29, 2341, 347), (29, 2342, 347), (29, 2344, 347),
  (29, 2346, 347), (41, 3232, 457), (29, 2352, 349), (17, 1434, 227), (17, 1437, 227), (17, 1438, 227),
  (5, 431, 83), (5, 431, 83), (5, 432, 83), (5, 432, 83), (23, 1921, 293), (23, 1923, 293),
  (17, 1450, 229), (23, 1929, 293), (7, 617, 113), (7, 617, 113), (7, 618, 113), (3, 241, 53),
  (3, 241, 53), (3, 241, 53), (3, 241, 53), (3, 242, 53), (3, 242, 53), (3, 242, 53),
  (3, 242, 53), (3, 242, 53), (3, 242, 53), (3, 243, 53), (3, 243, 53), (3, 243, 53),
  (3, 244, 53), (3, 244, 53), (3, 245, 53), (3, 245, 53), (3, 245, 53), (3, 246, 53),
  (3, 246, 53), (3, 246, 53), (3, 246, 53), (3, 247, 53), (3, 247, 53), (3, 248, 53),
  (3, 248, 53), (3, 248, 53), (3, 248, 53), (3, 249, 53), (3, 249, 53), (3, 250, 53),
  (3, 250, 53), (3, 250, 53), (3, 250, 53), (3, 250, 53), (3, 250, 53), (3, 250, 53),
  (17, 1524, 241), (17, 1526, 241), (17, 1527, 241), (17, 1530, 241)
]

private theorem cert7 : go 703 c7 = true := by decide +kernel

private def c8 : List (ℕ × ℕ × ℕ) := [
  (71, 5703, 751), (31, 2685, 389), (73, 5870, 773), (73, 5876, 773), (79, 6314, 821), (131, 10028, 1231),
  (41, 3471, 487), (37, 3169, 449), (37, 3173, 449), (13, 1202, 197), (13, 1203, 197), (13, 1204, 197),
  (5, 461, 89), (5, 461, 89), (5, 461, 89), (5, 462, 89), (5, 462, 89), (5, 462, 89),
  (5, 462, 89), (5, 462, 89), (5, 462, 89), (5, 462, 89), (13, 1220, 199), (13, 1222, 199),
  (19, 1743, 271), (19, 1746, 271), (19, 1746, 271), (31, 2751, 401), (37, 3238, 457), (37, 3242, 457),
  (23, 2100, 317), (23, 2102, 317), (23, 2104, 317), (23, 2106, 317), (23, 2109, 317), (29, 2611, 379),
  (29, 2612, 379), (29, 2614, 379), (41, 3605, 503), (17, 1597, 251), (17, 1599, 251), (17, 1600, 251),
  (53, 4570, 619), (53, 4578, 619), (89, 7352, 937), (31, 2804, 409), (31, 2809, 409), (19, 1787, 277),
  (29, 2650, 383), (29, 2652, 383), (11, 1063, 179), (11, 1065, 179), (11, 1066, 179), (11, 1066, 179),
  (11, 1067, 179), (11, 1068, 179), (17, 1625, 257), (61, 5281, 701), (29, 2683, 389), (61, 5293, 701),
  (67, 5777, 757), (53, 4668, 631), (97, 8109, 1019), (97, 8118, 1021), (67, 5803, 761), (131, 10687, 1303),
  (19, 1823, 281), (19, 1826, 281), (19, 1829, 281), (11, 1087, 181), (11, 1087, 181), (11, 1089, 181),
  (181, 14482, 1697), (29, 2721, 397), (29, 2724, 397), (29, 2725, 397), (29, 2727, 397), (19, 1847, 283),
  (19, 1847, 283), (19, 1848, 283), (19, 1852, 283), (19, 1854, 283), (19, 1857, 283), (13, 1297, 211),
  (13, 1298, 211), (13, 1299, 211), (17, 1672, 263), (17, 1672, 263), (17, 1675, 263), (17, 1675, 263),
  (17, 1676, 263), (3, 277, 59), (3, 278, 59), (3, 278, 59), (3, 278, 59), (3, 278, 59),
  (3, 278, 59), (3, 278, 59), (3, 279, 59), (3, 279, 59)
]

private theorem cert8 : go 803 c8 = true := by decide +kernel

private def c9 : List (ℕ × ℕ × ℕ) := [
  (3, 279, 59), (3, 279, 59), (3, 279, 59), (3, 280, 59), (3, 280, 59), (3, 280, 59),
  (3, 280, 59), (3, 280, 59), (3, 280, 59), (5, 510, 97), (5, 510, 97), (5, 510, 97),
  (5, 511, 97), (5, 511, 97), (5, 511, 97), (5, 512, 97), (2, 157, 37), (2, 157, 37),
  (2, 157, 37), (2, 157, 37), (2, 157, 37), (2, 157, 37), (2, 157, 37), (2, 157, 37),
  (2, 157, 37), (2, 157, 37), (2, 158, 37), (2, 158, 37), (2, 158, 37), (2, 158, 37),
  (2, 158, 37), (2, 158, 37), (2, 158, 37), (2, 158, 37), (2, 159, 37), (2, 159, 37),
  (2, 159, 37), (2, 159, 37), (2, 160, 37), (2, 160, 37), (2, 160, 37), (2, 160, 37),
  (2, 160, 37), (2, 160, 37), (2, 161, 37), (2, 161, 37), (2, 161, 37), (2, 161, 37),
  (2, 161, 37), (2, 161, 37), (2, 162, 37), (2, 162, 37), (2, 162, 37), (2, 162, 37),
  (2, 162, 37), (2, 162, 37), (2, 162, 37), (2, 162, 37), (2, 162, 37), (2, 162, 37),
  (2, 162, 37), (2, 162, 37), (2, 162, 37), (2, 162, 37), (61, 5874, 773), (101, 9320, 1153),
  (59, 5701, 751), (59, 5706, 751), (41, 4092, 563), (31, 3169, 449), (31, 3172, 449), (11, 1201, 197),
  (11, 1203, 197), (11, 1203, 197), (11, 1205, 197), (11, 1205, 197), (7, 773, 137), (7, 774, 137),
  (7, 775, 137), (7, 775, 137), (7, 776, 137), (7, 777, 137), (7, 777, 137), (5, 547, 101),
  (5, 548, 101), (5, 548, 101), (5, 548, 101), (5, 548, 101), (5, 548, 101), (5, 549, 101),
  (5, 549, 101), (5, 549, 101), (5, 549, 101), (5, 549, 101), (5, 549, 101), (5, 550, 101),
  (5, 550, 101), (5, 550, 101)
]

private theorem cert9 : go 903 c9 = true := by decide +kernel

theorem solution' : OMA.R_oeis_a238504_R1.H1 := by
  intro n h1 h2
  by_cases hc0 : n < 103
  · exact go_sound_block (len := 100) rfl cert0 n (by omega) hc0
  by_cases hc1 : n < 203
  · exact go_sound_block (len := 100) rfl cert1 n (by omega) hc1
  by_cases hc2 : n < 303
  · exact go_sound_block (len := 100) rfl cert2 n (by omega) hc2
  by_cases hc3 : n < 403
  · exact go_sound_block (len := 100) rfl cert3 n (by omega) hc3
  by_cases hc4 : n < 503
  · exact go_sound_block (len := 100) rfl cert4 n (by omega) hc4
  by_cases hc5 : n < 603
  · exact go_sound_block (len := 100) rfl cert5 n (by omega) hc5
  by_cases hc6 : n < 703
  · exact go_sound_block (len := 100) rfl cert6 n (by omega) hc6
  by_cases hc7 : n < 803
  · exact go_sound_block (len := 100) rfl cert7 n (by omega) hc7
  by_cases hc8 : n < 903
  · exact go_sound_block (len := 100) rfl cert8 n (by omega) hc8
  exact go_sound_block (len := 98) rfl cert9 n (by omega) (by omega)

end A238504H1

theorem OMA.solution : OMA.R_oeis_a238504_R1.H1 := A238504H1.solution'
