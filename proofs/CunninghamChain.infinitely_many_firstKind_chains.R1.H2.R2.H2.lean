import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2
import Mathlib

/-! Finite order of 2 modulo every odd prime (Fermat's little theorem). -/

theorem OMA.solution :
    OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2.H2 := by
  intro p hp hp2
  refine ⟨p - 1, Nat.sub_pos_of_lt (by omega), ?_⟩
  have hnot : ¬ p ∣ 2 := by
    intro hd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
