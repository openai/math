module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Arithmetic
public import Mathlib.RingTheory.WittVector.InitTail
public import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Frobenius and tails
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open WittVector

namespace BSD.P4.Disk.Pairs

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

/-- Witt Frobenius. -/
abbrev phi : W p R →+* W p R := WittVector.frobenius

/-- Remove the first digit. -/
def drop (x : W p R) : W p R := WittVector.mk p fun n => x.coeff (n+1)

lemma eq_drop (x : W p R) :
    x - teichmuller p (x.coeff 0) = verschiebung (drop x) := by
  rw [sub_eq_iff_eq_add]
  refine WittVector.ext fun n => ?_
  rw [coeff_add_of_disjoint]
  · cases n with
    | zero => rw [teichmuller_coeff_zero, verschiebung_coeff_zero, zero_add]
    | succ n =>
      rw [teichmuller_coeff_pos _ _ _ (Nat.succ_pos _), add_zero, verschiebung_coeff_succ]
      rfl
  · rintro (_|n)
    · exact .inl (verschiebung_coeff_zero _)
    · exact .inr (teichmuller_coeff_pos _ _ _ (Nat.succ_pos _))

lemma phi_coeff [CharP R p] (x : W p R) (n : ℕ) :
    (phi x).coeff n = x.coeff n ^ p := coeff_frobenius_charP ..

lemma wm_phi (f : R →+* S) (x : W p R) : wm f (phi x) = phi (wm f x) := by
  unfold phi
  refine WittVector.ext fun n => ?_
  rw [wm_coeff, coeff_frobenius, coeff_frobenius]
  exact MvPolynomial.comp_aeval_apply x.coeff f.toIntAlgHom _

lemma wm_phi_matrix {ι : Type} (f : R →+* S) (M : Matrix ι ι (W p R)) :
    (M.map phi).map (wm f) = (M.map (wm f)).map phi :=
  Matrix.ext fun _ _ => wm_phi ..

lemma desc_phi {ι : Type} (f : R →+* S) {M : Matrix ι ι (W p S)}
    (h : M.Descends (wm f)) : (M.map phi).Descends (wm f) := by
  obtain ⟨N,rfl⟩ := h
  exact ⟨N.map phi, wm_phi_matrix ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
