module

import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeProjection
import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeHypersurface
import OAI.NumberTheory.Transcendence.Groups.Affine.IrredCert
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Equations of degree bounded by degree
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

variable {I : Type} [Finite I] {s : Set (I → ℂ)}

private lemma hypersurface (hi : ZI s) (hc : ZC s) (hd : Nat.card I = dimZ s + 1)
    {x} (hx : x ∉ s) :
    ∃ p : MvPolynomial I ℂ, p.totalDegree ≤ deg s ∧ s = {x | eval x p = 0} := by
  obtain ⟨P,h⟩ := hc.equations Imm.id
  rw [h,mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,-,hq,g⟩ := (zi_iff_zIrreducible.mp hi).exists_irreducible_rel
    (show p ≠ 0 by rintro rfl; exact hx (map_zero _)) (fun _ hy => (h.subset hy) p hp)
  let t := {x | eval x q = 0}
  let := Fintype.ofFinite I
  have it : ZI t := zi_iff_zIrreducible.mpr (zIrreducible_eval_zero hq)
  have ht : dimZ t < Nat.card I := by
    by_contra! ht
    rw [← dimZ_univ_pi_complex] at ht
    have e := (zi_univ_pi_complex I).eq_of_dimZ it.nonempty
      (zc_iff_zClosed.mpr ((regular_id.mv_eval q).zClosed_eq_zero)) (subset_univ _) ht
    exact hq.ne_zero (MvPolynomial.funext fun x => (show eval x q = 0 from e.ge (mem_univ x)).trans (map_zero _).symm)
  have E := it.eq_of_dimZ hi.nonempty hc g (by omega)
  exact ⟨q,totalDegree_le hq E hd,E⟩

open PolyAction

lemma separate (hi : ZI s) (hc : ZC s) {x} (hx : x ∉ s) :
    ∃ p : MvPolynomial I ℂ, p.totalDegree ≤ deg s ∧ (∀ y ∈ s, aeval y p = 0) ∧
      aeval x p ≠ 0 := by
  let := Fintype.ofFinite I
  obtain ⟨q,hq,hd,hx⟩ := (zc_iff_zClosed.mp hc).linear_separation hi.nonempty rfl hx
  obtain ⟨p,hp,e⟩ := hypersurface (hi.image (morph_of_regular (regular_linearProj q)))
    (zc_iff_zClosed.mpr hq) (by rw [dimZ_eq_zdim,hd,Nat.card_fin]) hx
  let g := affine (Matrix.of q) 0
  have he (y i) : eval y (g i) = linearProj q y i := by
    unfold g
    rw [eval_affine, add_zero]
    rfl
  have test (y : I → ℂ) : aeval y (bind₁ g p) = 0 ↔ linearProj q y ∈ linearProj q '' s := by
    rw [aeval_bind₁]
    simp only [aeval_eq_eval,he,e]
    rfl
  refine ⟨_, ?_, (fun y hy => (test y).mpr ⟨y,hy,rfl⟩), hx ∘ (test x).mp⟩
  have d (i) : (g i).totalDegree ≤ 1 := totalDegree_affine_le _ _ _
  exact (totalDegree_bind₁_le d p).trans ((Nat.mul_one _).le.trans
    (hp.trans (linear_image hi _ _ d he)))

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
