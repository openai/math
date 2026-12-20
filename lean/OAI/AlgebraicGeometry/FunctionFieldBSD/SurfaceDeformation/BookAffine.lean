module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Casts
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Polynomial Scheme.Hom

variable {R : Type} [CommRing R]

theorem rawMap_Sp {A : Type} [CommRing A] (f : A →+* R) (x) :
    (Sp.map f).rawMap (Sp.raw x) = Sp.raw (f x) := by
  have := spCoord_comp_map (𝟙 (Sp R)) f x
  simpa only [Category.id_comp, spCoord_def, id_rawMap, RingHom.id_apply] using this

theorem casts_AdjoinRoot (P : R[X]) :
    Casts 1 (P.map Sp.raw) (Sp.map (AdjoinRoot.of P)) (Sp.raw (AdjoinRoot.root P)) where
  reg := by rw [map_one]; exact fun x => (Sp.regAt_raw _ x).line
  root := by
    rw [eval₂_map, show (Sp.map (AdjoinRoot.of P)).rawMap.comp Sp.raw =
      Sp.raw.comp (AdjoinRoot.of P) from RingHom.ext (rawMap_Sp (AdjoinRoot.of P))]
    rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  ext := by
    intro T a b e e'
    have : a.spCoord = b.spCoord := by
      refine AdjoinRoot.ringHom_ext ?_ e'
      refine RingHom.ext fun x => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply,
        ← spCoord_comp_map, ← spCoord_comp_map, e]
    exact ext_spCoord _ _ (RingHom.congr_fun this)
  lift := by
    intro T q v reg hv
    rw [map_one] at reg
    rw [eval₂_map] at hv
    let f := AdjoinRoot.lift q.spCoord v hv
    have r (a) : T.RegOn Set.univ (f a) := by
      intro x _
      induction a using AdjoinRoot.induction_on with | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q h k =>
        rw [map_add, map_add]
        exact h.add k
      | monomial n z =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        change T.RegAt x ((AdjoinRoot.lift _ _ hv) ((AdjoinRoot.of P) z) *
          (AdjoinRoot.lift _ _ hv) (AdjoinRoot.root P) ^ n)
        rw [AdjoinRoot.lift_of, AdjoinRoot.lift_root]
        exact (q.regAt_spCoord _ _).mul ((T.regAtSubring x).pow_mem (reg x).scheme n)
    obtain ⟨a,ha⟩ := exists_spCoord f r
    refine ⟨a,ext_spCoord _ _ (fun x => ?_),?_⟩
    · rw [spCoord_comp_map, ha]
      exact AdjoinRoot.lift_of hv
    · rw [← spCoord_def, ha]
      exact AdjoinRoot.lift_root hv

variable {d : ℕ}

theorem IsCover.of_basis [Nontrivial R] {A : Type} [CommRing A] [Algebra R A]
    (b : Module.Basis (Fin d) R A) : IsCover d (Sp.map (algebraMap R A)) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  refine ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this),
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance), fun x => ?_⟩
  refine (finrank_SpecMap_algebraMap R A x).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_nat_card_basis b, Nat.card_fin]
  rfl

theorem Book.lift_poly [Nontrivial R] {P : Polynomial (Sp R).Raw} (h : Book d 1 P) :
    ∃ Q : R[X], Q.map Sp.raw = P ∧ Q.Monic ∧ Q.natDegree = d := by
  have : P ∈ Polynomial.lifts Sp.raw := by
    refine (lifts_iff_coeff_lifts P).mpr fun i => ?_
    have := h.reg i
    rw [one_pow] at this
    exact Sp.exists_raw _ fun x _ => (this x).scheme
  obtain ⟨Q,rfl⟩ := this
  change Book _ _ (Q.map _) at h
  have : Nontrivial (Sp R).Raw := (Sp.raw_injective (R := R)).nontrivial
  have e := h.natDegree
  rw [natDegree_map_eq_of_injective Sp.raw_injective] at e
  refine ⟨Q,rfl,Sp.raw_injective ?_,e⟩
  rw [leadingCoeff, e, ← coeff_map, h.lead, map_one]

theorem Book.realize_one [Nontrivial R] {P : Polynomial (Sp R).Raw} (h : Book d 1 P) :
    ∃ (Y : Scheme) (q : Y ⟶ Sp R) (v : Y.Raw), Casts 1 P q v ∧ IsCover d q := by
  obtain ⟨Q,rfl,m,rfl⟩ := h.lift_poly
  exact ⟨_, _, _, casts_AdjoinRoot Q, IsCover.of_basis (AdjoinRoot.powerBasisAux' m)⟩

theorem Book.realize_frame [Nontrivial R] {L : (Sp R).Line} {P : Polynomial (Sp R).Raw}
    (h : Book d L P) {s : (Sp R).Rawˣ} (hs : L.Reg s.val) :
    ∃ (Y : Scheme) (q : Y ⟶ Sp R) (v : Y.Raw), Casts L P q v ∧ IsCover d q := by
  have hs' := h.scale hs.inv
  rw [mul_inv_cancel] at hs'
  obtain ⟨Y,q,v,c,b⟩ := hs'.realize_one
  have c' := c.scale hs
  rw [one_mul, ← scaleRoots_mul, Units.inv_mul, scaleRoots_one] at c'
  exact ⟨Y,q,_,c',b⟩

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
