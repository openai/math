module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.CharpolyBook
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.AlgebraicGeometry.Morphisms.IsIso

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation.LocalIso

open Function MorphismProperty Module

variable {S X Y : Scheme.{0}} (ν : X ⟶ Y) (q : Y ⟶ S)

abbrev M (q : Y ⟶ S) := Y.𝒪.self.fwd q
abbrev e (q : Y ⟶ S) := Y.𝒪.self.counit q

def push : (M q).Hom (M (ν ≫ q)) :=
  (X.𝒪.self.isPush_counit _).lift (ν.map𝒪.toMod.schemeComp (e q))

lemma push_eq (x : X) (m : M q (q (ν x))) :
    e (ν ≫ q) x (push ν q (q (ν x)) m) = ν.map𝒪 x (e q (ν x) m) :=
  (X.𝒪.self.isPush_counit _).lift_apply (ν.map𝒪.toMod.schemeComp (e q)) x m

lemma bijective_app (U : S.Opens) (h : ∀ s ∈ U, Bijective (push ν q s)) :
    Bijective (ν.map𝒪.app (q ⁻¹ᵁ U)) := by
  let a := (push ν q).homRegOn U
  have he : ν.map𝒪.app (q ⁻¹ᵁ U) ∘ (e q).app U = (e (ν ≫ q)).app U ∘ a.sec := by
    funext m
    ext x hx; exact (push_eq ν q x _).symm
  erw [← ((Y.𝒪.self.isPush_counit q).bijective_app U).of_comp_iff, he]
  exact ((X.𝒪.self.isPush_counit _).bijective_app U).comp (a.bijective_sec h)

set_option backward.isDefEq.respectTransparency.types false in
lemma iso_restrict (V : Y.Opens) (hV : IsAffineOpen V)
    (h : IsAffineOpen (ν ⁻¹ᵁ V)) (hb : Bijective (ν.map𝒪.app V)) :
    IsIso (ν ∣_ V) := by
  have : IsAffine V := hV
  rw [← ν.resLE_eq_morphismRestrict, ← isomorphisms.iff,
    HasAffineProperty.iff_of_isAffine (P := isomorphisms Scheme)]
  refine ⟨h, ?_⟩
  rw [← isomorphisms.iff, (isomorphisms _).arrow_mk_iso_iff (arrowResLEAppIso _ _ _ _),
    Scheme.Hom.appLE_eq_app, isomorphisms.iff, ConcreteCategory.isIso_iff_bijective,
    ← (X.secEquiv _).bijective.of_comp_iff']
  have he : (X.secEquiv _) ∘ ν.app V = ν.map𝒪.app V ∘ Y.secEquiv V :=
    funext (ν.secEquiv_app V)
  rw [he]
  exact hb.comp (Y.secEquiv V).bijective

lemma local_iso [IsAffineHom q] [IsAffineHom (ν ≫ q)]
    (hY : (M q).FP) (hX : (M (ν ≫ q)).FP) (s : S)
    (hb : Bijective (push ν q s)) :
    ∃ U : S.Opens, s ∈ U ∧ IsIso (ν ∣_ (q ⁻¹ᵁ U)) := by
  have he := (hX s).eventually_bijective (hY.ft s) ((push ν q).homRegAt s) hb
  obtain ⟨U,hU,hs,h⟩ := ModSh.exists_affine he
  exact ⟨U,hs,iso_restrict _ _ (IsAffineHom.isAffine_preimage U hU)
    (IsAffineHom.isAffine_preimage (f := ν ≫ q) U hU)
    (bijective_app ν q U (fun _ hy => h hy))⟩

variable {k : Type} [Field k] {d : ℕ}

lemma detect {R P Q : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (b : Basis (Fin d) R P) (c : Basis (Fin d) R Q)
    (f : P →ₗ[R] Q) (σ : R →+* k) [IsLocalHom σ]
    (g : Fin d → Q →ₛₗ[σ] k) (m : Fin d → P)
    (a : Fin d → k) (ha : Injective a)
    (h : ∀ i j, g i (f (m j)) = (a i)^j.val) :
    Bijective f := by
  let M := b.constr R m
  let G := Matrix.of fun i j => g i (c j)
  have e : G * σ.mapMatrix (LinearMap.toMatrix b c (f.comp M)) = Matrix.vandermonde a := by
    ext i j
    rw [Matrix.mul_apply, Matrix.vandermonde_apply, ← h]
    rw [← c.sum_repr (f (m j))]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [LinearMap.map_smulₛₗ, smul_eq_mul, mul_comm]
    simp [G, LinearMap.toMatrix_apply, M]
  have hu := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
  rw [← e, Matrix.det_mul, ← RingHom.map_det, IsUnit.mul_iff, isUnit_map_iff,
    LinearMap.toMatrix_comp _ b, Matrix.det_mul, IsUnit.mul_iff] at hu
  exact (LinearEquiv.ofIsUnitDet hu.2.1).bijective

abbrev σ (s : S.pt k) : S.𝒪 s.support →+* k := s.evalOs

lemma eval (s : S.pt k) (x : X.pt k) (h : (ν ≫ q).pt x = s) :
    ∃ g : (M (ν ≫ q)) s.support →ₛₗ[σ s] k,
      ∀ (m : (M q).Raw) (u : Y.Raw),
        (∀ y, e q y (m (q y)) = u y) →
        g (push ν q _ (m s.support)) = x.eval (ν.rawMap u) := by
  subst s
  refine ⟨{
    toFun := fun m => x.evalOs (e (ν ≫ q) x.support m)
    map_add' := fun _ _ => by erw [map_add, map_add]
    map_smul' := fun c m => by
      erw [LinearMap.map_smulₛₗ, smul_eq_mul, map_mul]
      unfold σ
      rw [Scheme.pt.evalOs_pt]
      rfl
  },fun m u hm => ?_⟩
  change x.evalOs (e _ _ _) = _
  erw [push_eq, hm]
  rfl

lemma lift {L : S.Line} {u} (hu : (q.lineMap L).Reg u) :
    ∃ m : (M q).Raw, ∀ y, e q y (m (q y)) = u y := by
  let f := Y.𝒪.self.smulMap u hu
  obtain ⟨s,hs⟩ := ((Y.𝒪.self.isPush_counit q).twist L).bijective_sections.2
    (f.sections (1 : Y.𝒪.Sections))
  refine ⟨fun z => s z (), fun y => ?_⟩
  exact (congrArg (fun t => t y ()) hs).trans (mul_one _)

/-- An arrow between two degree-d covers is iso over a neighborhood of s
if the fiber contains d points separated by one section on the target. -/
theorem iso_cover [IsLocallyNoetherian S]
    (hX : IsCover d (ν ≫ q)) (hY : IsCover d q)
    {L : S.Line} {u} (hu : (q.lineMap L).Reg u)
    (s : S.pt k) (a : Fin d → k) (ha : Injective a)
    (roots : ∀ i, ∃ x : X.pt k, (ν ≫ q).pt x = s ∧ x.eval (ν.rawMap u) = a i) :
    ∃ U : S.Opens, s.support ∈ U ∧ IsIso (ν ∣_ (q ⁻¹ᵁ U)) := by
  have := hX.finite
  have := hY.finite
  have hx := hX.rank_fwd
  have hy := hY.rank_fwd
  apply local_iso ν q hy.fp hx.fp
  choose x e h using roots
  choose g hg using fun i => eval ν q s (x i) (e i)
  have hp (j : Fin d) : (q.lineMap (L^j.val)).Reg (u^j.val) := by rw [map_pow]; exact hu.pow _
  choose m hm using fun j => lift q (hp j)
  have : IsLocalHom (σ s) := inferInstanceAs (IsLocalHom s.evalOs)
  refine detect (hy.exists_basis s.support).some (hx.exists_basis s.support).some _
    (σ s) g (fun j => m j s.support) a ha (fun i j => ?_)
  rw [hg i _ _ (hm j), map_pow, map_pow, h]

end Deformation.LocalIso
end OAI.AlgebraicGeometry.FunctionFieldBSD
