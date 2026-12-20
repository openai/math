module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.BasedFaces
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Basis from constant rank
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

variable {X Y : Scheme.{0}}

namespace AlgebraicGeometry.IsAffineOpen

lemma isPullback_app_fromSpec {X Y : Scheme} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    IsPullback hV.fromSpec (Spec.map (f.app U)) f hU.fromSpec := by
  have w := SpecMap_appLE_fromSpec f hU hV le_rfl
  rw [f.appLE_eq_app] at w
  exact (IsOpenImmersion.isPullback _ _ _ _ w.symm (by simp)).flip

end AlgebraicGeometry.IsAffineOpen

open CommRingCat (ofHom)

lemma RingHom.exists_based_of_pb {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A]
    (g : A →+* B) {f : X ⟶ Y} [IsFinite f] [AlgebraicGeometry.Flat f] {n : ℕ} (hr : ∀ y, f.finrank y = n)
    {i j} (sq : IsPullback j (Spec.map (ofHom g)) f i) :
    ∃ b : Fin n → B, g.Based b := by
  let := g.toAlgebra
  have : Module.Finite A B := (IsFinite.SpecMap_iff (ofHom g)).mp
    (MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance)
  have : Module.Flat A B := (Flat.SpecMap_iff (f := ofHom g)).mp
    (MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq inferInstance)
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  have w := Scheme.Hom.finrank_SpecMap_algebraMap A B (IsLocalRing.closedPoint A)
  rw [Module.rankAtStalk_eq_finrank_of_free] at w
  have r : Module.finrank A B = n :=
    w.symm.trans ((Scheme.Hom.finrank_of_isPullback _ _ _ _ sq _).trans (hr _))
  let b := Module.finBasisOfFinrankEq A B r
  exact ⟨b, (g.based_iff _).mpr ⟨b, rfl⟩⟩

namespace AlgebraicGeometry.Scheme.Hom

open OverPoint

variable [EtIntegralBC.{0}] (f : X ⟶ Y) [IsFinite f] [Flat f] {n : ℕ}

lemma exists_based_diagFiber (hr : ∀ y, f.finrank y = n) (y : Y.GeomPt) :
    ∃ b : Fin n → _, (y.diagFiber f).Based b := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y.center) (U := ⊤) trivial
  exact RingHom.exists_based_of_pb _ hr ((isPullback_SpecMap_of_isPushout _ _ _ _
    (y.pushout_fiber f hU hy)).paste_horiz
      (hU.isPullback_app_fromSpec f (IsAffineHom.isAffine_preimage U hU)))

lemma exists_based_r0 (hr : ∀ y, f.finrank y = n) :
    ∃ b : Fin n → X.R0, f.r0.Based b := by
  choose c hc using f.exists_based_diagFiber hr
  choose b hb using fun i => (bijective_fiberR0 f).2 (fun y => c y i)
  exact ⟨b, (f.r0_based_iff b).mpr fun y =>
    (hc y).congr (funext fun i => (congrFun (hb i) y).symm)⟩

end AlgebraicGeometry.Scheme.Hom
