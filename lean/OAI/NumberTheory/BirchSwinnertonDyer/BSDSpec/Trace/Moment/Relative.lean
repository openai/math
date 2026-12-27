module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Home
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops

import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent

/-!
# Relative Hom with coefficients

Two kinds of scalar extension are in view. R (e.g., ℚ or ℂ) is
the coefficient field tensoring the Hom groups. L extends the
field of definition. We also define Rosati in this generality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Moment

open Abelian BSD.Common CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]

/-- Hom with coefficients in R after base change along K → L. -/
abbrev Room (A B : GS K) (L R : Type) [Field L] [Algebra K L] [Field R] :=
  R ⊗[ℤ] A.HomOver B L

variable {A B C : GS K}
variable {L M N : Type} [Field L] [Algebra K L] [Field M] [Algebra K M] [Field N] [Algebra K N]
variable {R : Type} [Field R]

/-- Base change on Hom. -/
def move (i : L →ₐ[K] M) : Room A B L R →ₗ[R] Room A B M R :=
  (A.mapOverAddHom B i).toIntLinearMap.baseChange R

lemma move_tmul (i : L →ₐ[K] M) (x : R) (f : A.HomOver B L) :
    move i (x ⊗ₜ f) = x ⊗ₜ (f.mapOver i) :=
  rfl

lemma move_injective [CharZero R] (i : L →ₐ[K] M) :
    Function.Injective (move i : Room A B L R →ₗ[R] _) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (GS.mapOver_injective _)

lemma move_id (u : Room A B L R) : move (.id _ _) u = u := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e g => rw [map_add, e, g]
  | tmul => rfl

lemma move_move (i : L →ₐ[K] M) (j : M →ₐ[K] N) (u : Room A B L R) :
    move j (move i u) = move (j.comp i) u := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e g => simp only [map_add, e, g]
  | tmul => rw [move_tmul, move_tmul, move_tmul, GS.NatHom.mapOver_mapOver]

lemma move_tcomp (i : L →ₐ[K] M) (u : Room B C L R) (v : Room A B L R) :
    move i (tcomp u v) = tcomp (move i u) (move i v) := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e g => simp [e, g]
  | tmul =>
    induction v using _root_.TensorProduct.inductionOn with
    | add _ _ e g => simp [e, g]
    | tmul =>
      rw [move_tmul, move_tmul, tcomp_tmul, tcomp_tmul, move_tmul, GS.NatHom.comp_mapOver]

/-- A ground-field arrow in the room. -/
abbrev coreMap (L R : Type) [Field L] [Algebra K L] [Field R] (f : A ⟶ B) :
    Room A B L R :=
  1 ⊗ₜ f.baseChange L

lemma move_coreMap (i : L →ₐ[K] M) (f : A ⟶ B) :
    move i (coreMap L R f) = coreMap M R f := by
  rw [coreMap, move_tmul, GS.NatHom.baseChange_mapOver]

lemma move_ground (i : K →ₐ[K] L) (x : R) (f : A ⟶ B) :
    move i (x ⊗ₜ f : Room A B K R) = x ⊗ₜ f.baseChange L := by
  change move i (x ⊗ₜ f.baseChange K) = _
  rw [move_tmul, GS.NatHom.baseChange_mapOver]

/-- Galois action on Hom with coefficients. -/
def galRoom (A B : GS K) (L R : Type) [Field L] [Algebra K L] [Field R] :
    Representation R (L ≃ₐ[K] L) (Room A B L R) where
  toFun g := move g.toAlgHom
  map_one' := LinearMap.ext move_id
  map_mul' g h := LinearMap.ext fun u => (move_move h.toAlgHom g.toAlgHom u).symm

lemma galRoom_tmul (g : L ≃ₐ[K] L) (x : R) (f : A.HomOver B L) :
    galRoom A B L R g (x ⊗ₜ f) = x ⊗ₜ f.gal g := rfl

/-! ## Cancelling isogenies -/

lemma tcomp_bijective (R : Type) [Field R] [CharZero R]
    (A : GS K) {f : B ⟶ C} (h : f.IsIsogeny) :
    Function.Bijective (tcomp ((1 : R) ⊗ₜ f) : R ⊗[ℤ] (A ⟶ B) →ₗ[R] _) := by
  obtain ⟨n, hn, g, hfg, hgf⟩ := h
  have hn' : (n : R) ≠ 0 := by exact_mod_cast hn.ne'
  let v := (n : R)⁻¹ ⊗ₜ[ℤ] g
  have l : tcomp v ((1 : R) ⊗ₜ f) = 1 ⊗ₜ 𝟙 B := by
    rw [tcomp_tmul, mul_one, hfg, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_inv_cancel₀ hn']
  have r : tcomp ((1 : R) ⊗ₜ f) v = 1 ⊗ₜ 𝟙 C := by
    rw [tcomp_tmul, one_mul, hgf, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_inv_cancel₀ hn']
  constructor
  · intro x y e
    have := congrArg (tcomp v) e
    rwa [← tcomp_assoc, ← tcomp_assoc, l, id_tcomp, id_tcomp] at this
  · intro x
    exact ⟨tcomp v x, by rw [← tcomp_assoc, r, id_tcomp]⟩

/-- Postcomposition by an isogeny. -/
def post (A : GS K) (L R : Type) [Field L] [Algebra K L] [Field R] [CharZero R]
    {f : B ⟶ C} (h : f.IsIsogeny) :
    Room A B L R ≃ₗ[R] Room A C L R :=
  LinearEquiv.ofBijective _ (tcomp_bijective R _ (h.bc _))

lemma post_apply [CharZero R] {f : B ⟶ C} (h : f.IsIsogeny) (u : Room A B L R) :
    post A L R h u = tcomp (coreMap L R f) u := rfl

lemma post_move [CharZero R] (i : L →ₐ[K] M) {f : B ⟶ C} (h : f.IsIsogeny)
    (u : Room A B L R) :
    post A M R h (move i u) = move i (post A L R h u) := by
  rw [post_apply, post_apply, move_tcomp, move_coreMap]

/-! ## Comparison to specification -/

def overHome (A B : GS K) (L : Type) [Field L] [Algebra K L] :
    (A.spec.over L).HomC (B.spec.over L) ≃ₗ[ℂ] Room A B L ℂ :=
  home (A.bc (algebraMap K L)) (B.bc (algebraMap K L))

lemma overHome_tmul (x : ℂ) (f : A.HomOver B L) :
    overHome A B L (x ⊗ₜ f.specOver) = x ⊗ₜ f :=
  rfl

lemma overHome_comp (A B C : GS K) (f g) :
    overHome A C L (Points.compC f g) = tcomp (overHome B C L g) (overHome A B L f) :=
  home_comp (A.bc _) (B.bc _) (C.bc _) f g

lemma overHome_self (f : A.spec.HomC B.spec) :
    overHome A B K f = home A B f :=
  rfl

local notation "Ω" => AlgebraicClosure K

lemma overHome_geometricC (i : K →ₐ[K] Ω) (u : A.spec.HomC B.spec) :
    overHome A B Ω (A.spec.geometricC B.spec u) = move i (overHome A B K u) := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e f => rw [map_add, map_add, map_add, map_add, e, f]
  | tmul x f =>
    exact (move_ground i x (Points.homEquiv A B f)).symm

lemma overHome_galC (σ : Galois K) (u : A.spec.GeomHom B.spec) :
    overHome A B Ω (A.spec.galC B.spec σ u) = galRoom A B Ω ℂ σ (overHome A B Ω u) := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e f => rw [map_add, map_add, map_add, map_add, e, f]
  | tmul x f =>
    let g : A.HomOver B Ω := Points.homEquiv _ _ f
    change overHome A B Ω (x ⊗ₜ g.specOver.gal σ) = x ⊗ₜ g.gal σ
    rw [← GS.NatHom.spec_gal, overHome_tmul]

lemma geometricC_injective (A B : GS K) :
    Function.Injective (A.spec.geometricC B.spec) := by
  intro u v e
  have t := congrArg (overHome A B Ω) e
  rw [overHome_geometricC (Algebra.ofId K Ω), overHome_geometricC (Algebra.ofId K Ω)] at t
  exact (overHome A B K).injective (move_injective _ t)

end BSDSpec.Trace.Moment

namespace BSDSpec.Trace.Moment

open Abelian BSD.Common CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]

/-! ## Rosati -/

open AV

/-- A polarization. -/
structure Polar (A : AV K) where
  u : A.Hom A.dual
  pol : IsPolarization u

variable {A : AV K}

lemma Polar.exists (A : AV K) : Nonempty (Polar A) :=
  let ⟨u,h⟩ := A.exists_isPolarization
  ⟨⟨u,h⟩⟩

namespace Polar

variable (p : Polar A) (L R : Type) [Field L] [Algebra K L] [Field R]

lemma isog : p.u.IsIsogeny :=
  p.pol.isIsogeny

def dualRoom (A : AV K) :
    Room A.toGS A.toGS L R →ₗ[R] Room A.dual.toGS A.dual.toGS L R :=
  let f : A.HomOver A.toGS L →+ A.dual.HomOver A.dual.toGS L :=
    { toFun := dualOver
      map_zero' := dualOver_zero
      map_add' := dualOver_add }
  f.toIntLinearMap.baseChange R

variable [CharZero R]

/-- Relative Rosati operator. -/
def rose : Module.End R (Room A.toGS A.toGS L R) :=
  (post A.toGS L R p.isog).symm.toLinearMap ∘ₗ
    tcomp.flip (coreMap L R p.u) ∘ₗ dualRoom L R A

variable {L R} {M : Type} [Field M] [Algebra K M]

lemma post_rose (x : Room A.toGS A.toGS L R) :
    post A.toGS L R p.isog (p.rose L R x) =
      tcomp (dualRoom L R A x) (coreMap L R p.u) :=
  (post A.toGS L R p.isog).apply_symm_apply _

lemma post_rose_tmul (x : R) (f : A.HomOver A.toGS L) :
    post A.toGS L R p.isog (p.rose L R (x ⊗ₜ f)) =
      x ⊗ₜ (p.u.baseChange L ≫ dualOver f) := by
  rw [post_rose]
  exact congrArg (fun y => y ⊗ₜ[ℤ] (p.u.baseChange L ≫ dualOver f)) (mul_one x)

lemma rose_id :
    p.rose L R (1 ⊗ₜ 𝟙 _) = 1 ⊗ₜ 𝟙 _ := by
  apply (post A.toGS L R p.isog).injective
  rw [post_rose_tmul, dualOver_id, Category.comp_id, post_apply, tcomp_id]

lemma rose_move (i : L →ₐ[K] M) (x : Room A.toGS A.toGS L R) :
    p.rose M R (move i x) = move i (p.rose L R x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add, e, f]
  | tmul x f =>
    apply (post A.toGS M R p.isog).injective
    rw [post_move, move_tmul, post_rose_tmul, post_rose_tmul, move_tmul,
      dualOver_mapOver, GS.NatHom.comp_mapOver, GS.NatHom.baseChange_mapOver]

lemma rose_gal (σ : L ≃ₐ[K] L) :
    Commute (p.rose L R) (galRoom A.toGS A.toGS L R σ) :=
  LinearMap.ext (p.rose_move σ.toAlgHom)

variable (L)

/-- Transport to the specification Hom. -/
def dagger : Module.End ℂ ((A.spec.over L).HomC (A.spec.over L)) :=
  (overHome A.toGS A.toGS L).symm.conj (p.rose L ℂ)

lemma overHome_dagger (x) :
    overHome A.toGS A.toGS L (p.dagger L x) =
      p.rose L ℂ (overHome A.toGS A.toGS L x) :=
  (overHome A.toGS A.toGS L).apply_symm_apply _

lemma descends :
    A.spec.Descends (p.dagger (AlgebraicClosure K)) (p.dagger K) := by
  intro x
  apply (overHome A.toGS A.toGS (AlgebraicClosure K)).injective
  let i := Algebra.ofId K (AlgebraicClosure K)
  rw [overHome_dagger, overHome_geometricC i, overHome_geometricC i, rose_move]
  exact congrArg (move i) (p.overHome_dagger K x)

end Polar

end BSDSpec.Trace.Moment

end OAI.NumberTheory.BirchSwinnertonDyer
