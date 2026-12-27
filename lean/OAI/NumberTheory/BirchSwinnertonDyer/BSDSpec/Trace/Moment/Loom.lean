module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Weil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Tells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate

/-! # Tensors to geometric Hom -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD BSD.Common Abelian Filter
open scoped TensorProduct

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

/-- First row. -/
abbrev bulk (A B : AV K) := (A.tateRep ℓ).tprod (B.tateRep ℓ)

/-- Symmetric or exterior square row. -/
abbrev piece (A : AV K) (s : Mode) := half (A.tateRep ℓ) s

abbrev net (A B : AV K) := (bulk ℓ A B).twist (invMonoidHom.comp (cyclo K ℓ ^ 1))

omit [NumberField K] in
lemma lc_room (A B : AV K) :
    IsLocallyConstant (galRoom A.toGS B.toGS Ω ℂ) := by
  apply lc_ker
  have : (galRoom A.toGS B.toGS Ω ℂ).ker = (onHom A.toGS B.toGS).ker :=
    SetLike.ext (galRoom_ker _ _ ℂ)
  rw [this]
  exact onHom_open A.toGS B.toGS

namespace Polar

variable {A : AV K} (p : Polar A) (B : AV K)

/-- The polarization identification. -/
def toMap : net ℓ A B ≃ₗ[ℂ] (A.VpC ℓ →ₗ[ℂ] B.VpC ℓ) :=
  (TensorProduct.congr (p.form ℓ) (.refl ..)).trans (dualTensorHomEquiv ..)

lemma toMap_tmul (x : A.VpC ℓ) (y : B.VpC ℓ) (z) :
    p.toMap ℓ B (x ⊗ₜ y) z = p.form ℓ x z • y := rfl

lemma toMap_comm (g : Galois K) (t : net ℓ A B) (z : A.VpC ℓ) :
    p.toMap ℓ B ((net ℓ A B).ρ g t) (A.ρVC ℓ g z) =
      B.ρVC ℓ g (p.toMap ℓ B t z) := by
  induction t using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add,LinearMap.add_apply,e,f]
  | tmul x y =>
    have e : (net ℓ A B).ρ g (x ⊗ₜ y) =
        (cyclo K ℓ g)⁻¹ • (A.ρVC ℓ g x ⊗ₜ[ℂ] B.ρVC ℓ g y) := by
      change (((cyclo K ℓ)^1) g)⁻¹ • ((bulk ℓ A B).ρ g (x ⊗ₜ y)) = _
      rw [pow_one]; rfl
    rw [e,map_smul,LinearMap.smul_apply,toMap_tmul,toMap_tmul,form_gal,smul_smul,
      inv_mul_cancel_left₀ ((Group.isUnit g).map (cyclo K ℓ)).ne_zero,map_smul]

lemma toMap_adj (t : net ℓ A A) (z w : A.VpC ℓ) :
    p.form ℓ (p.toMap ℓ A t z) w =
      -p.form ℓ z (p.toMap ℓ A (swap (A.tateRep ℓ) t) w) := by
  induction t using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add,LinearMap.add_apply,neg_add,e,f]
  | tmul x y =>
    rw [toMap_tmul, show swap (A.tateRep ℓ) (x ⊗ₜ y) = y ⊗ₜ x from rfl,
      toMap_tmul,map_smul,map_smul,LinearMap.smul_apply,skew ℓ p x]
    simp only [smul_eq_mul]
    ring

def enter : Room A.toGS B.toGS Ω ℂ →ₗ[ℂ] net ℓ A B :=
  (p.toMap ℓ B).symm.toLinearMap ∘ₗ evalGeom ℓ

lemma toMap_enter (u) : p.toMap ℓ B (p.enter ℓ B u) = evalGeom ℓ u :=
  (p.toMap ℓ B).apply_symm_apply _

lemma enter_comm (g : Galois K) (u) :
    p.enter ℓ B (galRoom _ _ _ _ g u) = (net ℓ A B).ρ g (p.enter ℓ B u) := by
  apply (p.toMap ℓ B).injective
  refine LinearMap.ext fun x => ?_
  have : Function.Surjective (A.ρVC ℓ g) := fun y =>
    ⟨A.ρVC ℓ g⁻¹ y, by rw [← Module.End.mul_apply,← map_mul]; simp⟩
  obtain ⟨x,rfl⟩ := this x
  rw [toMap_enter, evalGeom_gal, toMap_comm, toMap_enter]

lemma enter_flip (u) :
    swap (A.tateRep ℓ) (p.enter ℓ A u) = -p.enter ℓ A (p.rose Ω ℂ u) := by
  apply (p.toMap ℓ A).injective
  rw [map_neg,toMap_enter]
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.neg_apply]
  apply (p.form ℓ).injective
  refine LinearMap.ext fun z => ?_
  rw [skew,← toMap_adj,toMap_enter,adjoint,skew ℓ p _ z,map_neg,neg_neg]

open scoped Topology in
lemma enter_mem (u) : p.enter ℓ B u ∈ (silkSub (net ℓ A B)).toSubmodule := by
  let R := galRoom A.toGS B.toGS Ω ℂ
  have : ∀ᶠ g in 𝓝 (1 : Galois K), R g = 1 :=
    ((lc_room A B) {1}).mem_nhds (map_one R)
  exact this.mono fun g h => by
    rw [← enter_comm,show galRoom _ _ _ _ g = _ from h]; rfl

def entire : Room A.toGS B.toGS Ω ℂ ≃ₗ[ℂ] silk (net ℓ A B) :=
  LinearEquiv.ofBijective ((p.enter ℓ B).codRestrict _ (p.enter_mem ℓ B)) (by
    constructor
    · intro x y h
      exact evalGeom_inj ℓ (by
        rw [← toMap_enter ℓ p B,← toMap_enter ℓ p B]
        exact congrArg (fun v : silk (net ℓ A B) => p.toMap ℓ B v.1) h)
    · intro t
      obtain ⟨u,e⟩ := hit ℓ _ (silk_artin (net ℓ A B)) (p.toMap ℓ B t.1) fun g h x =>
        (by rw [← toMap_comm, silk_kernel _ g h t])
      exact ⟨u, Subtype.ext ((p.toMap ℓ B).injective ((p.toMap_enter ℓ B u).trans e))⟩)

/-- Identification with smooth vectors. -/
def weave : A.spec.GeomHom B.spec ≃ₗ[ℂ] silk (net ℓ A B) :=
  (overHome A.toGS B.toGS Ω).trans (p.entire ℓ B)

lemma weave_gal (g : Galois K) (x) :
    p.weave ℓ B (A.spec.galC B.spec g x) =
      (silk (net ℓ A B)).ρ g (p.weave ℓ B x) := by
  unfold weave
  rw [LinearEquiv.trans_apply, overHome_galC]
  exact Subtype.ext (p.enter_comm ℓ B g _)

lemma weave_flip (x) :
    (p.weave ℓ A (-p.dagger Ω x)).1 = swap (A.tateRep ℓ) (p.weave ℓ A x).1 := by
  unfold weave
  rw [LinearEquiv.trans_apply,map_neg,overHome_dagger,map_neg]
  exact (p.enter_flip ℓ _).symm

end Polar

lemma compare_trace {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (e : E ≃ₗ[ℂ] F) (x : Module.End ℂ E) (y : Module.End ℂ F)
    (h : ∀ v, e (x v) = y (e v)) :
    LinearMap.trace ℂ _ x = LinearMap.trace ℂ _ y := by
  rw [← LinearMap.trace_conj' x e]
  congr 1
  ext v
  change e (x (e.symm v)) = _
  rw [h, e.apply_symm_apply]

lemma bulk_meter (A B : AV K) :
    (meter ℓ (bulk ℓ A B)).char = chi A.spec B.spec := by
  obtain ⟨p⟩ := Polar.exists A
  funext g
  exact (compare_trace _ _ _ (p.weave_gal ℓ B g)).symm

omit [NumberField K] in
lemma meter_twist (W : Rho (Galois K)) :
    meter ℓ W = silk (W.twist (invMonoidHom.comp (cyclo K ℓ ^ 1))) := rfl

private lemma piece_aux (A : AV K) (s : Mode) (d : DaggerOp A.spec) {g}
    (e : A.spec.GeomHom A.spec ≃ₗ[ℂ] silk (net ℓ A A))
    (hg : ∀ x, e (A.spec.galC A.spec g x) = (silk (net ℓ A A)).ρ g (e x))
    (he : ∀ x, (e (-d x)).1 = swap (A.tateRep ℓ) (e x).1) :
    (meter ℓ (piece ℓ A s)).char g =
      split s (chi A.spec A.spec g) (-schar A.spec d g) := by
  have : FiniteDimensional ℂ (A.spec.GeomHom A.spec) :=
    Module.Finite.equiv e.symm
  have sl : Slice s ((piece ℓ A s).twist (invMonoidHom.comp (cyclo K ℓ ^ 1)))
      (net ℓ A A) (swap (A.tateRep ℓ)) :=
    (half_slice _ s).twist _
  have h := sl.silk_trace g _ (-d) e hg he
  rw [meter_twist,h]
  unfold chi schar
  congr 1
  rw [← map_neg]
  rfl

lemma piece_meter {A : AV K} (s : Mode) (p : Polar A) (g) :
    (meter ℓ (piece ℓ A s)).char g =
      split s (chi A.spec A.spec g) (-schar A.spec (p.dagger Ω) g) := by
  exact piece_aux ℓ A s _ (p.weave ℓ A) (p.weave_gal ℓ A g) (p.weave_flip ℓ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
