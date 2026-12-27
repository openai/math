module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Radical

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# A quotient of an inertia representation

Extract a field-valued quotient on which inertia acts by a power
of the fundamental character. We can use the same (high) level
for the entire filtration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open BSD.Modular
open scoped LocalNorm

variable {p : Nat.Primes} {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

variable (ρ : Iq p →* Module.End (ZMod p) V) (lc : IsLocallyConstant ρ)
variable [Nontrivial V]

open Filter in
include lc in
private lemma covector :
    ∃ f : V →ₗ[ZMod p] ZMod p, f ≠ 0 ∧
      ∀ w : Iq p, w.val ∈ Wq p → ∀ x, f (ρ w x) = f x := by
  let H := ((Wq p).subgroupOf (Iq p)).map ρ.toHomUnits
  have hp : IsPGroup p.val H := by
    rintro ⟨_, w, hw, rfl⟩
    have ht : Tendsto (fun n : ℕ => w ^ p.val ^ n) atTop (nhds 1) :=
      tendsto_subtype_rng.mpr (Wq_tendsto hw)
    obtain ⟨n, hn⟩ := (ht.eventually ((IsLocallyConstant.iff_eventually_eq _).mp lc 1)).exists
    rw [map_pow, map_one] at hn
    exact ⟨n, Subtype.ext (Units.ext hn)⟩
  let D := Module.Dual (ZMod p) V
  let : MulAction H D := {
    smul g f := f ∘ₗ g.val⁻¹.val
    one_smul f := by change f ∘ₗ (1⁻¹ : (Module.End _ V)ˣ).val = f; rw [inv_one]; rfl
    mul_smul g h f := by change f ∘ₗ (g.val * h.val)⁻¹.val = _; rw [mul_inv_rev]; rfl }

  have : Finite D := Finite.of_injective _ DFunLike.coe_injective
  have hd : p.val ∣ Nat.card D := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  obtain ⟨f, hf, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hd
    (a := 0) (fun _ => rfl)
  refine ⟨f, hne.symm, fun w hw x => ?_⟩
  let g : H := ⟨ρ.toHomUnits w, w, hw, rfl⟩
  have he : f ∘ₗ g.val⁻¹⁻¹.val = f := hf g⁻¹
  rw [inv_inv] at he
  exact DFunLike.congr_fun he x

variable (L : Radical p)

include lc in
private lemma eigen :
    ∃ (z : k p) (f : V →ₗ[ZMod p] k p), f ≠ 0 ∧
      (∀ x, f (ρ L.τ x) = z * f x) ∧
      ∀ w : Iq p, w.val ∈ Wq p → ∀ x, f (ρ w x) = f x := by
  let S : Submodule (k p) (V →ₗ[ZMod p] k p) := {
    carrier := {f | ∀ w : Iq p, w.val ∈ Wq p → ∀ x, f (ρ w x) = f x}
    zero_mem' _ _ _ := rfl
    add_mem' hf hg w hw x := congrArg₂ (· + ·) (hf w hw x) (hg w hw x)
    smul_mem' a _ hf w hw x := congrArg (a • ·) (hf w hw x) }
  let i : S →ₗ[k p] (V → k p) := ⟨⟨fun f => f.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have := Module.Finite.of_injective i (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  have : Nontrivial S := by
    obtain ⟨f, hn, hf⟩ := covector ρ lc
    let g : S := ⟨Algebra.linearMap _ _ ∘ₗ f, fun w hw x =>
      congrArg (algebraMap _ _) (hf w hw x)⟩
    refine ⟨g, 0, fun e => hn (LinearMap.ext fun x => (algebraMap _ (k p)).injective ?_)⟩
    change g.val x = algebraMap _ _ 0
    rw [e, map_zero]
    rfl
  let T : Module.End (k p) S := {
    toFun f := ⟨f.val ∘ₗ ρ L.τ, fun w hw x => by
      have e := f.prop (L.τ * w * L.τ⁻¹) (Wq_conj hw _) (ρ L.τ x)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at e
      exact e⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (K := k p) (V := S) T
  obtain ⟨f, hf⟩ := hz.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hf
  exact ⟨z, f.val, fun e => hf.2 (Subtype.ext e),
    fun x => congrArg (fun g : S => g.val x) hf.1, f.prop⟩

/-- Field quotient, with level and fitted power of the fundamental character. -/
structure Sector {p : Nat.Primes} (L : Radical p) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (ρ : Iq p →* Module.End (ZMod p) V)
    (F : Type) [Field F] [Algebra (ZMod p) F] where
  q : V →ₗ[ZMod p] F
  surj : Function.Surjective q
  u : Iq p → Fˣ
  action (σ) (x) : q (ρ σ x) = (u σ).val * q x
  div : Module.finrank (ZMod p) F ∣ L.D
  ι : F →ₐ[ZMod p] k p
  a : ℕ
  fit (σ) : ι (u σ).val = L.ω σ ^ a

lemma pow_level {F : Type} [Field F] [Algebra (ZMod p) F] [Finite F]
    (hd : Module.finrank (ZMod p) F ∣ L.D) (u : Fˣ) : u.val ^ L.N = 1 := by
  classical
  let := Fintype.ofFinite F
  have h : Fintype.card F - 1 ∣ L.N := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact Nat.pow_sub_one_dvd_pow_sub_one _ hd
  obtain ⟨j, hj⟩ := h
  rw [hj, pow_mul, FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, one_pow]

omit [Nontrivial V] [Finite V] in
include lc in
private lemma fill {F : Type} [Field F] [Algebra (ZMod p) F] [Finite F]
    (hd : Module.finrank (ZMod p) F ∣ L.D)
    (ι : F →ₐ[ZMod p] k p) (q : V →ₗ[ZMod p] F) (hq : Function.Surjective q)
    (x : F) (hτ : ∀ v, q (ρ L.τ v) = x * q v)
    (hw : ∀ w : Iq p, w.val ∈ Wq p → ∀ v, q (ρ w v) = q v) :
    Nonempty (Sector L ρ F) := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hq 1
    have := hτ (ρ L.τ⁻¹ v)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      hv, zero_mul] at this
    exact one_ne_zero this
  let z := Units.mk0 x hx
  have : ι z.val ^ L.N = 1 := by rw [← map_pow, pow_level L hd, map_one]
  obtain ⟨a, -, ha⟩ := L.primitive.eq_pow_of_pow_eq_one this
  let S : Set (Module.End (ZMod p) V × k p) :=
    {b | ∃ u : Fˣ, ι u.val = b.2 ^ a ∧ ∀ v, q (b.1 v) = u.val * q v}
  have all (σ) : ∃ u : Fˣ, ι u.val = L.ω σ ^ a ∧ ∀ v, q (ρ σ v) = u.val * q v := by
    refine L.gen.induction' (P := fun σ => (ρ σ, L.ω σ) ∈ S) σ
      ⟨lc.prodMk L.ω_lc (Sᶜ)⟩ (fun n w h => ⟨z ^ n, ?_, ?_⟩)
    · change ι _ = L.ω (L.τ ^ n * w) ^ _
      rw [map_mul, L.ω_wild h, mul_one, map_pow, ← pow_mul, mul_comm n, pow_mul, ha,
        Units.val_pow_eq_pow_val, map_pow]
    · change ∀ v, q (ρ (L.τ ^ n * w) v) = _
      induction n with
      | zero => simpa using hw w h
      | succ n ih =>
        intro v
        rw [pow_succ', pow_succ', mul_assoc, map_mul, Module.End.mul_apply, hτ, ih,
          ← mul_assoc]; rfl
  choose u hu hu' using all
  exact ⟨⟨q, hq, u, hu', hd, ι, a, hu⟩⟩

open IntermediateField

include lc in
theorem sector (hd : ∀ n, 0 < n → n ≤ Module.finrank (ZMod p) V → n ∣ L.D) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Algebra (ZMod p) F, Finite F ∧ Nonempty (Sector L ρ F) := by
  obtain ⟨z, f, hf, he, hw⟩ := eigen ρ lc L
  let F := (ZMod p)⟮z⟯
  have hz := Algebra.IsIntegral.isIntegral (R := ZMod p) z
  have : Module.Finite (ZMod p) F := adjoin.finiteDimensional hz
  have hfin : Finite F := Module.finite_of_finite (ZMod p)
  let b : PowerBasis (ZMod p) F := adjoin.powerBasis hz
  have hb : (b.gen : k p) = z := by rw [adjoin.powerBasis_gen]; rfl
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by_contra fun h => hf (LinearMap.ext (not_exists_not.mp h))
  obtain ⟨g, hg⟩ : ∃ g : k p →ₗ[F] F, g (f v) = 1 :=
    Module.Projective.exists_dual_eq_one F hv
  let q := g.restrictScalars (ZMod p) ∘ₗ f
  have eq x : q (ρ L.τ x) = b.gen * q x := by
    change g (f _) = _
    rw [he, ← hb]
    exact g.map_smul b.gen _
  have surj : Function.Surjective q := by
    have ha (n : ℕ) : b.gen ^ n ∈ q.range := by
      induction n with
      | zero => rw [pow_zero]; exact ⟨v, hg⟩
      | succ n ih =>
        obtain ⟨x, hx⟩ := ih
        exact ⟨ρ L.τ x, by rw [eq, hx, pow_succ']⟩
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [b.basis_eq_pow]
    exact ha _
  have hd' := hd _ Module.finrank_pos (LinearMap.finrank_le_finrank_of_surjective surj)
  exact ⟨F, _, _, hfin, fill ρ lc L hd' F.val q surj b.gen eq (fun w h x =>
    congrArg g (hw w h x))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
