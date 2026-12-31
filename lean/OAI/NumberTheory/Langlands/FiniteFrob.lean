module

public import OAI.NumberTheory.Langlands.ZHat.Pow
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Finite.Extension

/-!
# Galois groups over finite fields

The continuous Frobenius homomorphism from the profinite integers
(`ZHat.frob`) for any algebraic extension of a finite field. In case of
an algebraic closure this is an isomorphism.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Multiplicative IntermediateField Filter Topology

/-- A continuous homomorphism from a compact group to a Galois group
is surjective if the fixed elements are all in the base field. -/
theorem surjective_to_gal_of_fixed {G K L : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (f : G →ₜ* Gal(L/K))
    (h : ∀ x : L, (∀ g, f g x = x) → ∃ a, algebraMap K L a = x) :
    Function.Surjective f := by
  let H : ClosedSubgroup Gal(L/K) :=
    ⟨f.toMonoidHom.range, (isCompact_range f.continuous).isClosed⟩
  have hb : fixedField H.toSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact h x fun g ↦ (mem_fixedField_iff _ x).mp hx (f g) ⟨g, rfl⟩
  have htop : H.toSubgroup = ⊤ := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, hb, fixingSubgroup_bot]
  intro σ
  exact show σ ∈ H.toSubgroup from htop ▸ Subgroup.mem_top σ

theorem eventually_gal_apply_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (σ : Gal(L/K)) (x : L) :
    ∀ᶠ τ in 𝓝 σ, τ x = σ x := by
  have : σ⁻¹ * σ ∈ MulAction.stabilizer Gal(L/K) x := by simp
  filter_upwards [(continuous_const.mul continuous_id).continuousAt
    ((stabilizer_isOpen_of_isIntegral x).mem_nhds this)] with τ hτ
  change σ⁻¹ * τ ∈ MulAction.stabilizer Gal(L/K) x at hτ
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hτ
  exact hτ

variable (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L]

theorem isGalois_of_finite_base : IsGalois K L where
  to_normal := by
    constructor
    intro x
    have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : Finite K⟮x⟯ := Module.finite_of_finite K
    rw [← minpoly_gen K x, IsScalarTower.algebraMap_eq K K⟮x⟯ L, ← Polynomial.map_map]
    exact (Normal.splits (inferInstance : Normal K K⟮x⟯) _).map _

/-- Frobenius automorphism of an algebraic extension of a finite field. -/
def finiteFrob : Gal(L/K) :=
  letI := Fintype.ofFinite K
  FiniteField.frobeniusAlgEquivOfAlgebraic K L

lemma finiteFrob_apply (x : L) : finiteFrob K L x = x ^ Nat.card K := by
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]; rfl

lemma finiteFrob_pow_apply (n : ℕ) (x : L) :
    (finiteFrob K L ^ n) x = x ^ (Nat.card K ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, finiteFrob_apply, pow_succ, pow_mul]

lemma orderOf_finiteFrob [Finite L] :
    orderOf (finiteFrob K L) = Module.finrank K L := by
  let := Fintype.ofFinite K
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L

lemma exists_algebraMap_eq_of_finiteFrob (x : L) (hx : finiteFrob K L x = x) :
    ∃ a, algebraMap K L a = x := by
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite K⟮x⟯ := Module.finite_of_finite K
  let y := AdjoinSimple.gen K x
  have h : finiteFrob K K⟮x⟯ y = y := by
    rw [finiteFrob_apply] at *
    exact Subtype.ext hx
  have hf (σ : Gal(K⟮x⟯/K)) : σ y = y := by
    let := Fintype.ofFinite K
    obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K K⟮x⟯).2 σ
    change (finiteFrob K K⟮x⟯ ^ i.val) y = y
    induction i.val with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_bot_iff_fixed y).mpr hf
  exact ⟨a, congrArg Subtype.val ha⟩

/-- Frobenius homomorphism. -/
def ZHat.frob : Multiplicative ZHat →ₜ* Gal(L/K) :=
  letI := isGalois_of_finite_base K L
  ZHat.pow (finiteFrob K L)

@[simp]
lemma ZHat.frob_one : ZHat.frob K L (ofAdd 1) = finiteFrob K L :=
  letI := isGalois_of_finite_base K L
  ZHat.pow_one _

@[simp]
lemma ZHat.frob_natCast (n : ℕ) : ZHat.frob K L (ofAdd n) = finiteFrob K L ^ n :=
  letI := isGalois_of_finite_base K L
  ZHat.pow_natCast _ _

theorem ZHat.frob_surjective : Function.Surjective (ZHat.frob K L) := by
  let := isGalois_of_finite_base K L
  refine surjective_to_gal_of_fixed _ fun x h ↦ exists_algebraMap_eq_of_finiteFrob K L x ?_
  rw [← ZHat.frob_one, h]

lemma ZHat.frob_apply (z : Multiplicative ZHat) (x : L) {n : ℕ} [NeZero n]
    (h : (finiteFrob K L ^ n) x = x) :
    ZHat.frob K L z x = (finiteFrob K L ^ (ZHat.toZMod n z.toAdd).val) x := by
  let f (z : ZHat) := ZHat.frob K L (ofAdd z)
  let g (z : ZHat) := finiteFrob K L ^ (ZHat.toZMod n z).val
  have hf : Continuous f := (ZHat.frob K L).continuous.comp continuous_id
  have hg : Continuous g :=
    (show Continuous (fun z : ZMod n ↦ finiteFrob K L ^ z.val)
      from continuous_of_discreteTopology).comp (ZHat.continuous_toZMod n)
  apply ZHat.denseRange_natCast.induction_on (p := fun z ↦ f z x = g z x) z.toAdd
  · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z (hz : f z x ≠ g z x) ↦ ?_)
    filter_upwards [hf.continuousAt.eventually (eventually_gal_apply_eq (f z) x),
      hg.continuousAt.eventually (eventually_gal_apply_eq (g z) x)] with w hw hw'
    show f w x ≠ g w x
    rw [hw, hw']; exact hz
  · intro m
    dsimp [f, g]
    rw [ZHat.frob_natCast, map_natCast, ZMod.val_natCast]
    conv_lhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, AlgEquiv.mul_apply]
    suffices ((finiteFrob K L ^ n) ^ (m / n)) x = x by rw [this]
    induction m / n with
    | zero => simp
    | succ r ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

variable [IsAlgClosed L]

theorem ZHat.frob_injective : Function.Injective (ZHat.frob K L) := by
  refine (injective_iff_map_eq_one _).mpr fun z hz ↦ ?_
  apply toAdd.injective
  apply ZHat.ext
  intro n _
  obtain ⟨p, hp, _, hp', _⟩ := letI := Fintype.ofFinite K; FiniteField.card' K
  have : Fact p.Prime := ⟨hp'⟩
  let E := FiniteField.Extension K p n
  let e : E →ₐ[K] L := IsAlgClosed.lift
  have horder : orderOf (finiteFrob K E) = n :=
    (orderOf_finiteFrob K E).trans (FiniteField.finrank_extension K p n)
  have hc (m : ℕ) (x : E) :
      e ((finiteFrob K E ^ m) x) = (finiteFrob K L ^ m) (e x) := by
    rw [finiteFrob_pow_apply, finiteFrob_pow_apply, _root_.map_pow]
  have h : finiteFrob K E ^ (ZHat.toZMod n z.toAdd).val = 1 := by
    ext x
    apply (show Function.Injective e from e.injective)
    rw [hc, ← ZHat.frob_apply, hz, AlgEquiv.one_apply, AlgEquiv.one_apply]
    have ht := pow_orderOf_eq_one (finiteFrob K E)
    rw [horder] at ht
    rw [← hc, ht, AlgEquiv.one_apply]
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [horder, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hd
  rw [hd, toAdd_one, map_zero]

/-- The Frobenius isomorphism. -/
def ZHat.frobEquiv : Multiplicative ZHat ≃ₜ* Gal(L/K) :=
  let e := MulEquiv.ofBijective (ZHat.frob K L)
    ⟨ZHat.frob_injective K L, ZHat.frob_surjective K L⟩
  have hc : Continuous e.toEquiv := (ZHat.frob K L).continuous
  { e with
    continuous_toFun := hc
    continuous_invFun := hc.homeoOfEquivCompactToT2.continuous_invFun }

@[simp]
lemma ZHat.frobEquiv_apply (z : Multiplicative ZHat) :
    ZHat.frobEquiv K L z = ZHat.frob K L z := by
  unfold ZHat.frobEquiv
  rfl

end OAI.NumberTheory.Langlands
