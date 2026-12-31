module

public import OAI.AlgebraicGeometry.Langlands.CFF.Noether
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Discrete valuation and residue at places -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

variable (w : Place k F)

omit [Curve k F] [IsAlgClosed k] in
theorem inv_mem_unit {x : w.ring} (h : IsUnit x) : (x : F)⁻¹ ∈ w.ring := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have : (x : F)⁻¹ = (y : F) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)
  rw [this]
  exact y.2

omit [Curve k F] [IsAlgClosed k] in
theorem not_isField : ¬IsField w.ring := by
  intro h
  apply w.proper
  apply top_unique
  intro x _
  obtain rfl | hx := eq_or_ne x 0
  · exact zero_mem _
  obtain hm | hm := w.valuation x
  · exact hm
  let y : w.ring := ⟨_, hm⟩
  have : IsUnit y := isUnit_iff_exists_inv.mpr
    (h.mul_inv_cancel (fun he ↦ inv_ne_zero hx (congrArg Subtype.val he)))
  simpa [y] using w.inv_mem_unit this

instance : IsDiscreteValuationRing w.ring :=
  have := noetherian w.ring
  ((IsDiscreteValuationRing.TFAE _ w.not_isField).out 1 2).mpr (inferInstance : ValuationRing w.ring)

/-- Order of vanishing (order of 0 taken to be 0). -/
def ord (x : F) : ℤ := WithZero.log (Ring.ordFrac w.ring x)

/-- Chosen local parameter. -/
def param : w.ring := (IsDiscreteValuationRing.exists_irreducible _).choose

theorem irreducible_param : Irreducible w.param :=
  (IsDiscreteValuationRing.exists_irreducible _).choose_spec

@[simp] theorem coe_param_ne_zero : (w.param : F) ≠ 0 :=
  fun he ↦ w.irreducible_param.ne_zero (Subtype.ext he)

variable {x y : F}

@[simp] theorem ord_zero : w.ord 0 = 0 := by simp [ord]

@[simp] theorem ord_one : w.ord 1 = 0 := by simp [ord]

@[simp] theorem ord_param : w.ord w.param = 1 := by
  change WithZero.log (Ring.ordFrac w.ring (algebraMap w.ring F w.param)) = _
  rw [Ring.ordFrac_irreducible w.irreducible_param, WithZero.log_exp]

private theorem nz (hx : x ≠ 0) : Ring.ordFrac w.ring x ≠ 0 := by simp [hx]

theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    w.ord (x * y) = w.ord x + w.ord y := by
  rw [ord, map_mul, WithZero.log_mul (w.nz hx) (w.nz hy)]
  rfl

@[simp] theorem ord_inv (x) : w.ord x⁻¹ = -w.ord x := by simp [ord]

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) :
    w.ord (x / y) = w.ord x - w.ord y := by
  rw [div_eq_mul_inv, w.ord_mul hx (inv_ne_zero hy), w.ord_inv, sub_eq_add_neg]

@[simp] theorem ord_zpow (x) (n : ℤ) : w.ord (x ^ n) = n * w.ord x := by
  simp [ord, WithZero.log_zpow]

@[simp] theorem ord_pow (x) (n : ℕ) : w.ord (x ^ n) = n * w.ord x := by
  simpa using w.ord_zpow x n

theorem ord_nonneg (hx : x ∈ w.ring) : 0 ≤ w.ord x := by
  obtain rfl | hx' := eq_or_ne x 0
  · simp
  rw [ord, ← WithZero.log_one, WithZero.log_le_log one_ne_zero (w.nz hx')]
  exact Ring.ordFrac_ge_one_of_ne_zero (R := w.ring) (x := ⟨x, hx⟩)
    (fun he ↦ hx' (congrArg Subtype.val he))

theorem isUnit_of_ord {x : w.ring} (hx : (x : F) ≠ 0) (h : w.ord x = 0) : IsUnit x :=
  (Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing (K := F)).mpr (by
    have := congrArg WithZero.exp h
    rw [ord, WithZero.exp_log (w.nz hx), WithZero.exp_zero] at this
    exact this)

theorem mem : x ∈ w.ring ↔ 0 ≤ w.ord x := by
  refine ⟨w.ord_nonneg, fun h ↦ ?_⟩
  obtain rfl | hx := eq_or_ne x 0
  · exact zero_mem _
  obtain h' | h' := w.valuation x
  · exact h'
  have hn : w.ord x⁻¹ = 0 := le_antisymm (by simpa) (w.ord_nonneg h')
  simpa using w.inv_mem_unit (x := ⟨x⁻¹, h'⟩) (w.isUnit_of_ord (inv_ne_zero hx) hn)

@[simp] theorem ord_algebraMap (a : k) : w.ord (algebraMap k F a) = 0 :=
  le_antisymm
    (by simpa using w.ord_nonneg (w.ring.algebraMap_mem a⁻¹))
    (w.ord_nonneg (w.ring.algebraMap_mem a))

@[simp] theorem ord_neg (x) : w.ord (-x) = w.ord x := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← neg_one_mul, w.ord_mul (neg_ne_zero.mpr one_ne_zero) hx]
  simp only [show w.ord (-1) = 0 by simpa using w.ord_algebraMap (-1), zero_add]

/-- Order at least `n` (always true on zero). -/
def Has (x : F) (n : ℤ) := x = 0 ∨ n ≤ w.ord x

variable {m n : ℤ}

theorem has_iff : w.Has x n ↔ x / (w.param : F) ^ n ∈ w.ring := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [Has]
  simp [Has, hx, w.mem, w.ord_div hx (zpow_ne_zero n w.coe_param_ne_zero)]

theorem has_zero : w.Has x 0 ↔ x ∈ w.ring := by simp [w.has_iff]

theorem has_ord (x) : w.Has x (w.ord x) := .inr le_rfl

section
variable {w}

theorem Has.mono (h : w.Has x n) (hle : m ≤ n) : w.Has x m :=
  h.imp_right (hle.trans ·)

theorem Has.le (h : w.Has x n) (hx : x ≠ 0) : n ≤ w.ord x := h.resolve_left hx

theorem Has.add (h : w.Has x n) (h' : w.Has y n) : w.Has (x+y) n := by
  rw [w.has_iff, add_div]
  exact add_mem (w.has_iff.mp h) (w.has_iff.mp h')

theorem Has.neg (h : w.Has x n) : w.Has (-x) n := by simpa [Has] using h

theorem Has.sub (h : w.Has x n) (h' : w.Has y n) : w.Has (x-y) n := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem Has.mul (h : w.Has x m) (h' : w.Has y n) : w.Has (x*y) (m+n) := by
  rw [w.has_iff, zpow_add₀ w.coe_param_ne_zero, ← div_mul_div_comm]
  exact mul_mem (w.has_iff.mp h) (w.has_iff.mp h')

end

open IsLocalRing

def scalarEquiv : k ≃ₐ[k] ResidueField w.ring :=
  have : Module.Finite k (ResidueField w.ring) :=
    finite_quotient _ (Ring.ne_bot_of_isMaximal_of_not_isField
      (maximalIdeal.isMaximal _) w.not_isField)
  AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Reduction to the constant field. -/
def residue : w.ring →ₐ[k] k :=
  w.scalarEquiv.symm.toAlgHom.comp (Ideal.Quotient.mkₐ _ _)

theorem residue_zero (x : w.ring) : w.residue x = 0 ↔ w.Has (x : F) 1 := by
  have e : w.residue x = 0 ↔ ¬ IsUnit x :=
    (map_eq_zero w.scalarEquiv.symm).trans Ideal.Quotient.eq_zero_iff_mem
  rw [e]
  constructor
  · intro h
    obtain hx | hx := eq_or_ne (x : F) 0
    · exact .inl hx
    have : w.ord x ≠ 0 := fun he ↦ h (w.isUnit_of_ord hx he)
    have := w.ord_nonneg x.property
    exact .inr (by omega)
  · intro h h'
    have := h.le (fun he ↦ h'.ne_zero (Subtype.ext he))
    have := w.ord_nonneg (w.inv_mem_unit h')
    rw [w.ord_inv] at this
    omega

theorem residue_eq (x : w.ring) (a : k) :
    w.residue x = a ↔ w.Has ((x : F) - algebraMap k F a) 1 := by
  have he := w.residue_zero (x - algebraMap k w.ring a)
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at he
  exact he

theorem exists_factor (hx : x ≠ 0) :
    ∃ u : w.ring, IsUnit u ∧ x = (u : F) * (w.param : F) ^ w.ord x := by
  have h := w.has_iff.mp (w.has_ord x)
  have hn := zpow_ne_zero (w.ord x) w.coe_param_ne_zero
  exact ⟨⟨_, h⟩, w.isUnit_of_ord (div_ne_zero hx hn) (by
    change w.ord (x / _) = _
    simp [w.ord_div hx hn]), (div_mul_cancel₀ _ hn).symm⟩

end OAI.AlgebraicGeometry.Langlands.CFF.Place
