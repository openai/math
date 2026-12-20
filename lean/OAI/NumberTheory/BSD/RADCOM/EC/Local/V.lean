module
public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation ring of a finite-place absolute value
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AV

variable {K L : Type*} [Field K] [Field L] {p : Nat.Primes}

section
variable (v : AV K (some p))

def V : ValuationSubring K where
  carrier := {x | v.abs x ≤ 1}
  zero_mem' := show v.abs 0 ≤ 1 by simp
  one_mem' := show v.abs 1 ≤ 1 by simp
  add_mem' hx hy := (v.nonarch _ _).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change v.abs _ ≤ _
    rw [map_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (v.abs.nonneg _) hy
  neg_mem' := by
    intro x hx
    change v.abs (-x) ≤ _
    rwa [AbsoluteValue.map_neg]
  mem_or_inv_mem' := by
    intro x
    rcases le_total (v.abs x) 1 with hx|hx
    · exact .inl hx
    · right; change v.abs _ ≤ _
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx

theorem mem_V {x} : x ∈ v.V ↔ v.abs x ≤ 1 := .rfl

theorem V_le (x : v.V) : v.abs x ≤ 1 := x.property

theorem V_mul_exists (x y : K) :
    (∃ z : v.V, x = y * z) ↔ v.abs x ≤ v.abs y := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [map_mul]
    exact mul_le_of_le_one_right (v.abs.nonneg _) (v.V_le _)
  intro h
  rcases eq_or_ne y 0 with rfl|hy
  · rw [map_zero] at h
    have : v.abs x = 0 := h.antisymm (v.abs.nonneg _)
    refine ⟨0, ?_⟩
    simpa using this
  refine ⟨⟨x/y, v.mem_V.mpr ?_⟩, (mul_div_cancel₀ _ hy).symm⟩
  rwa [map_div₀, div_le_one (v.abs.pos hy)]

theorem V_dvd (x y : v.V) : x ∣ y ↔ v.abs y ≤ v.abs x := by
  rw [← v.V_mul_exists]
  exact exists_congr fun z => Subtype.ext_iff

theorem V_unit (x : v.V) : IsUnit x ↔ v.abs x = 1 := by
  rw [isUnit_iff_dvd_one, v.V_dvd]
  change v.abs 1 ≤ _ ↔ _
  rw [map_one]
  exact (v.V_le x).ge_iff_eq

theorem V_unit_abs (x : (v.V)ˣ) : v.abs (x : v.V) = 1 := (v.V_unit _).mp x.isUnit

open IsLocalRing

theorem V_nonunit (x : v.V) : ¬IsUnit x ↔ v.abs x < 1 := by
  rw [v.V_unit]
  exact ((v.V_le x).lt_iff_ne).symm

theorem V_residue_zero (x : v.V) :
    residue v.V x = 0 ↔ v.abs x < 1 := by
  rw [← not_ne_iff, residue_ne_zero_iff_isUnit, V_nonunit]

theorem V_residue_eq (x y : v.V) :
    residue v.V x = residue v.V y ↔ v.abs ((x:K) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub]
  exact v.V_residue_zero _

theorem V_nat_unit (n : ℕ) : IsUnit (n : v.V) ↔ ¬p.val ∣ n := by
  rw [V_unit, ← v.nat_unit, ← map_natCast v.V.subtype]
  rfl

theorem V_int_unit (n : ℤ) : IsUnit (n : v.V) ↔ ¬(p.val : ℤ) ∣ n := by
  rw [V_unit, ← v.int_unit, ← map_intCast v.V.subtype]
  rfl

instance : CharP (ResidueField v.V) p.val where
  cast_eq_zero_iff n := by
    rw [← map_natCast (residue v.V), ← not_ne_iff,
      residue_ne_zero_iff_isUnit, V_nat_unit, not_not]

end

variable (v : AV L (some p)) (f : K →+* L)

/-- Functoriality. -/
@[expose] def Vmap : (v.comp f).V →+* v.V :=
  (f.comp ((v.comp f).V.subtype)).codRestrict v.V fun x =>
    v.mem_V.mpr ((v.comp f).V_le x)

theorem coe_Vmap (x) : (v.Vmap f x : L) = f x := rfl

theorem Vmap_injective : Function.Injective (v.Vmap f) :=
  fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))

instance : IsLocalHom (v.Vmap f) where
  map_nonunit x h :=
    ((v.comp f).V_unit x).mpr ((v.V_unit _).mp h)

end OAI.NumberTheory.BSD.RADCOM.AV
