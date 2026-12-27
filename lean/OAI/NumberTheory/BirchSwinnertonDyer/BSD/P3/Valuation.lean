module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Delta

/-!
# Durations for simple scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open MeasureTheory Filter Set P2 SharedCat Common.Hodge
open scoped Cut ENNReal

variable {p : Nat.Primes} {n m : ℕ}


namespace WInt

def teich (p : Nat.Primes) (n : ℕ) : TiltInt p →*₀ WInt p n :=
  (map p n).toMonoidWithZeroHom.comp AInf.teich

@[simp] theorem map_teich (x : TiltInt p) :
    map p n (AInf.teich x) = teich p n x := rfl

@[simp] theorem red_teich [NeZero n] (x : TiltInt p) :
    red p n (teich p n x) = x := by rw [← map_teich, red_map, AInf.red_teich]

@[simp] theorem reduce_teich (h : m ≤ n) (x : TiltInt p) :
    reduce h (teich p n x) = teich p m x := reduce_map h _

end WInt


@[simp] theorem WInt.teich_pFlat (p : Nat.Primes) (n : ℕ) :
    WInt.teich p n (pFlat p) = WInt.z p n := rfl

namespace Duration

/-- Tilt valuation, zero at zero. -/
def exponentOf (x : Tilt p) : ℝ := (Tilt.v x).untopD 0

@[simp] theorem exponentOf_zero : exponentOf (0 : Tilt p) = 0 := by simp [exponentOf]

@[simp] theorem exponentOf_one : exponentOf (1 : Tilt p) = 0 := by simp [exponentOf]

theorem coe_exponentOf {x : Tilt p} (hx : x ≠ 0) :
    (exponentOf x : WithTop ℝ) = Tilt.v x := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp ((valp_lt_top p).mpr hx).ne
  unfold exponentOf
  rw [← hu]
  rfl

theorem exponentOf_nonneg (x : TiltInt p) : 0 ≤ exponentOf x.val := by
  by_cases hx : x.val = 0
  · simp [hx]
  rw [← WithTop.coe_le_coe, coe_exponentOf hx]
  exact (valp_nonneg p).mpr x.2

@[simp] theorem exponentOf_pFlat (p : Nat.Primes) :
    exponentOf (pFlat p).val = 1 := by rw [exponentOf, v_pFlat]; rfl

theorem exponentOf_mul {x y : Tilt p} (hx : x ≠ 0) (hy : y ≠ 0) :
    exponentOf (x*y) = exponentOf x + exponentOf y := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, coe_exponentOf (mul_ne_zero hx hy), coe_exponentOf hx,
    coe_exponentOf hy, AddValuation.map_mul]


private theorem mem_simple (b : SimpleFunc (Phase p) ℝ) : MemLp b ∞ := by
  obtain ⟨M, hM⟩ := (b.finite_range.image (fun x => ‖x‖)).bddAbove
  exact MemLp.of_bound b.measurable.aestronglyMeasurable M (Eventually.of_forall fun q =>
    hM ⟨_, mem_range_self q, rfl⟩)

variable {a b : SimpleFunc (Phase p) (Tilt p)}

private theorem mem_valuation (b : SimpleFunc (Phase p) (Tilt p)) :
    MemLp (fun q => exponentOf (b q) * q.delta) ∞ :=
  (mem_simple (b.map exponentOf)).mul (Phase.mem_delta p)

/-- Duration for a tilt scalar, signed; zero on the zero-set. -/
@[no_expose] def valuation (b : SimpleFunc (Phase p) (Tilt p)) : Duration p :=
  (mem_valuation b).toLp _

theorem valuation_ae (b : SimpleFunc (Phase p) (Tilt p)) :
    valuation b =ᵐ[volume] fun q => exponentOf (b q) * q.delta :=
  (mem_valuation b).coeFn_toLp

@[simp] theorem valuation_const (x : Tilt p) :
    valuation (SimpleFunc.const _ x) = exponent p (exponentOf x) := by
  exact Lp.ext ((valuation_ae _).trans (exponent_ae p (exponentOf x)).symm)

@[simp] theorem valuation_zero : valuation (p := p) 0 = 0 :=
  (valuation_const 0).trans (by simp)

@[simp] theorem valuation_one : valuation (p := p) 1 = 0 :=
  (valuation_const 1).trans (by simp)


theorem valuation_le :
    valuation a ≤ valuation b ↔ ∀ᵐ q, exponentOf (a q) ≤ exponentOf (b q) := by
  rw [le_iff]
  refine eventually_congr ?_
  filter_upwards [valuation_ae a, valuation_ae b] with q ea eb
  rw [ea, eb, mul_le_mul_iff_left₀ q.delta_pos]

theorem valuation_eq_of_ae_eq (h : a =ᵐ[volume] b) : valuation a = valuation b := by
  apply Lp.ext
  filter_upwards [valuation_ae a, valuation_ae b, h] with q ea eb e
  rw [ea, eb, e]

theorem valuation_mul (ha : ∀ᵐ q, a q ≠ 0) (hb : ∀ᵐ q, b q ≠ 0) :
    valuation (a * b) = valuation a + valuation b := by
  apply Lp.ext
  refine (valuation_ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [ha,hb,valuation_ae a,valuation_ae b] with q h1 h2 ea eb
  rw [Pi.add_apply, ea, eb, SimpleFunc.mul_apply, exponentOf_mul h1 h2, add_mul]

/-- Duration cut of an integral tilt scalar. -/
def valuationCut (b : SimpleFunc (Phase p) (TiltInt p)) : Cut (Duration p) :=
  ⟨valuation (b.map Subtype.val), by
    rw [← valuation_zero, valuation_le]
    exact Eventually.of_forall fun q => by simpa using exponentOf_nonneg (b q)⟩

variable (b : SimpleFunc (Phase p) (TiltInt p))

theorem valuationCut_val :
    (valuationCut b).val = valuation (b.map Subtype.val) := rfl

theorem valuationCut_ae :
    (valuationCut b).val =ᵐ[volume] fun q => exponentOf (b q).val * q.delta :=
  valuation_ae _


@[simp] theorem valuationCut_const (x : TiltInt p) :
    (valuationCut (SimpleFunc.const _ x)).val = exponent p (exponentOf x.val) :=
  valuation_const x.val

end Duration

variable {I S : Type*}
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]

@[simp] theorem durationPin_valuationCut_const (x : TiltInt p) (i : I) :
    durationPin (S := S) i (Duration.valuationCut (SimpleFunc.const _ x)) =
      expPin p i ⟨Duration.exponentOf x.val, Duration.exponentOf_nonneg x⟩ :=
  congrArg (durationPin i) (Subtype.ext (Duration.valuationCut_const x))

theorem durationPin_valuationCut_pFlat (p : Nat.Primes) (i : I) :
    durationPin (S := S) i (Duration.valuationCut (SimpleFunc.const _ (pFlat p))) =
      expPin p i 1 := by
  rw [durationPin_valuationCut_const]
  exact congrArg _ (Subtype.ext (Duration.exponentOf_pFlat p))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
