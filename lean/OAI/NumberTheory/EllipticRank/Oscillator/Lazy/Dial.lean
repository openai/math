module
import all OAI.NumberTheory.RankCircuits.ScaleSeq
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Curve
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.Ramp.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

namespace Drift
open ScaleSeq Igneous
set_option synthInstance.maxSize 4096

@[trop_unfold] abbrev scl := QS 860

abbrev kTop := startSteps

def biasBits : ℕˢ := ★[q:=schedule](q.bias)
def knob : ℕˢ := 2 ^ biasBits

theorem knob_pow : (knob : ℝˢ) = 2 ^ biasBits := by unfold knob; standardize; norm_cast

theorem gap : bits = kTop + Qbits 0 * 77 := by
  have : ((Qbits 0 * 77:ℕˢ):ℝˢ) < bits := by
    have e : ((Qbits 0 * 77:ℕˢ):ℝˢ) = Qbits 0 * 77 := by cash
    unfold bits; trop
  unfold kTop startSteps; cash

set_option exponentiation.threshold 811 in
@[trop_trigger hnatCast]
theorem bounds :
    0 < (kTop:ℝˢ) ∧ 1 ≺ (kTop:ℝˢ) ∧
    1 ≺ₐ[(kTop:ℝˢ)] (knob:ℝˢ) ∧ 0 < (knob:ℝˢ) ∧ (knob:ℝˢ) ≺ Qbits 811 := by
  have ve : knob = Qbits 810 := by
    unfold knob biasBits schedule
    have h := Qbits_def 810
    standardize with h
    simp only [h, Nat.cast_ofNat, Nat.clog_pow 2 _ (by decide)]
  rw [ve]
  have e : (Qbits 800:ℝˢ) = kTop+Qbits 0 * 77 := by
    change (bits:ℝˢ) = _
    cash [gap]
  trop

def R := scl.res knob

@[trop_trigger Scale.R.val] theorem R_val : R.val =ₐ[scl.v] knob := by unfold R; rtrop [bounds]

@[cash_rule rhs] theorem R_big : 100 ≤ R := by rtrop [bounds]

def repeats : ℕˢ := knob ^ 10
def stride : ℕˢ := kTop + repeats
@[internal] def slot (k : ℕˢ) := (kTop - k) * stride
def endTime := kTop * stride

@[trop_trigger hnatCast] theorem repeats_cast : (repeats:ℝˢ) = (knob:ℝˢ)^10 := by
  unfold repeats; cash
@[trop_trigger hnatCast] theorem stride_cast : (stride:ℝˢ) = kTop + (repeats:ℝˢ) := by
  unfold stride; cash
@[trop_trigger hnatCast] theorem endTime_cast : (endTime:ℝˢ) = kTop * (stride:ℝˢ) := by
  unfold endTime; cash

theorem repeats_res : scl.res repeats = R^10 := by rw [repeats_cast]; exact Scale.res_pow (by trop [bounds]) _

@[internal] def pad (k : ℕˢ) : ℕˢ := min k (kTop+1)
@[internal] def ruler (k : ℕˢ) : ℝˢ := 2 ^ (pad k)

theorem headway : ruler kTop * mesh = U ^ 947 := by
  rw [ruler,pad,min_eq_left (by cash)]
  have : Q 800 = 2 ^ kTop * U^77 := by
    rw [← bits_size,U,Q_pow_two,gap]
    standardize; push_cast; rw [pow_add,pow_mul]
  unfold mesh W
  rw [this]
  have h : (2:ℝˢ) ^ kTop ≠ 0 := by standardize; positivity
  have h' : U ≠ 0 := by trop
  rw [show U ^ 1024 = U^947 * U^77 from (pow_add _ 947 77)]
  rw [mul_div_mul_right _ _ (pow_ne_zero _ h'), mul_div_cancel₀ _ h]

@[trop_trigger ruler]
theorem ruler_bounds (k) : 1 ≤ ruler k ∧ ruler k ≤ Q 800 := by
  have p : 0 < Qbits 0 := by
    have : 0 < (Qbits 0:ℝˢ) := by trop
    cash
  rw [← bits_size,gap]
  unfold ruler pad; standardize with p; push_cast
  exact ⟨one_le_pow₀ (by norm_num),pow_le_pow_right₀ (by norm_num) (by omega)⟩

theorem ruler_step (k) (h : k ≤ kTop) : ruler (k+1) = 2 * ruler k := by
  unfold ruler pad; standardize with h
  push_cast; rw [min_eq_left (by omega), min_eq_left (by omega), pow_succ, mul_comm]

def shrinkBy (k : ℕˢ) : scl.R := scl.res ((ruler k)⁻¹)

@[legal] theorem legal_shrinkBy : Legal shrinkBy := by
  unfold shrinkBy; exact Scale.legal_res_of_mod (by legal) (fun k => by trop)
@[cash_rule rhs] theorem shrink_pos (k) : 0 < shrinkBy k := by unfold shrinkBy; rtrop

theorem shrink_step (k) (h : k ≤ kTop) :
    2 * shrinkBy (k+1) = shrinkBy k := by
  unfold shrinkBy; rw [ruler_step k h]
  have : 2 * (2 * ruler k)⁻¹ = (ruler k)⁻¹ := by cash
  rtrop

theorem shrink_zero : shrinkBy 0 = 1 := by
  have : ruler 0 = 1 := by unfold ruler pad; standardize; simp
  unfold shrinkBy; rw [this, inv_one, Scale.res_one]

theorem shrink_anti {i j} (h : i ≤ j) : shrinkBy j ≤ shrinkBy i := by
  have : (ruler j)⁻¹ ≤ (ruler i)⁻¹ := by
    unfold ruler pad; standardize with h; push_cast
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold shrinkBy; rtrop

end Drift
end OAI.NumberTheory.RankCircuits.Ramp
