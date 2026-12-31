module
public import OAI.NumberTheory.Langlands.Length.ProfileDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import Mathlib.Analysis.Calculus.Deriv.Mul

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.Length.Integral

/-! ## SlopeKit by truncation -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace SlopeWork

open Filter Set MeasureTheory
open scoped Topology Ac

noncomputable section

attribute [local instance] TraceKit.proved

variable {R : Arith} {v : Place R} (e : v.Eval)
variable {s t u : ℝ}

def trn (a b) (X : v.Tors) : Mor (v.shiftT a X) (v.shiftT b X) := v.trans a b (v.forget X)

def unit (X : v.Tors) : IsoA (v.shiftT 0 X) X :=
  v.torsSub.liftIso (v.shiftUnit _)

theorem trn_rk {a b} (h : a ≤ b) (X : v.Tors) :
    e.length.rk (trn a b X) + e.trace (v.forget X) (b-a) = e.length X := by
  let A := v.lineBundle b
  let Y := v.forget X
  have k := v.forget_local X
  have sh : e.length (v.shiftT b X) = e.length X := by
    let Z : v.Tors := ⟨A.obj ⊗ₒ Y, k.tensor_left _⟩
    let i : IsoA (v.shiftT b X) Z := v.torsSub.liftIso (tBraid ..)
    rw [e.length.iso i]
    have : A.rank = 1 := A.rank_eq_rk.trans (v.rk_line b)
    exact (e.len_tensor A k).trans (by rw [this, one_mul]; rfl)
  let D : v.Tors := ⟨v.reduce a b Y, v.isLocal_reduce ..⟩
  let g : Mor (v.shiftT b X) D := v.proj a b Y
  have c : ExactA (trn a b X) g := v.proj_exact h Y
  have p : g.Epic := v.proj_epic a b Y
  have q : e.length D = e.trace (v.forget X) (b-a) := TraceKit.len_reduce e a b Y
  rw [← q, ← e.length.rk_epic p, e.length.rk_add c, sh]

public theorem compat (X : v.Tors) : e.length.h X = e.trace (v.forget X) := by
  funext t
  rcases le_total t 0 with h|h
  · rw [Length.h_nonpos _ h, TraceKit.trace_of_nonpos _ _ h]
  apply add_left_cancel ((e.length.sb_D_add_h X t).trans ?_)
  rw [v.D_eq_range h]
  change _ = e.length.rk (trn (-t) 0 X ≫ₐ (unit X).hom) + _
  rw [Length.rk_seq_monic _ _ (unit X).hom_monic]
  simpa only [zero_sub, neg_neg] using (trn_rk e (neg_nonpos.mpr h) X).symm

public theorem bound : e.length.DepthBounded where
  sb_K X t := by
    rw [← Length.h_clamp _ X t, compat]
    change e.length.sb (v.raiseT (max t 0) X).ker = _
    apply add_right_cancel ((e.length.ker_add_rk _).trans ?_)
    change _ = _ + e.length.rk ((unit X).inv ≫ₐ trn 0 (max t 0) X)
    rw [Length.rk_epic_seq _ (unit X).inv_epic, add_comm]
    simpa only [sub_zero] using (trn_rk e (le_max_right t 0) X).symm
  bound X := by
    obtain ⟨A,f,d,p⟩ := R.cover' (v.forget X)
    let B : R.Bundle := ⟨A, _, IsoA.refl _, ⟨d⟩⟩
    refine ⟨B.rank, fun t => ?_⟩
    rw [compat, mul_comm, ← e.trace_bundle]
    exact e.trace_le_of_epic p t

attribute [local instance] bound

/-- Truncate a coherent object to a local torsion object. -/
def part (v : Place R) (X : R.C) (u : ℝ) : v.Tors :=
  ⟨v.reduce (-u) 0 X, v.isLocal_reduce ..⟩

theorem tr (X) (h : t < u) : e.trace X t = e.length.h (part v X u) t := by
  rw [compat]
  change _ = e.trace (v.reduce (-u) 0 X) t
  rw [e.trace_reduce, zero_sub, neg_neg, min_eq_left h.le]

theorem deriv (X) (ht : 0 ≤ t) (h : t < u) :
    HasDerivWithinAt (e.trace X) (e.length.profile (part v X u) t) (Ioi t) t :=
  ((e.length.hasDerivWithinAt_h _ ht).mono Ioi_subset_Ici_self).congr_of_eventuallyEq
    ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds |>.mono fun _ => tr e X) (tr e X h)
theorem slope (X) (h : max t 0 < u) : e.slope X t = e.length.profile (part v X u) t := by
  rw [Place.Eval.slope, (deriv e X (le_max_right t 0) h).derivWithin (uniqueDiffWithinAt_Ioi _),
    Length.profile_clamp]

theorem derivative (X) (ht : 0 ≤ t) :
    HasDerivWithinAt (e.trace X) (e.slope X t) (Ioi t) t := by
  obtain ⟨u,h⟩ := exists_gt (max t 0)
  rw [slope e X h]
  exact deriv e X ht (max_lt_iff.mp h).1

theorem nonneg (X t) : 0 ≤ e.slope X t := by
  obtain ⟨_,h⟩ := exists_gt (max t 0)
  rw [slope e X h]; exact Length.profile_nonneg ..

theorem anti (X) : Antitone (e.slope X) := by
  intro s t h
  obtain ⟨_,hu⟩ := exists_gt (max t 0)
  rw [slope e X hu, slope e X ((max_le_max h le_rfl).trans_lt hu)]
  exact e.length.profile_anti _ h

theorem continuous (X) : Continuous (e.trace X) := continuous_iff_continuousAt.mpr fun t => by
  obtain ⟨u,h⟩ := exists_gt t
  exact (e.length.continuous_h (part v X u)).continuousAt.congr
    ((eventually_lt_nhds h).mono fun _ k => (tr e X k).symm)
theorem right (X t) : ContinuousWithinAt (e.slope X) (Ioi t) t := by
  obtain ⟨u,h⟩ := exists_gt (max t 0)
  refine ((e.length.continuousWithinAt_profile (part v X u) t).mono
    Ioi_subset_Ici_self).congr_of_eventuallyEq ?_ (slope e X h)
  exact ((eventually_lt_nhds (max_lt_iff.mp h).1).filter_mono nhdsWithin_le_nhds).mono
    fun _ k => slope e X (max_lt k (max_lt_iff.mp h).2)

theorem integral (X t) : ∫ s in Ioc 0 t, e.slope X s = e.trace X t := by
  rcases le_total t 0 with ht|ht
  · rw [Ioc_eq_empty_of_le ht, setIntegral_empty, e.trace_of_nonpos X ht]
  obtain ⟨u,h⟩ := exists_gt t
  rw [tr e X h, ← Length.integral_profile_zero _ _ ht, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
    slope e X (max_lt (hs.2.trans_lt h) (ht.trans_lt h))

theorem epic {X Y} {f : Mor X Y} (hf : f.Epic) (t) : e.slope Y t ≤ e.slope X t := by
  obtain ⟨u,h⟩ := exists_gt (max t 0)
  let g : Mor (part v X u) (part v Y u) := (v.reduce (-u) 0).map f
  rw [slope e X h, slope e Y h]
  have : g.Epic := (v.reduce_rightExact (-u) 0).map_epic hf
  exact e.length.profile_epic this _

theorem limit (X) :
    Tendsto (fun t => e.trace X t / t) (𝓝[>] 0) (𝓝 (e.slope X 0)) := by
  refine ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (derivative e X le_rfl)).congr
    fun t => ?_
  rw [slope_def_field, e.trace_of_nonpos X le_rfl, sub_zero, sub_zero]

theorem lsc (v : Place R) (X t) : LowerSemicontinuous (fun e : v.Eval => e.slope X t) := by
  obtain ⟨u,h⟩ := exists_gt (max t 0)
  let A := part v X u
  have eq (e : v.Eval) : e.slope X t = e.length.profile A (max t 0) := by
    rw [slope e X h, Length.profile_clamp]
  simp only [eq]
  intro e b hb
  obtain ⟨s,k,p⟩ := e.length.exists_sec_gt (le_max_right t 0) hb
  have c : Continuous (fun e : v.Eval => e.length.sec A (max t 0) s) := by
    simp only [Length.sec, compat]
    exact ((Place.Eval.continuous_trace ..).sub (Place.Eval.continuous_trace ..)).div_const _
  exact ((c.continuousAt (x := e)).eventually (eventually_gt_nhds p)).mono fun f z =>
    lt_of_lt_of_le z (f.length.sec_le_profile A (le_max_right ..) k)

theorem bundle (A : R.Bundle) (t) : e.slope A.obj t = A.rank := by
  have eq (s : ℝ) (hs : 0 ≤ s) : e.trace A.obj s = A.rank * s := by
    rw [e.trace_bundle, max_eq_left hs]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Ioi (max t 0))
  have := (hasDerivAt_id' (max t 0)).const_mul A.rank
  rw [mul_one] at this
  exact this.hasDerivWithinAt.congr (fun s hs => eq s ((le_max_right ..).trans (le_of_lt hs)))
    (eq _ (le_max_right ..))
theorem done (X t) : e.Done X t ↔ e.slope X t = 0 := by
  constructor
  · intro d
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Ioi (max t 0))
    have k (s) (hs : t ≤ s) : e.trace X s = e.trace X t :=
      le_antisymm ((ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg ..)).mp
        ((e.trace_le_loss ..).trans d)) (e.trace_mono X hs)
    exact (hasDerivAt_const _ (e.trace X t)).hasDerivWithinAt.congr
      (fun s hs => k s ((le_max_left ..).trans (le_of_lt hs))) (k _ (le_max_left ..))
  · intro z
    refine iSup_le fun s => ENNReal.ofReal_le_ofReal ?_
    rcases le_total s t with h|h
    · exact e.trace_mono X h
    obtain ⟨u,d⟩ := exists_gt (max s 0)
    have k := e.length.diff_le_profile_mul (part v X u) h
    have dt : max t 0 < u := (max_le_max h le_rfl).trans_lt d
    rw [← tr e X (max_lt_iff.mp d).1, ← tr e X (max_lt_iff.mp dt).1,
      ← slope e X dt, z, zero_mul] at k
    exact sub_nonpos.mp k

public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeKit.proved (R : Arith) : SlopeKit R where
  toTraceKit := TraceKit.proved R
  hasDeriv_trace := fun {_} e X {_} => derivative e X
  tendsto_trace_div := limit
  continuous_trace_time := continuous
  slope_nonneg := nonneg
  slope_anti := anti
  slope_right := right
  integral_slope := integral
  lowerSemicontinuous_slope := lsc
  slope_bundle := bundle
  slope_le_of_epic := epic
  done_iff := done
end
end SlopeWork
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace TensorWork

open Set Filter MeasureTheory
open scoped Ac Topology

attribute [local instance] SlopeKit.proved

variable {R : Arith} {v : Place R} (e : v.Eval)

theorem narrow (X) {t u} (h : max t 0 < u) :
    e.slope (v.reduce (-u) 0 X) t = e.slope X t := by
  have eq (s) (hs : s < u) : e.trace (v.reduce (-u) 0 X) s = e.trace X s := by
    rw [e.trace_reduce, zero_sub, neg_neg, min_eq_left hs.le]
  unfold Place.Eval.slope
  exact Filter.EventuallyEq.derivWithin_eq
    (((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono eq) (eq _ h)

theorem iso {X Y} (i : IsoA X Y) (t) : e.slope X t = e.slope Y t :=
  (e.slope_le_of_epic i.inv_epic t).antisymm (e.slope_le_of_epic i.hom_epic t)

variable (p : ∀ X Y t, v.IsLocal X → v.IsLocal Y →
  e.slope (X ⊗ₒ Y) t = e.slope X t * e.slope Y t)

include p in
theorem tensor (X Y t) : e.slope (X ⊗ₒ Y) t = e.slope X t * e.slope Y t := by
  obtain ⟨u,h⟩ := exists_gt (max t 0)
  have right (U V) : e.slope (U ⊗ₒ v.reduce (-u) 0 V) t = e.slope (U ⊗ₒ V) t :=
    (iso e (tAssoc ..).symm t).trans (narrow e _ h)
  rw [← narrow e X h, ← narrow e Y h, ← p _ _ _ (v.isLocal_reduce ..) (v.isLocal_reduce ..),
    right, iso e (tBraid X Y),
    iso e (tBraid _ Y), right]

theorem integrable (X t) : IntegrableOn (e.slope X) (Ioc 0 t) :=
  ((e.slope_anti X).intervalIntegrable).1

include p

theorem lower (X Y t) : e.slope X t * e.trace Y t ≤ e.trace (X ⊗ₒ Y) t := by
  rw [← e.integral_slope, ← e.integral_slope, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable ..).const_mul _) (integrable ..) measurableSet_Ioc
    fun s hs => ?_
  rw [tensor e p]
  exact mul_le_mul_of_nonneg_right (e.slope_anti X hs.2) (e.slope_nonneg ..)

theorem upper (X Y t) : e.trace (X ⊗ₒ Y) t ≤ e.slope X 0 * e.trace Y t := by
  rw [← e.integral_slope, ← e.integral_slope, ← integral_const_mul]
  refine setIntegral_mono_on (integrable ..) ((integrable ..).const_mul _) measurableSet_Ioc
    fun s hs => ?_
  rw [tensor e p]
  exact mul_le_mul_of_nonneg_right (e.slope_anti X hs.1.le) (e.slope_nonneg ..)

theorem len (X) {Y} (hy : v.IsLocal Y) : e.len (X ⊗ₒ Y) ≤ e.slope X 0 * e.len Y := by
  obtain ⟨t,h⟩ := hy
  rw [← e.trace_eq_len (h.tensor_left X), ← e.trace_eq_len h]
  exact upper e p X Y t

theorem loss (X Y) : e.loss (X ⊗ₒ Y) ≤ ENNReal.ofReal (e.slope X 0) * e.loss Y := by
  refine iSup_le fun t => (ENNReal.ofReal_le_ofReal (upper e p X Y t)).trans ?_
  rw [ENNReal.ofReal_mul (e.slope_nonneg ..)]
  exact mul_le_mul_right (e.trace_le_loss ..) _
end TensorWork

open scoped Ac

public theorem SlopeTensor.of_local (R : Arith)
    (p : ∀ {v : Place R} (e : v.Eval) (X Y t), v.IsLocal X → v.IsLocal Y →
      e.slope (X ⊗ₒ Y) t = e.slope X t * e.slope Y t) : SlopeTensor R where
  toSlopeKit := SlopeKit.proved R
  slope_tensor e := TensorWork.tensor e (p e)
  slope_mul_trace_le e := TensorWork.lower e (p e)
  trace_le_slope_mul e := TensorWork.upper e (p e)
  len_le_slope_mul e := TensorWork.len e (p e)
  loss_le_slope_mul e := TensorWork.loss e (p e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
