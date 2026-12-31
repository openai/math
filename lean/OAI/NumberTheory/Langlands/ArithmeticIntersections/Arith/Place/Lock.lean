module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealRay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! The ideals on a place ray; unnormalized law. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory Filter
open scoped Ac ENNReal Topology

variable {R : Arith}

variable (v : R.Place) {s t : ℝ}

def lock (t : ℝ) : R.Ideal :=
  ⟨v.path (-max t 0), (v.path_mono (neg_nonpos.mpr (le_max_right t 0))).trans_eq v.path_zero⟩

lemma form_lock (hs : 0 ≤ s) : (v.lock s).form = v.path (-s) :=
  congrArg (fun u => v.path (-u)) (max_eq_left hs)

lemma lock_zero : v.lock 0 = 1 :=
  Ideal.form_injective (by rw [form_lock v le_rfl, neg_zero, path_zero]; rfl)

lemma lock_add (hs : 0 ≤ s) (ht : 0 ≤ t) : v.lock (s+t) = v.lock s * v.lock t := by
  apply Ideal.form_injective
  rw [form_lock v (add_nonneg hs ht), neg_add, path_add, ← v.form_lock hs, ← v.form_lock ht]
  rfl

lemma mass_lock (hs : 0 ≤ s) : (v.lock s).mass = s * v.weight := by
  rw [Ideal.mass_eq, form_lock v hs, path_deg]
  ring

lemma loss_lock [TraceKit R] (e : v.Eval) (hs : 0 ≤ s) :
    e.loss (v.lock s).quot = ENNReal.ofReal s :=
  e.loss_of_path _ hs (v.form_lock hs).symm

def rawLaw := ENNReal.ofReal v.weight • v.law

lemma rawLaw_univ : v.rawLaw Set.univ = ENNReal.ofReal v.weight := by simp [rawLaw]

lemma real_rawLaw : v.rawLaw.real Set.univ = v.weight := by
  rw [Measure.real, rawLaw_univ, ENNReal.toReal_ofReal v.weight_pos.le]

instance : IsFiniteMeasure v.rawLaw := ⟨by rw [rawLaw_univ]; exact ENNReal.ofReal_lt_top⟩

instance : v.rawLaw.Regular := by
  unfold rawLaw
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

instance : v.rawLaw.IsOpenPosMeasure := by
  constructor
  intro s o ne
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr v.weight_pos).ne' (o.measure_pos v.law ne).ne'

lemma ae_rawLaw : ae v.rawLaw = ae v.law := by
  ext s
  change (ENNReal.ofReal v.weight * v.law sᶜ = 0) ↔ (v.law sᶜ = 0)
  rw [mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr v.weight_pos).ne']

lemma integral_raw [TraceKit R] (X : R.C) (s : ℝ) :
    ∫ e, e.trace X s ∂v.rawLaw = R.deg (v.reduce 0 s X) := by
  rw [rawLaw, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal v.weight_pos.le]
  simp_rw [show (fun e : v.Eval => e.trace X s)
    = (fun e => e.len (v.reduce 0 s X)) by ext; rw [TraceKit.len_reduce, sub_zero]]
  rw [v.integral_len (v.isLocal_reduce ..), len, mul_div_cancel₀ _ v.weight_pos.ne']

lemma integral_raw_le [TotalOnKit R] (X : R.C) [IsTorsion X] (s : ℝ) :
    ∫ e, e.trace X s ∂v.rawLaw ≤ R.deg X := by
  rw [integral_raw]
  exact (v.deg_reduce_le ..).trans (v.isBoundedSize_total.le_deg _)

lemma integral_lock [TraceKit R] (X : R.C) (hs : 0 ≤ s) :
    R.deg (X ⊗ₒ (v.lock s).quot) = ∫ e, e.trace X s ∂v.rawLaw := by
  let A := v.lineBundle s
  let I := v.lock s
  have h : v.window 0 s = (I.act A.obj).quot :=
    v.window_of_path I hs (by rw [sub_zero]; exact (v.form_lock hs).symm)
  rw [integral_raw]
  change R.deg (X ⊗ₒ I.quot) = R.deg (X ⊗ₒ v.window 0 s)
  rw [h]
  let e : IsoA (X ⊗ₒ (I.act A.obj).quot) ((X ⊗ₒ I.quot) ⊗ₒ A.obj) :=
    ((tLeft X).iso ((I.quot_act _).some.trans (tBraid ..))).trans (tAssoc ..).symm
  have r : R.rk A.obj = 1 := (R.rank_iso A.iso).trans R.rank_unit
  rw [R.deg_iso e, R.deg_tensor_right _ A.obj, IsTorsion.rk_eq, r, zero_mul, mul_one, zero_add]

lemma lintegral_raw [TotalOnKit R] (X : R.C) [IsTorsion X] :
    ∫⁻ e, e.loss X ∂v.rawLaw = ENNReal.ofReal (v.total X) := by
  rw [rawLaw, lintegral_smul_measure, smul_eq_mul]
  simpa only [setLIntegral_univ, totalOn_univ] using v.lintegral_loss Set.univ X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
