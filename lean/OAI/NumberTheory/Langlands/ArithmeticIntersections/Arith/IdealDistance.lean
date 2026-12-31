module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Distance of ideals via depth
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac ENNReal

variable {R : Arith}

lemma Place.Eval.Lower.sup [PrefixKit R] {v : R.Place} {e : v.Eval} {X : R.C}
    {U V : Sb X} {t} (u : e.Lower U t) (w : e.Lower V t) : e.Lower (U ⊔ V) t := by
  let r := v.reduce 0 t
  have p (S : Sb X) : e.Lower S t ↔ e.len (r.sub S).obj = 0 := by
    rw [e.len_reduce_sub, sub_zero, sub_eq_zero]; exact eq_comm
  rw [p] at u w ⊢
  have k := (e.subrank (v.isLocal_reduce 0 t X)).mod (r.sub U) (r.sub V)
  rw [(v.reduce_rightExact 0 t).sub_sup]
  simp only [e.subrank_apply, u, w] at k
  linarith [e.len_nonneg (r.sub U ⊔ r.sub V).obj, e.len_nonneg (r.sub U ⊓ r.sub V).obj]

namespace Ideal

lemma lower_iff [SlopeTensor R] {v : R.Place} (e : v.Eval) (I : R.Ideal) (t : ℝ) :
    e.Lower I.sub t ↔ ENNReal.ofReal t ≤ e.loss I.quot := by
  have b := e.trace_bundle R.unit t
  rw [show R.unit.rank = 1 from R.rank_unit, one_mul] at b
  change e.trace I.quot t = e.trace R.unit.obj t ↔ _
  rw [b, ← ENNReal.ofReal_eq_ofReal_iff (e.trace_nonneg ..) (le_max_right ..),
    I.trace_quot, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le, min_eq_left_iff]

lemma loss_sup [PrefixKit R] [SlopeTensor R] {v : R.Place} (e : v.Eval)
    {I J K : R.Ideal} (h : IsLUB {I.form, J.form} K.form) :
    e.loss K.quot = min (e.loss I.quot) (e.loss J.quot) := by
  have i : I ≤ K := h.1 (Or.inl rfl)
  have j : J ≤ K := h.1 (Or.inr rfl)
  refine (le_min (loss_anti e i) (loss_anti e j)).antisymm ?_
  have s := R.unit.shadow_lub I.le_unit J.le_unit h
  rw [shadow,shadow,shadow] at s
  by_contra! l
  obtain ⟨a,lo,hi⟩ := exists_between l
  have g : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal (ne_top_of_lt hi)
  rw [← g] at lo hi
  rw [lt_min_iff] at hi
  refine lo.not_ge ?_
  rw [← lower_iff, s]
  exact ((lower_iff ..).mpr hi.1.le).sup ((lower_iff ..).mpr hi.2.le)

variable [TotalOnKit R] [SlopeTensor R]
  {ι : Type} {w : ι → R.Place} (cp : Pairwise fun i j => (w i).Coprime (w j))
  (wt : ∀ i, (w i).weight = 1)
include cp wt

omit [SlopeTensor R] in
private lemma full {I : R.Ideal} (h : residual w I.quot = 0) :
    ENNReal.ofReal I.mass = ∑' i, ∫⁻ e, e.loss I.quot ∂(w i).law := by
  unfold residual at h
  rw [mass, sub_eq_zero.mp h, ENNReal.ofReal_tsum_of_nonneg
    (fun i => (w i).isBoundedSize_total.nonneg _) (summable_total cp _)]
  refine tsum_congr (fun i => ?_)
  rw [← (w i).totalOn_univ, ← (w i).lintegral_loss, wt, Measure.restrict_univ,
    ENNReal.ofReal_one, one_mul]

lemma dist_le_pair {I K : R.Ideal} (h : residual w I.quot = 0) (p : I ≤ K) :
    edist I K = ∑' i, ∫⁻ e, (e.loss I.quot - e.loss K.quot) ∂(w i).law := by
  have r := (isBoundedSize_residual cp).toIsTorsionSize
  have k := ((r.ideal_le p).trans_eq h).antisymm (r.nonneg _)
  apply (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := K.mass))).mp
  rw [edist_of_le p, ← ENNReal.ofReal_add (sub_nonneg.mpr (mass_anti p)) K.mass_nonneg,
    sub_add_cancel, full cp wt h, full cp wt k, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  rw [← lintegral_add_right _ (K.continuous_loss _).measurable]
  exact lintegral_congr fun e => (tsub_add_cancel_of_le (loss_anti e p)).symm

lemma dist_eq [PrefixKit R] {I J : R.Ideal}
    (hi : residual w I.quot = 0) (hj : residual w J.quot = 0) :
    edist I J = ∑' i, ∫⁻ e, (e.loss I.quot - e.loss J.quot +
      (e.loss J.quot - e.loss I.quot)) ∂(w i).law := by
  obtain ⟨L,h⟩ := Form.exists_lub I.le_unit J.le_unit
  let K : R.Ideal := ⟨L,h.2 (by rintro _ (rfl|rfl); exact I.le_unit; exact J.le_unit)⟩
  have d : edist I J = edist I K + edist J K := Form.edist_lub h
  have i : I ≤ K := h.1 (Or.inl rfl)
  have j : J ≤ K := h.1 (Or.inr rfl)
  rw [d, dist_le_pair cp wt hi i, dist_le_pair cp wt hj j, ← ENNReal.tsum_add]
  refine tsum_congr fun a => ?_
  have m : Measurable (fun e : (w a).Eval => e.loss I.quot - e.loss K.quot) :=
    (I.continuous_loss _).measurable.sub (K.continuous_loss _).measurable
  rw [← lintegral_add_left m]
  refine lintegral_congr fun e => ?_
  rw [loss_sup e (K := K) h, tsub_min, min_comm, tsub_min]

end Ideal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
