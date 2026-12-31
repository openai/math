module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLMS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.MeasureTheory.Langlands.Dense

/-! # Rescaling local sections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter
variable {R : Arith} {c d : {x : ℝ // 0 < x}}
  {v : R.Place} {w : (R.scale c).Place} (h : v.Scales w d)
  [EvalSimplex]

lemma back_mp : MeasurePreserving h.eval.symm w.law v.law :=
  MeasurePreserving.symm h.eval.toMeasurableEquiv h.eval_mp

lemma len_back (e : w.Eval) (X) :
    e.len X = d * (h.eval.symm e).len X := by erw [← h.eval_len,h.eval.apply_symm_apply]

variable [HaveSys]

def there (e : w.Eval) := h.resizeEval _ e (h.len_back e)

variable {A : Row R.B}

lemma there_pt (e : w.Eval) (x : v.Lat A.bdl) :
    h.there e (v.sections.rep x.pt (h.eval.symm e)) =
      w.sections.rep (h.resize x.pt) e := by
  rw [Lat.rep_pt,h.resize_pt,Lat.rep_pt]
  exact h.resizeEval_pt _ _ _ x

lemma there_ae (x : v.system A) :
    ∀ᵐ e ∂w.law, h.there e (v.sections.rep x (h.eval.symm e)) =
      w.sections.rep (h.resize x) e := by
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (v.sectionsInputs.dense A x)
  obtain ⟨m,hm,l⟩ := v.sections.subseq_tendsto lim
  have k : Tendsto (fun n => h.resize (u (m n))) atTop (nhds (h.resize x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [h.resize.dist_eq]
    simpa using (tendsto_iff_dist_tendsto_zero.mp (lim.comp hm.tendsto_atTop)).const_mul d.val
  obtain ⟨n,hn,r⟩ := w.sections.subseq_tendsto k
  filter_upwards [h.back_mp.quasiMeasurePreserving.ae l,r] with e f g
  have t : Tendsto (fun j => h.there e (v.sections.rep (u (m (n j))) (h.eval.symm e))) atTop
      (nhds (h.there e (v.sections.rep x (h.eval.symm e)))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [(h.there e).dist_eq]
    simpa using (tendsto_iff_dist_tendsto_zero.mp (f.comp hn.tendsto_atTop)).const_mul d.val
  refine tendsto_nhds_unique_of_eventuallyEq t g (.of_forall fun j => ?_)
  obtain ⟨_,z,eq,-⟩ := hu (m (n j))
  beta_reduce
  rw [← eq]
  exact h.there_pt ..

lemma dist_ae (x y : v.system A) :
    ∀ᵐ e ∂w.law, dist (w.sections.rep (h.resize x) e) (w.sections.rep (h.resize y) e) =
      d.val * dist (v.sections.rep x (h.eval.symm e)) (v.sections.rep y (h.eval.symm e)) := by
  filter_upwards [h.there_ae x,h.there_ae y] with e hx hy
  rw [← hx,← hy,(h.there e).dist_eq]

lemma good_resize {x : v.system A} (hx : v.sections.Good x) : w.sections.Good (h.resize x) := by
  apply w.sections.complete
  intro ε hε
  obtain ⟨_,_,⟨y,rfl,rfl⟩,-,hy⟩ := v.sections_generatedBy.approx hx (ε/d) (div_pos hε d.prop)
  refine ⟨h.resize y.pt, h.resize_pt y ▸ Lat.good_pt _, ?_⟩
  filter_upwards [h.dist_ae x y.pt] with e he
  rw [he,Lat.rep_pt]
  exact (le_div_iff₀' d.prop).mp (hy _)

lemma there_exact {x : v.system A} (hx : v.sections.Good x) (e : w.Eval) :
    h.there e (v.sections.rep x (h.eval.symm e)) = w.sections.rep (h.resize x) e := by
  apply dist_eq_zero.mp
  suffices dist (h.there e (v.sections.rep x (h.eval.symm e))) (w.sections.rep (h.resize x) e) ≤ 0
    from le_antisymm this dist_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_,_,⟨y,rfl,rfl⟩,-,hy⟩ :=
    v.sections_generatedBy.approx hx (ε/2/d) (div_pos (half_pos hε) d.prop)
  have hz := y.good_pt
  apply (dist_triangle _ (w.sections.rep (h.resize y.pt) e) _).trans
  rw [dist_comm _ (w.sections.rep (h.resize x) e)]
  have t : dist (w.sections.rep (h.resize x) e) (w.sections.rep (h.resize y.pt) e) =
      d.val * dist (v.sections.rep x (h.eval.symm e)) (v.sections.rep y.pt (h.eval.symm e)) :=
    by_ae w.law (isClosed_eq
    (w.sections.continuous_dist (h.good_resize hx) (h.good_resize hz))
    (continuous_const.mul ((v.sections.continuous_dist hx hz).comp h.eval.symm.continuous)))
    (h.dist_ae x y.pt) e
  rw [t, ← h.there_pt,(h.there e).dist_eq]
  rw [y.rep_pt]
  linarith [(le_div_iff₀' d.prop).mp (hy (h.eval.symm e))]

lemma bounded_resize (x : v.system A) :
    (∃ C, ∀ᵐ e ∂w.law, dist (w.sections.rep (h.resize x) e) 0 ≤ C) ↔
      ∃ C, ∀ᵐ e ∂v.law, dist (v.sections.rep x e) 0 ≤ C := by
  have he := h.dist_ae x 0
  rw [show h.resize (0 : v.system A) = 0 from h.resize.map_center _] at he
  simp only [LMS.Sections.rep_zero_exact] at he
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C/d,?_⟩
    filter_upwards [h.eval_mp.quasiMeasurePreserving.ae (he.and hC)] with e hv
    rw [le_div_iff₀' d.prop]
    rw [← h.eval.symm_apply_apply e]
    exact hv.1.symm.trans_le hv.2
  · rintro ⟨C,hC⟩
    exact ⟨d * C, (he.and (h.back_mp.quasiMeasurePreserving.ae hC)).mono fun _ hv =>
      hv.1.trans_le (mul_le_mul_of_nonneg_left hv.2 d.prop.le)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales
