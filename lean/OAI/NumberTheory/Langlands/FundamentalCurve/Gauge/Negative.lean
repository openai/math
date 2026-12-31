module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Slim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UIOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! UI of both ends of a slim gauge sequence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}

private lemma goes {X Y : R.C} {i : Mor X Y} (m : i.Monic)
    {V : Sb Y} (h : i.range ≤ V) : ∃ j : Mor X V.obj, j.Monic := by
  have m' : i.factor.Monic := .of_seq (g := i.range.incl) (by rw [Mor.factor_incl]; exact m)
  exact ⟨_,m'.seq (Sb.ofLE_monic h)⟩

private lemma floor [Coherent R] (W E H : R.Bundle) {i : Mor W.obj H.obj} (m : i.Monic)
    {j : Mor E.obj H.obj} (n : j.Monic)
    (w : W.rank = H.rank) (e : E.rank = H.rank) (x : ℝ) :
    W.dNeg x ≤ E.dNeg x + (H.deg - W.deg) := by
  rw [E.rank_eq_rk, H.rank_eq_rk] at e
  have p : (R.η.map j).Epic :=
    (len_faithful R.G).epic_of_rk (((len R.G).rk_monic (R.exact.map_monic n)).trans e)
  apply le_trans _ (add_le_add (E.dNeg_eta_epic H j p x) le_rfl)
  unfold Bundle.dNeg
  rw [w]
  linarith [W.dPlus_monic H m x]

lemma negative [Coherent R] (f g : Gauge R) (x : ℝ) :
    (f.source.tensor g.B).dNeg x ≤ (f.B.tensor g.source).dNeg x +
      g.gap f * (f.B.rank * g.B.rank) := by
  let roof := f.west g ⊔ f.east g
  have : IsTorsion (f.west g).quot := .of_iso (f.westQuot g)
  have : IsTorsion roof.quot :=
    .of_epic (Sb.quotOfLE_epic (show f.west g ≤ roof from le_sup_left))
  let H := Bundle.of roof.obj
  have r : H.rank = f.B.rank * g.B.rank := by
    rw [f.B.rank_eq_rk, g.B.rank_eq_rk, ← R.rk_tensor, R.rk_exact roof.short,
      IsTorsion.rk_eq roof.quot, add_zero]
    rfl
  have a := (R.exact_right g.B.obj).map_monic f.U.incl_monic
  have b := (R.exact_left f.B.obj).map_monic g.U.incl_monic
  obtain ⟨i,hi⟩ := goes a (show f.west g ≤ roof from le_sup_left)
  obtain ⟨j,hj⟩ := goes b (show f.east g ≤ roof from le_sup_right)
  have d : H.deg - (f.source.tensor g.B).deg = g.gap f * (f.B.rank * g.B.rank) := by
    have q : R.deg (f.west g).obj = (f.source.tensor g.B).deg := R.deg_range_of_monic a
    change R.deg (f.west g ⊔ f.east g).obj - _ = _
    rw [← q, gap_cylinder']
    linarith [R.deg_sup_add_deg_inf (f.west g) (f.east g)]
  rw [← d]
  refine floor _ _ _ hi hj ?_ ?_ x
  · rw [r, ← rank_source f]; exact R.rank_tensor ..
  · rw [r, ← rank_source g]; exact R.rank_tensor ..

lemma Slim.ui [Compatible R] [DeviationAPI] {f : ℕ → Gauge R}
    (h : Slim f) {U : UFrame ℕ} (hu : U.f ≤ atTop) :
    UI U (fun n => (f n).B) ∧ UI U (fun n => (f n).source) := by
  have t (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in U.f, (f n).B.dAbs 0 < ε :=
    hu (h.thin.eventually (gt_mem_nhds he))
  have tar : UI U (fun n => (f n).B) := ui_iff_deviation.mpr
    ⟨⟨1,Eventually.of_forall fun n => (h.rank n).le⟩,
      fun ε he => ⟨0,(t ε he).mono fun _ hn => (Bundle.dPlus_le_dAbs ..).trans hn.le⟩,
      fun ε he => ⟨0,(t ε he).mono fun _ hn => (Bundle.dNeg_le_dAbs ..).trans hn.le⟩⟩
  refine ⟨tar, ui_iff_deviation.mpr
    ⟨⟨1,Eventually.of_forall fun n => ((rank_source _).trans (h.rank n)).le⟩,
      fun ε he => ?_, fun ε he => ?_⟩⟩
  · obtain ⟨y,k⟩ := tar.upper' ε he
    exact ⟨y,k.mono fun n => le_trans ((f n).source.dPlus_monic _ (f n).U.incl_monic y)⟩
  obtain ⟨m,k⟩ := eventually_atTop_prod_self.mp
    (h.effective.eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨x,b⟩ := (tar.tensor (UI.const U (f m).source)).lower' _ (half_pos he)
  refine ⟨x - (f m).B.avg, ?_⟩
  filter_upwards [b, hu (eventually_ge_atTop m)] with n bn hn
  have g := (gap_le_delta (f m) (f n)).trans (le_of_lt (k m n le_rfl hn))
  have w := (f n).source.dNeg_tensor_ge (f m).B (x - (f m).B.avg)
  rw [h.rank, one_mul, sub_add_cancel] at w
  have z := w.trans (negative ..)
  rw [h.rank, h.rank, one_mul, mul_one] at z
  exact z.trans ((add_le_add bn g).trans_eq (add_halves _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
