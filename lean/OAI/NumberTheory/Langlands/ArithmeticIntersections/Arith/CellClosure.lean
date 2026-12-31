module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile.VarnishFormula
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis.Gauge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Painting a clear axis; CellAPI and PFAPI

Step gauges approximate given axes at the three levels of readout:
* exact generic cost labels, to within arbitrarily small cell width
* exact local calibration of the limit boosts, the same labels
* exact identity change costs along that axis (all strikes)

With the previous tile arguments this establishes CellAPI and PFAPI.
-/

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis

open CategoryTheory Probability.Langlands

open Filter _root_.MeasureTheory Set
open scoped Ac _root_.Topology
variable {R : Arith} [Coherent R] {X : R.Bundle} (P : X.ClearAxis)

open Place Tile

lemma fst_integrable : Integrable (fun x => x.1) P.board.law :=
  (P.pos.realizes_fst P.neg).l1_iff.mp P.pos_L1

lemma l1 (z) : (P.point z).L1 :=
  (P.realizes z).l1_iff.mpr <|
    (P.fst_integrable.const_mul z).congr (P.sample_ae z).symm

def foil : ℕ → Step := SimpleFunc.approxOn _ measurable_fst univ 0 (mem_univ _)

lemma foil_limit (x : Table) : Tendsto (fun n => foil n x) atTop (𝓝 x.1) :=
  SimpleFunc.tendsto_approxOn _ _ (subset_closure (mem_univ _))

def shade (z : ℝ) (n : ℕ) : Step := (foil n).map (z * ·)

@[simp] lemma shade_zero (n : ℕ) : shade 0 n = 0 := by ext; simp [shade]

lemma integral_limit (z w t : ℝ) (s : Set Table) :
    Tendsto (fun mn : ℕ × ℕ => ∫ x in s, max (shade z mn.1 x - shade w mn.2 x - t) 0 ∂P.board.law)
      (atTop ×ˢ atTop)
      (𝓝 (∫ x in s, max (z*x.1 - w*x.1 - t) 0 ∂P.board.law)) := by
  have b (z : ℝ) (n) (x : Table) :
      ‖shade z n x‖ ≤ ‖z‖ * (‖x.1‖ + ‖x.1‖) := by
    change ‖z * foil n x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SimpleFunc.norm_approxOn_zero_le _ _ _ _) (norm_nonneg _)
  have hi := P.fst_integrable.norm.add P.fst_integrable.norm
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (((hi.const_mul ‖z‖).add (hi.const_mul ‖w‖)).add (integrable_const ‖t‖)).integrableOn ?_
  · exact .of_forall (fun _ =>
      ((((shade _ _).measurable.sub (shade _ _).measurable).sub
        measurable_const).sup measurable_const).aestronglyMeasurable)
  · refine .of_forall fun _ => .of_forall fun x => ?_
    have h (r : ℝ) : ‖max r 0‖ ≤ ‖r‖ := by
      rcases le_total r 0 with h|h
      · simp [h]
      · rw [max_eq_left h]
    exact (h _).trans ((norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (b ..) (b ..))) le_rfl))
  · exact .of_forall fun x => ((((foil_limit x).comp tendsto_fst).const_mul z).sub
      (((foil_limit x).comp tendsto_snd).const_mul w) |>.sub_const t).max tendsto_const_nhds

def brush (v : R.Place) [v.Central] (z : ℝ) : v.Paint X :=
  ⟨fun n => P.gauge v (shade z n)⟩

variable (v : R.Place) [v.Central]

@[simp] lemma brush_zero : P.brush v 0 = 0 := by
  unfold brush
  change _ = Paint.mk _
  congr
  funext n
  rw [shade_zero]
  apply IsoA.ext
  exact P.lamp_zero v

variable [LocalSingAPI R]

lemma valid (z) : (P.brush v z).Valid := by
  intro ε hε
  have h := P.integral_limit z z 0 univ
  simp only [setIntegral_univ, sub_self, sub_zero, max_self, MeasureTheory.integral_zero,
    prod_atTop_atTop_eq] at h
  obtain ⟨⟨a,b⟩,hab⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨max a b, fun n hn m hm e => ?_⟩
  change v.singCall e (P.lamp v _ ≫ₐ P.lamp v _) 0 ≤ _
  rw [lamp_seq, lamp_call]
  have le : (a,b) ≤ (n,m) := ⟨(le_max_left ..).trans hn,(le_max_right ..).trans hm⟩
  simp only [sub_zero, ← sub_eq_add_neg]
  exact (hab (n,m) le).le

lemma focus_price (z w t : ℝ) {s} (hs : MeasurableSet s) (e : v.Eval) :
    (P.brush v z).call (P.brush v w) e (P.snap v s) t ≤
      ∫ x in s, max (z*x.1 - w*x.1 - t) 0 ∂P.board.law := by
  refine le_of_tendsto_of_tendsto' ((P.valid v z).tendsto (P.valid v w) ..)
    ((P.integral_limit z w t s).comp (tendsto_id.prodMk tendsto_id)) ?_
  intro n
  change v.singCall e (P.lamp v _ ≫ₐ P.snap v s ≫ₐ P.lamp v _) t ≤ _
  rw [← Mor.seq_assoc, P.lamp_comm v _ hs, Mor.seq_assoc, lamp_seq]
  exact P.lamp_upper v e _ hs t

lemma brush_identity [SingAPI R.G] (e : v.Eval) (z w : ℝ) :
    (P.brush v z).call (P.brush v w) e (aid _) = Langlands.singCall (P.point z) (P.point w) (aid _) := by
  funext t
  have meas := (P.realizes z).meas.prodMk (P.realizes w).meas
  have sub : Measurable (fun x : Table => x.1 - x.2) := by fun_prop
  have call : Langlands.singCall (P.point z) (P.point w) (aid _) t =
      ∫ x, max (z*x.1 - w*x.1 - t) 0 ∂P.board.law := by
    rw [Langlands.singCall, singLaw, pairSingLaw_aid, (P.realizes z).pairLaw (P.realizes w),
      Measure.map_map sub meas, callPayoff, MeasureTheory.integral_map (sub.comp meas).aemeasurable
        ((show Measurable (fun x => max (x-t) 0) by fun_prop).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [P.sample_ae z, P.sample_ae w] with x hz hw
    exact congrArg (fun r => max (r-t) 0) (congrArg₂ (· - ·) hz hw)
  rw [call]
  have l := P.integral_limit z w t univ
  simp only [setIntegral_univ] at l
  refine tendsto_nhds_unique ((P.valid v z).tendsto (P.valid v w) ..)
    ((l.comp (tendsto_id.prodMk tendsto_id)).congr (fun n => ?_))
  symm
  change v.singCall e (P.lamp v _ ≫ₐ aid _ ≫ₐ P.lamp v _) t = _
  rw [Mor.aid_seq, lamp_seq, lamp_call]
  rfl

variable {s : Set Table} {z a d : ℝ}

omit [LocalSingAPI R] in
lemma focus_mark (hs : MeasurableSet s) (h : ∀ x ∈ s, |z*x.1 - a| ≤ d) :
    Mark (P.point z) 0 (P.focus s) a d := by
  have m := P.realizes z
  have ge (t) : (P.point z).ge t = P.region {x | t ≤ sample z x} := by
    rw [P.region_upper (m.event_ge t), m.cut_ge]
  constructor
  · rw [← P.focus_inter hs hs, inter_self]
  · intro t
    rw [Score.zero_def, Score.ge_constant]
    split_ifs with ht
    · exact le_top
    rw [Mor.push_le_iff, Mor.pull_bot, P.ker_focus hs, ge]
    apply P.region_mono (m.event_ge t).meas hs.compl
    filter_upwards [P.sample_ae z] with x hx hy hx'
    change t ≤ sample z x at hy
    have := (abs_le.mp (h x hx')).2
    linarith
  · intro t
    rw [Score.zero_def, Score.ge_constant]
    split_ifs with ht
    · refine (Mor.push_le_range ..).trans ?_
      rw [P.range_focus hs, ge]
      apply P.region_mono hs (m.event_ge _).meas
      filter_upwards [P.sample_ae z] with x hx hx'
      have := (abs_le.mp (h x hx')).1
      linarith
    · rw [Mor.push_bot]
      exact bot_le

lemma focus_tint (hs : MeasurableSet s) (h : ∀ x ∈ s, |z*x.1 - a| ≤ d) :
    Tint (P.brush v z) (P.focus s) a d := by
  constructor
  · rw [← P.focus_inter hs hs, inter_self]
  · intro e
    rw [← P.brush_zero v]
    refine (P.focus_price v z 0 _ hs e).trans (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_mem hs] with x hx
    have := (abs_le.mp (h x hx)).2
    rw [Pi.zero_apply]
    exact max_le (by linarith) le_rfl
  · intro e
    rw [← P.brush_zero v]
    refine (P.focus_price v 0 z _ hs e).trans (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_mem hs] with x hx
    have := (abs_le.mp (h x hx)).1
    rw [Pi.zero_apply]
    exact max_le (by linarith) le_rfl

omit [LocalSingAPI R] in
lemma stock {Z : Set ℝ} (hZ : Z.Finite) (hd : 0 < d) (p : Endo X → Prop)
    (hit : ∀ b : ℝ, ∀ {s}, MeasurableSet s →
      (∀ z ∈ Z, ∀ x ∈ s, |z*x.1 - z*b| ≤ d) → p (P.focus s)) :
    Stock X p := by
  intro ε hε
  obtain ⟨K,_,hK,err⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top P.board.law _) (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨P.focus K, ?_, ?_⟩
  · let U (b : ℝ) := ⋂ z ∈ Z, {x : Table | |z*x.1 - z*b| < d}
    have op (b) : IsOpen (U b) :=
      hZ.isOpen_biInter (fun z _ => isOpen_lt (by fun_prop) continuous_const)
    have cov : K ⊆ ⋃ b, U b := fun x _ =>
      mem_iUnion.mpr ⟨x.1, mem_iInter₂.mpr (fun z _ => by simp [hd])⟩
    obtain ⟨l,hl⟩ := hK.elim_finite_subcover U op cov
    suffices all : ∀ t : Finset ℝ, ∀ s : Set Table, MeasurableSet s →
        s ⊆ ⋃ b ∈ t, U b → Pile p (P.focus s) by
      exact all l K hK.measurableSet hl
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro s _ h
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at h
      subst s
      rw [focus_empty]
      exact .zero
    | insert b t _ ih =>
      intro s hs h
      rw [Finset.set_biUnion_insert] at h
      have m := (op b).measurableSet
      have dj : Disjoint (s ∩ U b) (s \ U b) :=
        disjoint_left.mpr (fun x hx k => k.2 hx.2)
      rw [show s = (s ∩ U b) ∪ (s \ U b) by simp,
        P.focus_union (hs.inter m) (hs.diff m) dj]
      refine .add (.single (hit b (hs.inter m) ?_)) (ih _ (hs.diff m) ?_)
      · intro z hz x hx
        have := mem_iInter₂.mp hx.2 z hz
        exact le_of_lt this
      · exact fun x hx => (h hx.1).resolve_left hx.2
  · rw [Mor.dist_eq, ← AF.map_aid, ← AF.map_sub, ← P.focus_compl hK.measurableSet]
    change rk (R.gen.map (P.focus Kᶜ)).range ≤ ε
    rw [P.range_focus hK.measurableSet.compl, P.region_mass hK.measurableSet.compl]
    rw [compl_eq_univ_sdiff, ← ENNReal.toReal_ofReal hε.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top err.le

lemma calib (z) : Calib (P.brush v z) (P.point z) := by
  refine ⟨P.valid v z, fun d hd => P.stock (finite_singleton z) hd _ ?_⟩
  intro b s hs h
  have w := h z rfl
  exact ⟨_,P.focus_mark hs w,P.focus_tint v hs w⟩

lemma varnish [SingAPI R.G] : Varnish X P.point where
  l1 := P.l1
  calib _ _ z := (P.calib _ z).choice
  agree v _ e z w := ((P.calib v z).call (P.calib v w) e _).trans (P.brush_identity v e z w)
  joint Z hZ _d hd := P.stock hZ hd _ (by
    intro b s hs h
    exact ⟨LinearMap.mulRight ℝ b, fun z hz => P.focus_mark hs (h z hz)⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

private lemma basis (R : Arith) [Coherent R] [LocalSingAPI R] [SingAPI R.G] :
    Tile.Basis R := fun _ P => P.varnish

public instance instCellAPI (R : Arith) [Coherent R] [SlopeTensor R] [LocalSingAPI R]
    [SingAPI R.G] : CellAPI R :=
  ⟨(basis R).rules⟩

public instance instPFAPI (R : Arith) [Compatible R] [SlopeTensor R] [LocalSingAPI R]
    [SingAPI R.G] : PFAPI R :=
  Tile.pfAPI (basis R)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
