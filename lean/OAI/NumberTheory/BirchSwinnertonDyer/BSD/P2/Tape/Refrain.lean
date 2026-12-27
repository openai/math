module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Shuttle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Filtration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The pitch of a local problem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

open MeasureTheory

private lemma ae_gap {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L] {f : Score L} {g : ℕ → Score L}
    (hf : f.L1) (hg : ∀ n, (g n).L1) (hs : Summable fun n => (g n).d₁ f) :
    ∀ᵐ t ∂volume, Tendsto (fun n => (g n).level t) atTop (𝓝 (f.level t)) := by
  let d (n) (t) := dist ((g n).level t) (f.level t)
  have hi (n) : Integrable (d n) := Score.integrable_gap (hg n) hf
  have hm (n) := (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he : ∀ᵐ t ∂volume, ∑' n, ENNReal.ofReal (d n t) < ⊤ := by
    refine ae_lt_top' (AEMeasurable.tsum hm) ?_
    have ht (n) : (∫⁻ t, ENNReal.ofReal (d n t)) = ENNReal.ofReal ((g n).d₁ f) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => dist_nonneg)).symm
    rw [lintegral_tsum hm, tsum_congr ht, ← ENNReal.ofReal_tsum_of_nonneg _ hs]
    · exact ENNReal.ofReal_ne_top
    · exact fun n => Score.d₁_nonneg _ _
  filter_upwards [he] with t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [d, ENNReal.toReal_ofReal dist_nonneg] using
    (ENNReal.summable_toReal ht.ne).tendsto_atTop_zero

private lemma transported {X : A.C} {s : Cut X} (r : Rational s) (t : ℝ) :
    pushCut (sat s).arrow (geCut _ t) = betweenGE ⊥ s t := by
  have win (y : ℝ) : Wins ⊥ s (-y) (pushCut (sat s).arrow (geCut _ y)) := by
    have g := rational_geCut (sat s : A.C) y
    refine ⟨g.push _, bot_le, (pushCut_mono _ le_top).trans ?_, ?_⟩
    · rw [pushCut_top, imageSubobject_mono, Subobject.mk_arrow, r.liftCut_sat]
    · rw [cutChi, g.cutDeg_push_mono, size_pushCut_mono, ← cutChi, cutChi_geCut,
        r.H0_sat, Hcut]
      rw [imageSubobject_mono, Subobject.mk_arrow]
      exact r.saturated
  apply tendsto_nhds_unique _ ((hasRational_bot s).tendsto_GE win t)
  exact (continuous_pushCut _).continuousAt.tendsto.comp (tendsto_geCut_left _ t)

variable {T : Tape A}

private lemma Shuttle.level_web (P : T.Shuttle F X) (h : liftCut P.web = ⊤) (t : ℝ) :
    (tone P.web).level t = pushCut P.f (betweenGE ⊥ P.s t) := by
  obtain ⟨e, eq⟩ := P.iso_web
  rw [level_tone h, level_pitch]
  have z : pushCut e.hom (geCut _ t) = geCut _ t := by
    refine le_antisymm (push_geCut_le ..) ?_
    simpa [← pushCut_comp] using pushCut_mono e.hom (push_geCut_le e.inv t)
  rw [← z, ← pushCut_comp, eq, pushCut_comp, transported P.rat]

variable [Shifts A] [H.Good A] [T.Good] [Neutral X]

private lemma Shuttle.orbit_level (P : T.Shuttle F X) (h : liftCut P.web = ⊤) (t : ℝ) :
    T.Orbit F ((tone P.web).level t) (fun y => (tone (P.thread y)).level (y.R * t)) := by
  rw [P.level_web h]
  convert! (P.core.orbit.betweenGE t).push P.f using 1
  funext y
  apply (P.move y).level_web
  change liftCut (P.thread y) = ⊤
  rw [P.lift_thread, h, tr_top]

private lemma closed_graph (T : Tape A) [T.Good] (F : Level) (X : A.C) [Neutral X]
    (y : TimeAxis) :
    IsClosed {p : Cut X × Cut X | T.Core F p.1 ∧ T.tr y p.1 = p.2} := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  have hg (n) : T.Core F (u n).1 := (hu n).1
  have h (z) : CauchySeq (fun n => T.tr z (u n).1) := by
    rw [Metric.cauchySeq_iff]
    simp_rw [fun m n => (hg m).dist_tr (hg n) z]
    exact Metric.cauchySeq_iff.mp hx.fst_nhds.cauchySeq
  choose f hf using fun z => cauchySeq_tendsto_of_complete (h z)
  have hf' : Tendsto (fun n z => T.tr z (u n).1) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf
  have o : T.Orbit F x.1 f := (T.isClosed_orbit F X).mem_of_tendsto (hx.fst_nhds.prodMk_nhds hf')
    (Eventually.of_forall (fun n => (hg n).orbit))
  exact ⟨o.core, (o.tr_eq y).trans (tendsto_nhds_unique
    ((hf y).congr fun n => (hu n).2) hx.snd_nhds)⟩

private lemma ae_left {p : ℝ → Prop} (t : ℝ) (h : ∀ᵐ u ∂volume, p u) :
    ∃ᶠ u in 𝓝[<] t, p u := by
  intro k
  obtain ⟨a, ha, he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp k
  have z := measure_mono_null he (ae_iff.mp h)
  rw [Real.volume_Ioo] at z
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne' z

omit [Shifts A] [H.Good A] in
private lemma ae_tone (L : Subobject X) (h : liftCut L = ⊤) (M : ℕ → Subobject X)
    (hm : ∀ n, DNear (M n) L ((1 / 2)^n)) :
    ∀ᵐ u ∂volume, Tendsto (fun n => (tone (M n)).level u) atTop (𝓝 ((tone L).level u)) := by
  have k (n) := (hm n).lift.trans h
  refine ae_gap (l1_tone h) (fun n => l1_tone (k n)) ?_
  refine .of_nonneg_of_le (fun n => Score.d₁_nonneg ..) ?_
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ)/2 < 1)).mul_left 2)
  intro n
  refine (d₁_tone (k n) h).trans ?_
  have a := (hm n).fwd.le
  have b := (hm n).bwd.le
  rw [dgap_eq] at a
  rw [dgap_eq, inf_comm] at b
  linarith only [a,b]

/-- Covariance from presentations converging at a pair of labels at a time. -/
lemma orbit_of_shuttle (L : TimeAxis → Subobject X) (h : ∀ y, liftCut (L y) = ⊤)
    (app : ∀ (y : TimeAxis) (r : ℝ), 0 < r → ∃ P : T.Shuttle F X,
      DNear P.web (L 1) r ∧ DNear (P.thread y) (L y) r)
    (t : ℝ) :
    T.Orbit F ((tone (L 1)).level t) (fun y => (tone (L y)).level (y.R * t)) := by
  have H (y : TimeAxis) :
      T.Core F ((tone (L 1)).level t) ∧
      T.tr y ((tone (L 1)).level t) = (tone (L y)).level (y.R * t) := by
    choose P hw hy using fun n : ℕ => app y ((1 / 2)^n) (by positivity)
    have w := ae_tone _ (h 1) _ hw
    have v := (Measure.quasiMeasurePreserving_smul volume y.R_pos.ne').ae
      (ae_tone _ (h y) _ hy)
    have m : Tendsto (fun u => y.R * u) (𝓝[<] t) (𝓝[<] (y.R * t)) := by
      exact tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.mul continuous_id).continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ g => mul_lt_mul_of_pos_left g y.R_pos⟩
    have c := closed_graph T F X y
    refine c.mem_of_frequently_of_tendsto (ae_left t ?_) (((tone (L 1)).tendsto_level_left t)
      |>.prodMk_nhds (((tone (L y)).tendsto_level_left _).comp m))
    filter_upwards [w, v] with u a b
    refine c.mem_of_tendsto (a.prodMk_nhds b) (Eventually.of_forall fun n => ?_)
    have p := (P n).orbit_level ((hw n).lift.trans (h 1)) u
    exact ⟨p.core, p.tr_eq y⟩
  convert! (H 1).1.orbit using 1
  exact funext fun y => (H y).2.symm

lemma subdeg_of_orbit (L : TimeAxis → Subobject X) (h : ∀ y, liftCut (L y) = ⊤)
    (o : ∀ t, T.Orbit F ((tone (L 1)).level t) (fun y => (tone (L y)).level (y.R * t)))
    (y : TimeAxis) :
    subdeg (L y) = y.R * subdeg (L 1) := by
  let f := (tone (L 1)).scale y.R
  have law : (tone (L y)).law = f.law := by
    refine Measure.ext_of_Ici _ _ fun t => ?_
    rw [← ofReal_measureReal (μ := (tone (L y)).law), ← ofReal_measureReal (μ := f.law),
      Score.law_Ici, Score.law_Ici, Score.level_scale _ y.R_pos]
    congr 1
    simpa only [mul_div_cancel₀ _ y.R_pos.ne'] using (o (t / y.R)).size y
  rw [← trace_tone (h y), ← trace_tone (h 1), ← Score.trace_scale _ y.R_pos.le,
    Score.trace, law]
  rfl

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
