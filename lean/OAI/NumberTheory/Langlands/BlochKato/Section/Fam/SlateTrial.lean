module

public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Dense
public import OAI.NumberTheory.Langlands.RankedSamples
public import OAI.NumberTheory.Langlands.Surplus
public import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Trial approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Section.Fam _root_.Filter Topology
open scoped NNReal

variable {D : DivSys} (F : Fam D) [F.Sound]
variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

namespace Section.Fam

private theorem trial_refine {A} (e : F.free.pair.HasError A) {x}
    (h : (F.free.pair.mix 1 1).Regular x) {ε : ℝ} (he : 0 < ε) :
    ∃ y, F.Trial y ∧ dist x y < ε ∧
      ∀ i, dist ((F.free.axis i).potential x) ((F.free.axis i).potential y) < ε := by
  obtain ⟨u,hu,hf,hl⟩ := x.approx_levels
  have both := (e.regular_iff zero_lt_one zero_lt_one).mp h
  have value i : Tendsto (fun n => (F.free.axis i).potential (u n)) atTop
      (𝓝 ((F.free.axis i).potential x)) := by
    obtain ⟨b,hb⟩ : (F.free.axis i).potential.Regular x := by
      cases i
      · exact both.1
      · exact both.2
    exact Concave.tendsto_of_slope_band hb hu fun n =>
      ((F.free.axis i).sf (F.free.axis_l2 i)).sublevel (hl n) hb
  obtain ⟨n,p,q⟩ := ((Metric.tendsto_nhds.mp hu ε he).and
    (eventually_all.mpr fun i => Metric.tendsto_nhds.mp (value i) ε he)).exists
  refine ⟨u n,?_,by rwa [dist_comm],fun i => by rw [dist_comm]; exact q i⟩
  have hm : (F.free.mix 1 1).potential.Regular x := by
    have s := ((F.free.axis false).pf (F.free.axis_l2 false)).pair_mix
      (F.free.axis_l2 true) (a := 1) (b := 1) zero_lt_one zero_lt_one
    rw [NNReal.coe_one] at s
    exact s.regular h
  obtain ⟨m,C,s,_,anti,point,cut⟩ := (hf n).exists_point
  refine ⟨m,C,s,fun i => ?_,anti.antitone,Score2.ext (congrArg Score.ge point.symm)⟩
  have k : C.cut i ∈ (u n).levelSet := .inr (.inr (.inl (by rw [← cut]; exact ⟨i,rfl⟩)))
  exact (F.rr.mix_regular F.free zero_lt_one zero_lt_one _).mp
    (((F.free.mix 1 1).sf (F.free.mix_l2 zero_lt_one zero_lt_one)).regular_level hm (hl n k))

theorem trial_build [AxisAPI] [ReserveAPI] : F.TrialFacts where
  trial_mem := by
    rintro _ ⟨n,C,s,hc,hs,rfl⟩
    have p i := ((F.free.axis i).gf (F.free.axis_l2 i) C).point_mem
      (fun k => (F.rr.axis_regular _ i (hc k)).finite) hs
    exact ⟨p false,p true⟩
  approx x := by
    let f := F.free.pair.mix 1 1
    have core := F.free.dense_pair x
    have err := (Model.hasReserve_chi (show F.free.FiniteChi by
      unfold Model.FiniteChi; rw [F.ax.chi_free]; simp)).error
    let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
    have pos n : 0 < t n := by unfold t; positivity
    have lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have right : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall pos⟩
    choose u h d v using fun n => F.trial_refine err (f.regular_prox (pos n) x) (pos n)
    refine ⟨u,h,((f.tendsto_prox_zero_of_closure core).comp right).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) lim),fun i hi => ?_⟩
    have p : Tendsto (fun t => (F.free.axis i).potential (f.prox t x))
        (𝓝[>] 0) (𝓝 ((F.free.axis i).potential x)) := by
      cases i
      · exact err.tendsto_h zero_lt_one zero_lt_one core hi
      · exact err.tendsto_v zero_lt_one zero_lt_one core hi
    exact (p.comp right).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (v n i).le) lim)

end Section.Fam

end OAI.NumberTheory.Langlands.BlochKato
