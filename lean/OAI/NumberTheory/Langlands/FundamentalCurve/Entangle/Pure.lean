module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Flood
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Launch

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle



structure Pure (κ : Fin 2 → ℝ) (δ L : ℝ) (B : Bank) (w : Thread) : Prop
    extends TopThread κ δ L B w where
  nil : Channel.B.apart w diagonal diagonal = 0
  trace_flat : (w 1).r (diagonal.total _) = 0

variable {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread}

theorem TopThread.purify (h : TopThread κ δ L B w) :
    ∃ w', Pure κ δ L B w' := by
  let u := Ultrafilter.of (atTop (α:=ℕ))
  let n := Nat.succ
  have hn : Tendsto n ↑u atTop :=
    (tendsto_add_atTop_nat 1).mono_left (Ultrafilter.of_le _)
  choose v hm hv hw hr hb using fun i => h.flood (n:=n i) (Nat.succ_pos i)
  have ht : Track κ δ L u (fun _ => B) v :=
    ⟨h.params,hn,fun _ he => Eventually.of_forall fun _ => h.good.mono he.le,
      Eventually.of_forall hm⟩
  have tz : Tendsto (fun i => 448 * (n i:ℝ)⁻¹) ↑u (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop.const_mul (448:ℝ)
  obtain ⟨z,hz,hz'⟩ := ht.roundize (ht.small_of_overall
    (squeeze_zero (fun i => (h.good.legal (hm i)).w_pos _) hw tz))
  obtain ⟨w',hw',hc⟩ := hz.compress_const
  have live : Live κ δ L B w' := ⟨hw',h.params,h.good⟩
  have sc : ampSum w ≤ ampSum w' := by
    refine Finset.sum_le_sum fun g _ => ?_
    have t0 := (h.toTight.avg_limit Channel.H (route g) (route g)).comp hn
    have t1 := hz.avg_limit Channel.H (route g) (route g) hc
    rw [h.apart_h] at t0
    rw [live.apart_h] at t1
    have le := le_of_tendsto_of_tendsto t0 t1 (by
      filter_upwards [hz'] with i hi
      unfold Channel.read
      rw [(route g).central_avg.h (route g).central_avg hi]
      exact (hv i).h_le (route g).avg_mem (route g).avg_mem)
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right le (by norm_num)) (h.params.pos _)
  have tr : Tendsto (fun i => (z i).r (diagonal.avg _)) ↑u (𝓝 0) := by
    apply squeeze_zero' (hz.legal.mono fun i hi => hi.r_pos diagonal.avg_mem) _ tz
    filter_upwards [hz'] with i hi
    rw [diagonal.central_avg.r hi diagonal.avg_mem]
    exact hr i
  have tb : Tendsto (fun i => (z i).b (diagonal.avg _) (diagonal.avg _)) ↑u (𝓝 0) := by
    apply squeeze_zero_norm' _ tz
    filter_upwards [hz'] with i hi
    rw [diagonal.central_avg.b diagonal.central_avg hi,Real.norm_eq_abs]
    exact hb i
  refine ⟨w', ⟨live,fun _ ht => (h.maximal _ ht).trans sc⟩,
    tendsto_nhds_unique (hz.avg_limit _ _ _ hc) tb, ?_⟩
  apply le_antisymm _ ((live.legal _).r_pos diagonal.total_mem)
  refine le_of_forall_gt_imp_ge_of_dense fun d hd =>
    le_of_tendsto (((State.r_cont _).tendsto _).comp (hc 1)) ?_
  have hp := h.params.pos diagonal.blk
  exact (compress_limit hn hz.pivot diagonal hp tr tb 1 (by positivity)).mono fun _ hi => hi.le

namespace Pure

abbrev laneA : Lane := (0,0)

variable (h : Pure κ δ L B w) {n : ℕ}
include h

lemma flat_of_spike (a : Route) (hz : (w 1).r (a.atV (spike 0)) = 0) (x : Fin n → ℝ) :
    (w n).r (a.atV x) = 0 := by
  by_cases e : x = 0
  · simpa [e] using (h.legal _).r_smul (a.atV_mem x) (a:=0) le_rfl
  obtain ⟨p,y,rfl,hy⟩ := dot_unit_smul_exists e
  obtain ⟨C,hC,rfl⟩ := one_col hy
  rw [← h.proj hC,project_def,State.r_pull _ _ (a.atV_mem _),a.turn_atV] at hz
  rw [a.atV_smul,(h.legal _).r_smul (a.atV_mem _) (sq_nonneg _),hz,mul_zero]

lemma diag_g (g : Lane) :
    (w 1).g ((route g).atV (spike 0)) ((route g).atV (spike 0)) = 1 :=
  h.amp_eq g

lemma diag_r (g : Lane) :
    (w 1).r ((route g).atV (spike 0)) = 0 := by rw [State.r,h.w_spike,h.diag_g,sub_self]

lemma cross_eq (x : Fin n → ℝ) (z) :
    (w n).b ((route laneA).atV x) (probe 1 z) =
      template _ ((route laneA).atV x) (probe 1 z) -
      (w n).g ((route laneA).atV x) (probe 1 z) := by
  rw [State.b_eq,(h.seed n).e_eq,templateE,Form.sub_app]
  rw [Route.atV,(h.seed n).toCorrect.h_probe,cross_probe]
  rw [ite_eq_right (by decide),ite_eq_right (by decide)]
  ring

lemma cross_diag (x y : Fin n → ℝ) :
    (w n).b ((route laneA).atV x) (diagonal.atV y) =
      -(w n).g ((route laneA).atV x) (diagonal.atV y) := by
  change (w n).b _ (probe 1 (diagVec y)) = _
  rw [h.cross_eq,(template _).sym,template_diag,zero_sub]; rfl

lemma entangled (n) : Entangled (w n) (Channel.G.same w (route laneA) diagonal) where
  flatA := h.flat_of_spike _ (h.diag_r laneA)
  flatB := h.flat_of_spike diagonal (by simpa [Route.total,Route.part] using h.trace_flat)
  bAA := h.clean laneA
  bBB x y := by
    have zero : Channel.B.same w diagonal diagonal = 0 := by
      rw [Channel.same,Channel.read,Route.atV,State.b_eq,
        (h.seed 1).toCorrect.h_probe,(h.seed 1).e_eq,templateE,Form.sub_app,cross_probe]
      simp [diagonal,h.params.one]
    exact (h.toTight.eval_of_apart_zero _ _ _ h.nil x y).trans (by rw [zero,zero_mul])
  gAA := h.covariance laneA
  gAB := h.g_lane laneA diagonal
  bAB x y := (h.cross_diag x y).trans (by rw [h.g_lane])

lemma gap : δ/2 ≤ Channel.G.same w (route laneA) diagonal := by
  let s := w 1
  let x : Fin 1 → ℝ := spike 0
  let u := atSign 0 x
  let v := atSign 1 x
  let A := (route laneA).atV x
  let P := (route (1,0)).atV x
  let N := (route (1,1)).atV x
  let D := diagonal.atV x
  have gA : s.g A A = 1 := h.diag_g _
  have gP : s.g P P = 1 := h.diag_g _
  have gN : s.g N N = 1 := h.diag_g _
  have hx : x ⬝ᵥ x = 1 := by simp [x]
  have bn z : s.b A (probe 1 z) ≤ 0 :=
    (h.legal _).b_nonpos (tests_cone _) ((route laneA).atV_mem x)
      (probe_mem _ _) (h.diag_r _)
  have bp : s.b A P = 1 - s.g A P := by
    refine (h.cross_eq _ _).trans ?_
    congr 1
    change template _ (probe 0 (atSign 0 x)) (probe 1 (atSign 0 x)) = 1
    simp [hx]
  have bm : s.b A N = -1 - s.g A N := by
    refine (h.cross_eq _ _).trans ?_
    congr 1
    change template _ (probe 0 (atSign 0 x)) (probe 1 (atSign 1 x)) = -1
    simp [hx]
  have lo : s.b A P ≤ 0 := bn u
  have gp : 0 ≤ s.g (A-P) (A-P) := (h.legal _).g_pos _
  simp only [Form.sub1,Form.sub2,s.g.sym P A] at gp
  have bz : s.b A P = 0 := by linarith
  have eq : s.g (A-P) (A-P) = 0 := by
    simp only [Form.sub1,Form.sub2,s.g.sym P A]; linarith
  have gpn : s.g A N = s.g P N := by
    have q := Form.sq_le (f:=s.g) (h.legal _).g_pos (A-P) N
    rw [eq,Form.sub1,zero_mul] at q
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm q (sq_nonneg _)))
  have gap : δ ≤ s.g (P+N) (P+N) := by
    have hh : δ ≤ anomaly L s P N := (h.seed _).gap x hx
    have rP : s.r P = 0 := h.diag_r _
    have rN : s.r N = 0 := h.diag_r _
    rw [anomaly,rP,rN] at hh
    rw [State.r,gP,sub_eq_zero] at rP
    rw [State.r,gN,sub_eq_zero] at rN
    rw [rP,rN] at hh
    linarith
  have span (t : ℝ) : s.b A N + 2*t*s.b A (mix 1 u v) ≤ 0 := by
    have := bn (t • u + v)
    rw [probe_add,probe_smul,mix_smul1,Form.add2,Form.add2,Form.smul2,
      Form.smul2,Form.smul2] at this
    change t^2*s.b A P + s.b A N + _ ≤ 0 at this
    rw [bz] at this; linarith
  have z : s.b A (mix 1 u v) = 0 := by
    by_contra ne
    have := span ((1 - s.b A N)/s.b A (mix 1 u v)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),div_mul_cancel₀ _ ne] at this
    linarith
  have db : s.b A D = s.b A N := by
    have ed : D = P+N + (2:ℝ) • mix 1 u v := by
      change probe 1 (diagVec x) = _
      rw [diagVec_eq,probe_add]; rfl
    rw [ed,Form.add2,Form.add2,Form.smul2,z,bz]
    ring
  rw [Form.add1,Form.add2,Form.add2,s.g.sym N P] at gap
  change δ/2 ≤ s.g A D
  have : s.b A D = -s.g A D := h.cross_diag ..
  linarith

end Pure

theorem ExtractionAPI.proved : ExtractionAPI where
  extract hp _ _ _ hn _ hS m := by
    obtain ⟨_,h⟩ := launch hp hn hS
    obtain ⟨w,h⟩ := h.purify
    rw [←permanent_eq]
    exact ⟨w m, h.mem m, h.legal m, h.seed m, _, h.gap, h.entangled m⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
