module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.GraphOp.ComparisonForGraphEquations

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Parametrix

/-! # Spectral propagation

Use the spectral solver to construct a proxy for the graph equations;
compare to obtain `bands`.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.MaximumPrinciple OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.VortexLayer.GraphOp

open Set Filter Spec
open scoped Topology ContDiff FastNormed FastVector Principal.Fast

open Principal Graph

/-! ## Samples from low-band states -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma twice {f : R3 → X} (hf : ContDiff ℝ ∞ f) (d : ℝ) (x : R3) :
    fderivD d (fderivD d f) x =
      ((((fderiv ℝ (fderiv ℝ f) x).comp (vertScale d)).flip).comp (vertScale d)).flip := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  let L := (ContinuousLinearMap.compL ℝ R3 R3 X).flip (vertScale d)
  change (fderiv ℝ (L ∘ fderiv ℝ f) x).comp _ = _
  rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

lemma sample_join {f : R3 → GS} (hf : ContDiff ℝ ∞ f) (r d : ℝ) (x : R3) :
    sample r d f x = (r, fderivD d f x, fderivD d (fderivD d f) x) := by
  rw [twice hf]
  rfl

variable {p : GraphOp} {w : Weight} {q : ℕ} {t A r : ℝ}

/-- Smooth, low band. -/
structure Band (w : Weight) (f : R3 → X) : Prop where
  smooth : ContDiff ℝ ∞ f
  low : Low w f

variable {f g : R3 → X}

lemma Band.diff (hf : Band w f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by decide)

lemma Band.sub (hf : Band w f) (hg : Band w g) (s : ℝ) :
    Band w (fun x => s • (f x - g x)) :=
  ⟨contDiff_const.smul (hf.smooth.sub hg.smooth), (hf.low.sub hg.low).smul s⟩

lemma Band.deriv (hf : Band w f) (d : ℝ) : Band w (fderivD d f) :=
  ⟨contDiff_fderivD hf.smooth (by simp) d, hf.low.fderivD hf.diff d⟩

lemma Band.bound_deriv (hf : Band w f)
    (h : (Vert w (p.vl t) q).Bounds f A) {k : ℕ} (hk : k ≤ q)
    (hk' : p.vis = true → k < q) :
    (Vert w (p.vl t) k).Bounds (fderivD (p.sig t) f) (9 * w.size * A) := by
  unfold sig Frame.σ
  split
  · next hv =>
    rw [show p.d t = p.vl t by simp [vl, Frame.vert, hv]]
    exact (h.vert_le (hk' hv)).fderivD hf.low hf.diff
  · exact (h.vert_le hk).fderivD_zero hf.low hf.diff

abbrev vFull (p : GraphOp) (w : Weight) (q : ℕ) (t : ℝ) : Gauge R3 :=
  Vert w (p.vl t) q

abbrev vLoss (p : GraphOp) (w : Weight) (q : ℕ) (t : ℝ) : Gauge R3 :=
  Vert w (p.vl t) (Solver.rhsOrder q p.vis)

def sampleCost (w : Weight) (A : ℝ) :=
  1 + (9 * w.size * A + 9 * w.size * (9 * w.size * A))

lemma Band.sample_bounds {f : R3 → GS} (hf : Band w f)
    (h : (p.vFull w q t).Bounds f A) (hq : 3 ≤ q) (hr : |r| ≤ 1) :
    (p.vLoss w q t).Bounds (sample r (p.sig t) f) (sampleCost w A) := by
  let k := if p.vis then q - 1 else q
  have hk : k ≤ q := by unfold k; split <;> omega
  have hl : Solver.rhsOrder q p.vis ≤ k := by unfold k Solver.rhsOrder; split <;> omega
  have h₁ := hf.bound_deriv h hk (by intro hv; simp only [k, ite_eq_left hv]; omega)
  have h₂ := (hf.deriv _).bound_deriv h₁ hl (by
    intro hv
    simp only [k, Solver.rhsOrder, ite_eq_left hv]; omega)
  rw [funext (sample_join hf.smooth r (p.sig t))]
  exact (((p.vLoss w q t).const r).mono hr).prod ((h₁.vert_le hl).prod h₂)

lemma Band.two (hf : Band w f) (x : R3) : ContDiffAt ℝ 2 f x :=
  (hf.smooth.of_le (by decide)).contDiffAt

variable {s a : ℝ}

lemma sample_pair {f : Bool × R3 → GS} (hf : ∀ i, Band w (fun x => f (i, x)))
    (h : ((p.vFull w q t).pair s).Bounds f A) (hq : 3 ≤ q) (hr : |r| ≤ 1) :
    ((p.vLoss w q t).pair s).Bounds
      (fun x => sample r (p.sig t) (fun y => f (x.1, y)) x.2) (sampleCost w A) :=
  Gauge.pair_iff.mpr ⟨fun i => (hf i).sample_bounds (h.face i) hq hr,
    (((hf true).sub (hf false) s).sample_bounds h.delta hq
      (by simp : |(0 : ℝ)| ≤ 1)).congr fun x =>
        sample_secant ((hf true).two x) ((hf false).two x) s r _⟩

abbrev testLoss (p : GraphOp) (w : Weight) (q : ℕ) (t a : ℝ) : Gauge Twice :=
  p.test w (Solver.rhsOrder q p.vis) t a

lemma sample_pp {f : Twice → GS} (hf : ∀ i j, Band w (fun x => f (i, j, x)))
    (h : (p.test w q t a).Bounds f A) (hq : 3 ≤ q) :
    (p.testLoss w q t a).Bounds
      (fun (i, j, x) => sample 1 (p.sig t) (fun y => f (i, j, y)) x) (sampleCost w A) := by
  refine Gauge.pair_iff.mpr ⟨fun i => ?_, ?_⟩
  · exact sample_pair (f := fun x => f (i, x)) (hf i) (h.face i) hq (by simp)
  · have h' := sample_pair (f := fun x => a • (f (true, x) - f (false, x)))
      (fun j => (hf true j).sub (hf false j) a) h.delta hq (by simp : |(0 : ℝ)| ≤ 1)
    exact h'.congr fun x =>
      sample_secant ((hf true x.1).two x.2) ((hf false x.1).two x.2) a 1 _

lemma order_le : Solver.rhsOrder q p.vis ≤ q := by
  unfold Solver.rhsOrder; split <;> omega

lemma test_le_loss {f : Twice → X} (h : (p.test w q t a).Bounds f A) :
    (p.testLoss w q t a).Bounds f A := by
  have hq : Solver.rhsOrder q p.vis ≤ q := order_le
  exact Gauge.pair_iff.mpr
    ⟨fun i => Gauge.pair_iff.mpr ⟨fun j => ((h.face i).face j).vert_le hq,
      (h.face i).delta.vert_le hq⟩,
      Gauge.pair_iff.mpr ⟨fun j => (h.delta.face j).vert_le hq, h.delta.delta.vert_le hq⟩⟩

end

/-! ## Solver hypotheses -/

def source (p : GraphOp) (t : ℝ) (b : Bool) (f : R3 → GS) (x : R3) : GS :=
  p.defect t b f x (sample 1 (p.sig t) f x)

def problem (p : GraphOp) (K M : ℝ) (w : Weight) (q : ℕ) (initial : Solver.State) :
    Solver.Problem q p.vis where
  d t := p.vl (p.clamp t)
  a t := p.diffusivity (p.clamp t)
  D := p.damp
  damp := p.fund
  t₀ := p.t₀
  t₁ := p.t₁
  init := initial
  source t f j := p.source t j.1 (fun y => f (j.1, y)) j.2
  w := w
  factor := p.s
  K := K ^ 20
  M := M
  A := M ^ 2

variable {p : GraphOp} {G K M E : ℝ}
variable {w : Weight} {q : ℕ} {s t : ℝ} {F : Solver.State}

lemma gauge_on (ht : t ∈ p.I) (n : ℕ) :
    (p.problem K M w q F).gauge n t = (p.vFull w n t).pair p.s := by
  change (p.vFull w n (p.clamp t)).pair p.s = _
  rw [clamp_eq ht]

lemma right_of_cont {X : Type} [TopologicalSpace X] {f : ℝ → X}
    (ht : t ∈ Ico p.t₀ p.t₁) (hc : ContinuousOn f p.I) :
    ContinuousWithinAt f (Ici t) t :=
  (hc _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (nhds_right ht)

namespace Prep
variable (h : p.Prep G K M E)
include h

lemma d_cont : ContinuousOn p.d p.I :=
  (continuousOn_const.mul (h.R_cont.pow 2)).inv₀ fun _ ht =>
    mul_ne_zero (h.scales _ ht).V_pos.ne' (pow_ne_zero _ (h.R_pos ht).ne')

lemma vl_cont : ContinuousOn p.vl p.I := by
  unfold vl Frame.vert
  split
  · exact h.d_cont
  · exact continuousOn_const

lemma sig_cont : ContinuousOn p.sig p.I := by
  unfold sig Frame.σ
  split
  · exact h.d_cont
  · exact continuousOn_const

lemma vl_range (ht : t ∈ p.I) : p.vl t ∈ Icc (Real.exp (-E)) 1 := by
  have sc := h.scales _ ht
  unfold vl Frame.vert Frame.d
  split <;> constructor <;> pay [h.V_exp, sc.V_one, sc.R_one, sc.R_le]

lemma vl_ratio (hs : s ∈ p.I) (ht : t ∈ p.I) (close : |s - t| ≤ (K ^ 20)⁻¹) :
    p.vl t ≤ K ^ 20 * p.vl s := by
  have hr := h.ratio _ hs _ ht (close.trans (by pay [h.cheapG]))
  unfold vl Frame.vert Frame.d
  split <;> pay [hr, h.cheapG, h.R_pos ht, h.R_pos hs, (h.scales _ ht).V_pos]

lemma act_cont (ht : t ∈ Ico p.t₀ p.t₁)
    {c : ℝ → Principal} (hc : ContinuousWithinAt c (Ici t) t)
    {f : ℝ → R3 → GS} (hf : SpatialContDiffOn ∞ f (p.I ×ˢ univ)) (x : R3) :
    ContinuousWithinAt (fun s => (c s).act (p.sig s) (f s) x) (Ici t) t := by
  have hd := hf.fderiv (l := ∞) (by simp)
  have hd' := hd.fderiv (l := ∞) (by simp)
  have h1 := right_of_cont ht (cont_time hd x)
  have h2 := right_of_cont ht (cont_time hd' x)
  have hv := right_of_cont ht (continuous_vertScale.comp_continuousOn h.sig_cont)
  unfold act zeroth drift dir Principal.cross
  refine (hc.fst.add (h1.clm_apply (hv.clm_apply hc.snd.fst))).add ?_
  apply tendsto_finsetSum
  intro i _
  have hi := continuousWithinAt_pi.mp hc.snd.snd i
  have hvi := hv.clm_apply hi.fst
  exact ((h2.clm_apply hvi).clm_apply hvi).add (hi.snd.clm_apply (h1.clm_apply hvi))

end Prep

namespace Good
variable (h : p.Good G K M w q)
include h

lemma admissible : (p.problem K M w q F).Admissible where
  d_cont := h.cont_clamp h.vl_cont
  d_range t := h.vl_range (h.clamp_mem t)
  d_local t s close := h.vl_ratio (h.clamp_mem s) (h.clamp_mem t)
    ((p.clamp_lip s t).trans close)
  a_smooth := h.diffusivity_cx.param p.clamp (p.clamp_cont.comp continuous_fst).continuousOn
    fun _ _ => ⟨h.clamp_mem _, trivial⟩
  elliptic hv t := h.elliptic hv (h.clamp_mem t)
  slow s t le z :=
    h.diffusivity_slow (h.clamp_mem s) (h.clamp_mem t) (p.clamp_mono le) z _
  zero hv t := funext (diffusivity_zero hv _)
  fixed hv t s := by simp [problem, vl, Frame.vert, hv]

lemma damping : (p.problem K M w q F).Damping where
  pos_cont := h.pos_cont
  neg_cont := h.neg_cont
  same := h.fund_same
  deriv _ := h.pos_deriv
  contract _ _ := h.fund_contract

lemma sampleCost_bound :
    sampleCost w (M ^ 2) ≤ M ^ 3 := by
  unfold sampleCost
  pay [h.size, w.one_le_size, h.cheap]

lemma source_small
    (fee_le : fee q ≤ M) (hq : 3 ≤ q) (ht : t ∈ p.I)
    {a : ℝ} {f : Graph.Twice → GS}
    (hf : ∀ i j, Band w (fun x => f (i, j, x)))
    (hb : (p.test w q t a).Bounds f (M ^ 2)) :
    (p.testLoss w q t a).Bounds
      (fun z => p.source t z.2.1 (fun y => f (z.1, z.2.1, y)) z.2.2)
      (M ^ 2 / M) := by
  have hd := test_le_loss (h.defect_test ht fee_le h.small (f := f)
    (fun i j => (hf i j).smooth.continuous) hb)
  have hs := (sample_pp hf hb hq).mono (h.sampleCost_bound)
  have hl : (p.testLoss w q t a).loss ≤ M := (loss_le order_le).trans fee_le
  exact (hd.clm_apply hs).mono (by pay [h.cheap, hl])

lemma source_cont {f : ℝ → R3 → GS}
    (hf : SpatialContDiffOn ∞ f (p.I ×ˢ univ)) (hb : ∀ t ∈ p.I, ∀ x, ‖f t x‖ ≤ M ^ 2)
    (ht : t ∈ Ico p.t₀ p.t₁) (b : Bool) (x : R3) :
    ContinuousWithinAt (fun s => p.source s b (f s) x) (Ici t) t := by
  simp only [source, defect_sample]
  exact (h.act_cont ht (h.cont f hf.continuousOn hb t ht b x) hf x).sub
    (h.act_cont ht (right_of_cont ht (h.lead_cont x)) hf x)

lemma good
    (fee_le : fee q ≤ M) (hq : 3 ≤ q)
    (hF : ((p.vFull w q p.t₀).pair p.s).Bounds F M) :
    (p.problem K M w q F).Good where
  toAdmissible := h.admissible
  toDamping := h.damping
  order := hq
  two_K := show 2 ≤ K ^ 20 by pay [h.K10]
  M_pos := h.M_pos
  time := h.time
  duration := (h.duration _ h.right _ h.left).trans (show G ≤ K ^ 20 by pay [h.cheapG])
  amp := pow_pos h.M_pos 2
  size := h.size.trans (show K ≤ K ^ 20 by pay [h.K10])
  cap := h.E_le.trans (show K ≤ K ^ 20 by pay [h.K10])
  log := (show M ≤ Real.exp w.cap by pay [h.cheapE]).trans
    (Real.exp_le_exp.mpr (show w.cap ≤ K ^ 20 by pay [h.cheapE]))
  initial := by
    change ((p.problem K M w q F).gauge q p.t₀).Bounds ..
    rw [gauge_on h.left]
    exact hF.mono (show M ≤ M ^ 2 / M by pay [h.M_pos])
  cont {u} hu t ht z := h.source_cont (hu.smooth z.1)
    (fun s hs x => (hu.bounds s hs).norm_le (z.1, x)) ht z.1 z.2
  small t ht a f hs hl := by
    change t ∈ p.I at ht
    rw [gauge_on ht, gauge_on ht]
    intro hb
    exact h.source_small fee_le hq ht (f := Function.uncurry f)
      (fun i j => ⟨hs i j, hl i j⟩) hb

lemma sample_spectral (hq : 3 ≤ q)
    {v : States} (hv : p.Spectral w q v (M ^ 2)) (ht : t ∈ p.I) (b : Bool) (x : R3) :
    ‖sample 1 (p.sig t) (v t b) x‖ ≤ M ^ 3 := by
  have hf : Band w (v t b) := ⟨(hv.smooth b).contDiff ht, hv.low t ht b⟩
  exact ((hf.sample_bounds ((hv.bounds t ht).face b) hq (by simp)).norm_le x).trans
    h.sampleCost_bound

end Good

/-! ## From global proxy to local propagation -/

lemma rhs_on (ht : t ∈ p.I) (v : Solver.State) (b : Bool) (x : R3) :
    (p.problem K M w q F).linear t v (b, x) + (p.problem K M w q F).source t v (b, x) =
    p.rhs t b (fun y => v (b, y)) x := by
  rw [split_rhs]
  simp only [Solver.Problem.linear, problem, clamp_eq ht]
  rfl

def eps (M E : ℝ) := M ^ 2 * Real.exp (-E / 2)

structure Proxy (p : GraphOp) (w : Weight) (q : ℕ) (F : Solver.State)
    (v : States) (M : ℝ) : Prop extends p.Spectral w q v (M ^ 2) where
  actual (r : ℝ) : p.Actual v r (M ^ 2) (eps M w.cap)
  initial (b : Bool) (x : R3) : ‖v p.t₀ b x - F (b, x)‖ ≤ eps M w.cap

lemma proxy_of_approx {u : Solver.Path} (hu : (p.problem K M w q F).Approx u) :
    p.Proxy w q F (fun t b x => u t (b, x)) M where
  smooth := hu.smooth
  low := hu.low
  bounds t ht := by
    have hb := hu.bounds t ht
    rw [gauge_on ht] at hb
    exact hb
  actual _ := {
    smooth b := ((hu.smooth b).of_le (by decide)).mono fun _ hz => ⟨hz.1, trivial⟩
    bound t ht b x _ := (hu.bounds t ht).norm_le (b, x)
    deriv t ht b x _ := by
      obtain ⟨e, he, hd⟩ := hu.deriv t ht
      refine ⟨e (b, x), he.norm_le (b, x), ?_⟩
      rw [← rhs_on (K := K) (M := M) (w := w) (q := q) (F := F) (Ico_subset_Icc_self ht)]
      exact hd (b, x)
  }
  initial b x := hu.initial.norm_le (b, x)

/-- Spectral propagation. Approximate a given solution pair by a global,
spectrally controlled pair (including the magnified secant). Accuracy is
local, on values for each member separately. -/
public theorem bands (q : ℕ) (hq : 3 ≤ q) :
    ∃ C : ℕ, 512 ≤ C ∧ ∀ {G K M r : ℝ} {p : GraphOp} {w : Weight},
    p.Good G K M w q → K ^ C ≤ M →
    ∀ {u : States}, p.Actual u r M (Real.exp (-w.cap / 2)) →
    ∀ v₀ : Bool → R3 → GS,
    ((Vert w (p.vert p.vis p.t₀) q).pair p.s).Bounds (Function.uncurry v₀) M →
    (∀ b, ∀ x ∈ p.win r, ‖u p.t₀ b x - v₀ b x‖ ≤ Real.exp (-w.cap / 2)) →
    ∃ v, p.Spectral w q v (M ^ 2) ∧
      ∀ t ∈ p.I, ∀ b, ∀ x ∈ p.win (r - 0.5), ‖u t b x - v t b x‖ ≤ Real.exp (-w.cap / 4) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (fee q) (by norm_num : (1 : ℝ) < 2)
  choose m hm using Solver.approx q
  let C := max (max 512 k) (max (20 * m true) (20 * m false))
  refine ⟨C, by unfold C; omega, ?_⟩
  intro G K M r p w h gap u hu v₀ hv₀ hi
  have sep {i : ℕ} (hi : i ≤ C) : K ^ i ≤ M :=
    (pow_le_pow_right₀ (by pay [h.K10]) hi).trans gap
  have fee_le : fee q ≤ M :=
    hk.le.trans ((pow_le_pow_left₀ (by norm_num) (by pay [h.K10]) k).trans
      (sep (by unfold C; omega)))
  have gap' : (K ^ 20) ^ (m p.vis) ≤ M := by
    rw [← pow_mul]
    exact sep (by cases p.vis <;> unfold C <;> omega)
  obtain ⟨z, hz⟩ := hm p.vis _ gap' (h.good fee_le hq hv₀)
  let v t b x := z t (b, x)
  have hv : p.Proxy w q (Function.uncurry v₀) v M := proxy_of_approx hz
  refine ⟨v, hv.toSpectral, ?_⟩
  let δ := 2 * eps M w.cap
  have e : Real.exp (-w.cap / 2) ≤ eps M w.cap := by unfold eps; pay [h.cheap]
  have e' : eps M w.cap ≤ δ := by unfold δ; pay [e]
  have init x (hx : x ∈ p.win r) b : ‖u p.t₀ b x - v p.t₀ b x‖ ≤ δ := by
    rw [← sub_sub_sub_cancel_right (u p.t₀ b x) (v p.t₀ b x) (v₀ b x)]
    rw [show δ = _ from two_mul (eps M w.cap)]
    exact (norm_sub_le ..).trans
      (add_le_add ((hi b x hx).trans e) (hv.initial b x))
  intro t ht b x hx
  exact (h.base (hu.mono (by pay [h.cheap]) (e.trans e'))
    ((hv.actual r).mono le_rfl e')
    (fun _ ht x _ b => h.sample_spectral hq hv.toSpectral ht b x)
    init ht (win_mono (by linarith) hx) b).trans
      (by unfold Parabolic.level δ eps; pay [h.cheapE])

end VorticityPreparation.VortexLayer.GraphOp

end

end OAI.MathematicalPhysics.NavierStokes
