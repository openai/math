module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.BasicEstimates
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Applying local propagation: setup

This file verifies the common hypotheses for the local theorems:
scale separations, far-field input bounds, and actual physical equations.
Throughout, `N` will be a soft budget, `M` the (possibly larger) margin
parameter from `Graph`.

## Scale hypotheses

We use unit-size patches (including in longitude).
We work with the reference chart geometry over a time interval. There are two
choices of frame. Either can describe the Euler evolution (the choice matching
the viscous one is useful when applying the comparison theorem).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer.Bridge

open Set
open scoped FastVector

/-- Inverse length budget for smooth far-field coefficients in unit frame variables. -/
def Z (p : Param) := p.G ^ (5000 : ℝ)

/-- Parameters for `Graph`. -/
def setup (p : Param) (s : Schedule) (e : Fluid) (y : R3) (M a b : ℝ) : Graph.Setup where
  toFrame := p.frame s e
  w := y
  B := 1
  t₀ := a
  t₁ := b
  G := p.geom
  M := M
  E := p.cap
  Z := Z p
  ρ := p.ρ
  s := p.factor

/-- A patch, margin and time interval appropriate to the fluid, given
a soft budget `N`. -/
structure Region (p : Param) (N : ℝ) (f : Fluid) (y : R3) (M a b : ℝ) : Prop where
  center : y ∈ p.strip 8
  time : a ≤ b
  sub : Icc a b ⊆ p.I f
  margin : N ≤ M
  cost {t : ℝ} (ht : t ∈ Icc a b) : M ≤ p.R t ^ (1e-6 : ℝ)

/-- Geometry requirements for a constant from a propagation theorem. -/
structure Budget (p : Param) (C : ℕ) : Prop where
  huge : C ≤ p.G
  sep : Z p ^ C ≤ p.κ ^ (0.985 : ℝ)

section

variable {p : Param} {s : Schedule} {f e : Fluid} {M a b N t : ℝ} {y : R3}

lemma Region.sub' (r : Region p N f y M a b) : Icc a b ⊆ Icc 0 1 :=
  r.sub.trans (p.I_subset _)

lemma Region.range (r : Region p N f y M a b) (ht : t ∈ Icc a b) :
    N ≤ M ∧ M ≤ p.R t ^ (1e-6 : ℝ) ∧
    p.Rf ≤ p.R t ∧ p.R t ≤ p.V ^ (0.68 : ℝ) :=
  ⟨r.margin, r.cost ht, p.rangeI (r.sub ht)⟩

@[scoped trop_rule]
lemma Z_eq : Z p = p.G ^ (5000 : ℝ) := rfl

@[scoped trop_rule]
lemma ρ_eq : p.ρ = p.G ^ (-2000 : ℝ) := rfl

lemma depth (hs : s.Good p) (e : Fluid) : (p.frame s e).R = p.R := hs.depth

lemma frame_m (hs : s.Good p) (e : Fluid) (t : ℝ) :
    (p.frame s e).m t = (p.R t ^ 3)⁻¹ := by
  rw [← depth hs e]
  rfl

lemma frame_c (hs : s.Good p) (e : Fluid) (t : ℝ) :
    (p.frame s e).c t = p.R t ^ (0.05 : ℝ) := by
  rw [← depth hs e]
  rfl

lemma frame_d (hs : s.Good p) (t : ℝ) :
    (p.frame s .visc).d t = p.d .visc t := by
  rw [Frame.d, depth hs]
  rfl

lemma frame_vert (hs : s.Good p) (e : Fluid) (t : ℝ) :
    (p.frame s e).vert e.vis t = p.d e t := by
  cases e
  · exact (Real.rpow_neg p.V_pos.le (0.5:ℝ)).symm
  · exact frame_d hs t

variable [rich : Rich p N]
include rich

/-- A strip can accommodate fixed-radius boxes result-wise after sacrificing
one unit in `√κ` widths. -/
lemma strip {r u v : ℝ} (hy : y ∈ p.strip u) (hr : r ≤ 8) (hu : u + 1 ≤ v) :
    box y 1 r ⊆ p.strip v := by
  intro x hx
  have hx' : x - y ∈ p.strip 1 :=
    (hor_le_of_mem_box hx).trans (hr.trans (by pay []))
  rw [← add_sub_cancel y x]
  exact p.strip_mono hu (p.strip_add hy hx')

lemma Region.strip (r : Region p N f y M a b) {d : ℝ} (hd : d ≤ 8) :
    box y 1 d ⊆ p.strip 10 :=
  Bridge.strip r.center hd (by norm_num)

lemma Region.dom (r : Region p N f y M a b) (hs : s.Good p) :
    box y 1 8 ⊆ s.c.dom :=
  (r.strip le_rfl).trans (hs.strip_subset_dom (by norm_num))

namespace Region

variable (r : Region p N f y M a b) (hs : s.Good p) (he : e = .euler → f = .euler)
include r

private lemma V_bounds (s : Schedule) (he : e = .euler → f = .euler)
    (ht : t ∈ Icc a b) :
    1 ≤ (p.frame s e).V ∧ p.R t ≤ (p.frame s e).V ^ (0.68 : ℝ) := by
  cases e with
  | visc =>
    exact ⟨le_trans (by norm_num) p.two_V, p.R_Vi (r.sub' ht).1⟩
  | euler =>
    obtain rfl := he rfl
    change 1 ≤ p.V ^ (0.5 : ℝ) ∧ _ ≤ (p.V ^ (0.5 : ℝ)) ^ _
    constructor
    · pay []
    · pay [p.R_S (r.sub ht).1]

include hs he in
private lemma scales (ht : t ∈ Icc a b) : FrameScales (p.frame s e) t M := by
  have vk : (p.frame s e).k t = (p.R t ^ 3)⁻¹ := frame_m hs e t
  have vb : (p.frame s e).b t = (p.R t)⁻¹ := by rw [← depth hs e]; rfl
  have vr := r.range ht
  have vv := r.V_bounds s he ht
  constructor
  · pay [vr]
  · exact vv.1
  all_goals
    try intro
    simp only [Frame.unit, depth hs, frame_m hs, frame_c hs, vk, vb]
    pay [vr, vv]

omit r in
private lemma ratio {u : ℝ} (h : |t - u| ≤ p.geom⁻¹) :
    p.R t ≤ p.geom * p.R u := by
  have hh : p.gamma * (u - t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (abs_le.mp (abs_sub_comm t u ▸ h)).2 p.gamma_pos.le).trans
      (by pay [])
  calc
    p.R t = Real.exp (p.gamma * (u - t)) * p.R u := by
      unfold Param.R
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hh).trans (Real.exp_one_lt_three.le.trans (by pay []))) (by positivity)

include hs he

private lemma window :
    WinBounds (setup p s e y M a b).toWindow (Icc a b) p.geom M := by
  refine ⟨hs.chart.of_subset r.sub', fun _ => r.scales hs he, ?_, r.dom hs, ?_, ?_,
    fun _ _ _ => p.gamma_pos.le, ?_, ?_⟩
  · intro t ht
    change (s.c.R t ^ 3)⁻¹ ≤ 1
    rw [hs.depth]
    pay [r.range ht]
  · intro t _ u _ h
    change s.c.R _ ≤ _ * s.c.R _
    rw [hs.depth]
    exact ratio h
  · intro _
    change AntitoneOn s.c.R _
    rw [hs.depth]
    exact p.strictAnti_R.antitone.antitoneOn _
  · intro _ t _
    change HasDerivWithinAt s.c.R (-p.gamma * s.c.R t) _ _
    rw [hs.depth]
    exact (p.hasDerivAt_R t).hasDerivWithinAt
  · exact fun _ ht _ hu =>
      (sub_le_self _ (r.sub' hu).1).trans ((r.sub' ht).2.trans (by pay []))

lemma ok {C : ℕ} (hc : Budget p C) : (setup p s e y M a b).OK C := by
  have hV : Real.log (p.frame s e).V ≤ Real.log p.V := by
    cases e with
    | visc => exact le_rfl
    | euler =>
      change Real.log (p.V ^ (0.5 : ℝ)) ≤ _
      exact Real.log_le_log (by positivity) (by pay [])
  constructor
  · exact r.window hs he
  · exact r.time
  all_goals dsimp only [setup]
  · constructor <;> pay []
  · exact hV.trans (by pay [])
  · pay []
  · pay []
  · pay []
  · pay [hc.huge]
  · pay [hc.sep, r.margin, p.cash]
  · rw [abs_of_pos p.factor_pos]
    pay [p.eps_cap]

omit he in
lemma euler (ht : t ∈ Icc a b) :
    EulerScales (p.frame s f) f.vis t M := by
  cases f with
  | visc => intro h; cases h
  | euler =>
    intro _
    refine ⟨rfl, ?_⟩
    rw [depth hs]
    change _ ≤ p.V ^ (0.5 : ℝ)
    pay [r.range ht, p.R_S (r.sub ht).1]

end Region

end

/-!
## Far velocity input

The physical estimates alone (including the impulse gauge for the secant)
bound the far velocity as external data in the local graph analysis.
In particular the *magnified difference* also has good Gevrey bounds.

This works at a very small near cutoff length `ρ/R`; impulse instead
of vorticity size is useful because it controls also the contribution
from much larger radii.
-/

abbrev radius (p : Param) (t : ℝ) := p.ρ / p.R t

abbrev field (l : Line) (f : Fluid) (t : ℝ) (i : Bool) :=
  Split.far l.s.L (radius l.p) ((l.pair i).ω f) (l.pair i).inc t

def input (l : Line) (f : Fluid) : Graph.Input where
  root _ _ := if f.vis then 1 else 0
  far t i x := (l.frame .visc).beta t x (field l f t i)

/-- Gathering hypotheses: good initial data and environment,
physical estimates, and geometric constants within budget. -/
structure Provision (l : Line) (h : ℕ) (σ N : ℝ) : Prop where
  hh : 12 ≤ h
  hσ : 2 ≤ σ
  ok : ∃ K, l.OK h σ K
  regular : l.Regular h N
  far_cost : TailBS.C ≤ l.p.G
  gev_cost : 2 ^ σ ≤ l.p.G

private lemma near_pos (p : Param) (t : ℝ) : 0 < p.ρ / p.R t := by
  unfold Param.ρ
  positivity

namespace Provision

variable {l : Line} {h : ℕ} {f : Fluid} {σ N a b M t : ℝ} {y : R3} (d : Provision l h σ N)
include d

lemma schedule : l.s.Good l.p :=
  d.ok.choose_spec.schedule

variable [Rich l.p N]

lemma forcing (i : Bool) : (l.pair i).Forcing h σ :=
  d.ok.choose_spec.force_pair d.hσ i

private lemma valid (i) (f) :
    Split.Valid l.s.L (radius l.p) ((l.pair i).ω f) (l.pair i).inc (l.p.I f) where
  pos := d.schedule.L_pos
  radius t _ := near_pos l.p t
  continuousOn :=
    (continuous_const.div l.p.continuous_R (fun t => (l.p.R_pos t).ne')).continuousOn
  vort := (d.regular.pair i f).ω_reg.toSpatialContDiffOn.of_le (by norm_cast; omega)
  inc := (((d.forcing i).inc_reg.mono
    (l.p.I_subset f)).cxPer d.schedule.L_pos).toSpatialContDiffOn.of_le
    (by norm_cast; unfold din; omega)

variable [KernelTheory]

private lemma sum_jet (ht : t ∈ Icc 0 1) {m w v : R3 → R3}
    (hm : ContDiff ℝ 1 m) (hc : curl m = w)
    (hb : ∀ x, ‖m x‖ ≤ N / l.p.R t ^ 2)
    {k : ℕ} (hv : JetBoundOn k σ l.p.P⁻¹ v l.s.workspace
      (4 * l.p.P * l.p.R t ^ (-1.3 : ℝ))) :
    JetBoundOn k σ (l.p.G ^ (-3000 : ℝ) / l.p.R t)
      (v + (biotSavart l.s.L w - biotSavart (l.p.ρ / l.p.R t) w)) l.s.workspace
      (l.p.R t ^ (-1.28 : ℝ)) := by
  have hr := l.p.range ht
  have hL : 1 ≤ l.s.L := by linarith [d.schedule.room, d.schedule.r_one]
  have hn := near_pos l.p t
  have hL' : l.p.ρ / l.p.R t ≤ l.s.L := by pay [hr, hL]
  have hg : Real.log (l.s.L / (l.p.ρ / l.p.R t)) ≤ Real.log l.p.V :=
    Real.log_le_log (by positivity) (by pay [hL, d.schedule.cost, hr])
  intro x hx
  subst w
  have j := TailBS.jetNorm (x := x) hn hL' hm (fun y _ => hb y) k
  refine (((hv x hx).shrink ?_).add (j.mono le_rfl d.hσ ?_)).weaken ?_
  all_goals pay [hr, hg, TailBS.one_le, d.far_cost]

omit [KernelTheory] in
private lemma transfer {v : R3 → R3} {x k A} (ht : t ∈ Icc 0 1) (hx : x ∈ l.s.c.dom)
    (hv : JetBoundAt (k+1) σ (l.p.G ^ (-3000 : ℝ) / l.p.R t) v (l.s.c.F t x) A) :
    JetBoundAt k σ (Z l.p)⁻¹
      (fun y => (l.frame .visc).beta t (x + vertScale ((l.s.c.R t ^ 3)⁻¹) y) v)
      0 (Z l.p * l.p.R t * A) := by
  have hr := l.p.range ht
  refine (((l.p.frame l.s .visc).beta_jet d.schedule.chart d.hσ ht hx
    (by positivity) (by pay [hr]) hv).shrink ?_).weaken ?_
  · rw [depth d.schedule]
    pay [hr, d.gev_cost, show (0 : ℝ) < 2 ^ σ by positivity]
  · have vb : (l.p.frame l.s .visc).b t = (l.p.R t)⁻¹ := by
      rw [← depth d.schedule .visc]; rfl
    have vk : (l.p.frame l.s .visc).k t = (l.p.R t ^ 3)⁻¹ := frame_m d.schedule .visc t
    rw [vk, vb, depth d.schedule]
    pay [hr, hv.nonneg, d.gev_cost, show (0 : ℝ) < 2 ^ σ by positivity]

private lemma of_sum (r : Region l.p N f y M a b) (ht : t ∈ Icc a b)
    (e : Fluid) {m w v : R3 → R3}
    (hm : ContDiff ℝ 1 m) (hc : curl m = w)
    (hb : ∀ x, ‖m x‖ ≤ N / l.p.R t ^ 2)
    (hv : ∀ k : ℕ, JetBoundOn k σ l.p.P⁻¹ v l.s.workspace
      (4 * l.p.P * l.p.R t ^ (-1.3 : ℝ))) :
    (setup l.p l.s e y M a b).FarJet σ t
      (fun x => (l.frame .visc).beta t x
        (v + (biotSavart l.s.L w - biotSavart (l.p.ρ / l.p.R t) w))) := by
  intro x hx k
  have hx' := r.dom d.schedule hx
  have him : l.s.c.F t x ∈ l.s.workspace := by
    rw [Schedule.workspace, Metric.mem_ball, dist_zero_right]
    exact (d.schedule.image t (r.sub' ht) x hx').trans_lt (sub_lt_self _ zero_lt_one)
  dsimp only [setup]
  rw [frame_c d.schedule]
  exact (d.transfer (r.sub' ht) hx' (d.sum_jet (r.sub' ht) hm hc hb (hv _) _ him)).weaken
    (by pay [r.range ht])

lemma far_diff (ht : t ∈ l.p.I .euler) {x : R3} (hx : x ∈ l.p.strip 10) (i : Bool) :
    (let y := (l.frame .visc).flat t x (l.states .euler t i x)
     (input l .visc).far t i y - (input l .euler).far t i y) = l.farDiff t x i := by
  have ht' : t ∈ l.p.I .visc := l.p.I_subset _ ht
  have hr : 0 < l.s.c.R t := by rw [d.schedule.depth]; positivity
  have hf : (l.frame .visc).flat t x (l.states .euler t i x) = (l.pair i).flat .euler t x :=
    (d.regular.pair i _).toGraphed.flat_state hr ht hx _
  dsimp only [input, Line.farDiff]
  rw [hf, ← Frame.beta_sub _ _ _ ((d.valid i _).diff ht' _) ((d.valid i _).diff ht _),
    Split.far, Split.far, add_sub_add_left_eq_sub]
  rfl

private lemma delta_eq (ht : t ∈ l.p.I f) :
    l.p.factor • ((input l f).far t true - (input l f).far t false) =
    (let w := l.p.factor • ((l.pair true).ω f t - (l.pair false).ω f t)
     fun x => (l.frame .visc).beta t x
       (l.denv.w t + (biotSavart l.s.L w - biotSavart (l.p.ρ / l.p.R t) w))) := by
  have hv (i : Bool) := (d.valid i f).diff ht
  dsimp only [input]
  funext x
  rw [Pi.smul_apply, Pi.sub_apply,
    ← Frame.beta_sub _ _ _ (hv true _) (hv false _),
    ← Frame.beta_smul _ _ _ _ ((hv true _).sub (hv false _)),
    (d.valid true f).secant ht (d.valid false f), l.inc_pair]
  rfl

lemma good (r : Region l.p N f y M a b) (e : Fluid) :
    (setup l.p l.s e y M a b).Good σ f.vis (input l f) where
  root_cont _ := continuousOnR_of_continuousOn continuousOn_const
  far_cont i _ ht _ hx :=
    ((d.valid i f).cont (q := l.frame .visc) (r.sub ht)
      (d.schedule.chart.toIsChart.of_subset (l.p.I_subset f)) (r.dom d.schedule hx)).mono
      (prod_mono (inter_subset_inter r.sub .rfl) (r.dom d.schedule))
  inviscid h _ _ := by funext; simp [input, h]
  viscous h _ _ := by
    have hM : 0 < M := by pay [l.p.cash, r.margin]
    simp [Graph.Both, input, h, setup, hM.le]
  far t ht i := by
    have hp := d.regular.pair i f
    exact d.of_sum r ht e ((hp.m_reg.slice t (r.sub ht)).smooth.of_le (by norm_cast; omega))
      (hp.curl_eq t (r.sub ht)) (hp.m_size t (r.sub ht)) ((d.forcing i).inc_jet t (r.sub' ht))
  delta t ht := by
    obtain ⟨v, hv, hc, hb⟩ := d.regular.potential f
    dsimp only [setup]
    rw [d.delta_eq (r.sub ht)]
    refine d.of_sum r ht e ((hv.slice t (r.sub ht)).smooth.of_le (by norm_num))
      (hc t (r.sub ht)) (hb t (r.sub ht)) ?_
    exact fun k => (d.ok.choose_spec.denv.w_local t (r.sub' ht) k).weaken
      (by pay [l.p.R_pos t])

end Provision

/-!
## Graph hypotheses from physical regularity

Pass the actual solutions as witnesses for locality, including their
tiny sources and the error tolerance for velocity defects.
-/

namespace Provision

private def body (r : Run) (f : Fluid) : Graph.Body where
  ν := r.ν f
  H := r.s.H
  v := r.vel f
  m := r.m f
  w := r.ω f
  δ := r.δ f
  fm := r.source f
  fw := fun t => curl (r.source f t)
  fδ := r.lonSrc f

variable {l : Line} {h : ℕ} {f : Fluid} {σ N a b M t : ℝ} {y : R3}
    (d : Provision l h σ N)
include d

lemma crude (i : Bool) (ht : t ∈ l.p.I f) :
    JetBoundOn (h+4) 1 1 (l.states f t i) (l.p.strip 10) (l.p.eps 4)⁻¹ :=
  (d.regular.g_slopes f t ht).slice (abs_le.mpr (l.p.step_mem i))

lemma start (i : Bool) (f : Fluid) :
    l.states f (l.p.start f) i = (l.pair i).initState f := by
  have hv := d.regular.pair i f
  funext x
  change (l.pair i).g f ((l.pair i).p.start f) x = _
  rw [Run.g, Run.flatState, Run.flat, Run.θ, invShift, hv.δ_initial,
    ← hv.curl_eq _ ((l.pair i).p.start_mem_I f), hv.initial, Frame.readState, grad_op.zero]
  simp only [Pi.zero_apply, neg_zero, zero_smul, add_zero]
  rfl

variable [Rich l.p N]

private lemma equations (r : Region l.p N f y M a b) (i : Bool) (e : Fluid) :
    (body (l.pair i) f).Equations (setup l.p l.s e y M a b).toWindow (Icc a b)
      (fun t => l.states f t i) := by
  have hv := d.regular.pair i f
  have h5 := r.strip (show (5:ℝ) ≤ 8 by norm_num)
  have h6 := r.strip (show (6:ℝ) ≤ 8 by norm_num)
  refine {
    motion t ht x hx := (d.schedule.motion t (r.sub' ht) x hx).mono
      (inter_subset_left.trans r.sub')
    linearized _ ht _ hx := (d.schedule.DF (r.sub' ht) hx).mono (inter_subset_left.trans r.sub')
    reg_H t ht := (d.schedule.H_reg.slice t (r.sub' ht)).smooth.differentiable (by simp)
    reg_v t ht := (hv.vel_reg.slice t (r.sub ht)).smooth.differentiable (by norm_cast)
    div t ht := hv.vel_div t (r.sub ht)
    reg_m := (hv.m_reg.mono r.sub).toSpatialContDiffOn.of_le (by norm_cast; omega)
    reg_w := (hv.ω_reg.mono r.sub).toSpatialContDiffOn.of_le (by norm_cast; omega)
    curl_eq t ht := hv.curl_eq t (r.sub ht)
    imp := hv.impulse.mono r.sub
    vort := hv.vorts.mono r.sub
    fastδ := by intro h; cases h
    reg_δ := (hv.δ_reg.mono r.sub).toSpatialContDiffOn.of_le (by norm_cast; omega)
    reg_fδ t ht := (hv.src_reg.slice t (r.sub ht)).smooth.differentiable (by norm_cast)
    lon t ht x hx := hv.source t (r.sub ht) x (h6 hx)
    passive := hv.passive.mono r.sub
    gradient := hv.gradient.mono r.sub
    regular := (hv.g_reg.mono (prod_mono r.sub h5)).of_le (by norm_cast; omega)
    encode _ ht _ hx := hv.encode (r.sub ht) (h6 hx)
    decode := ?_
  }
  intro t ht x hx
  have hr : 0 < l.s.c.R t := by rw [d.schedule.depth]; positivity
  have hf : (setup l.p l.s e y M a b).flat t x (l.states f t i x) = _ :=
    hv.flat_state hr (r.sub ht) (h5 hx) e
  rw [hf]
  exact hv.shift_flat (r.sub ht) (h5 hx)

omit d [Rich l.p N] in
private lemma split (r : Run) (f : Fluid) (t : ℝ) :
    r.vel f t = r.s.H t + r.inc t + r.defect f t + biotSavart r.s.L (r.ω f t) := by
  funext x
  dsimp only [Run.vel, induced, Run.inc, Run.ambient, Pi.add_apply, Pi.sub_apply]
  abel

variable [KernelTheory]

private lemma velocity (ht : t ∈ l.p.I f) (i : Bool) {x : R3} (hx : x ∈ l.s.c.dom) :
    ‖(l.frame .visc).beta t x ((l.pair i).vel f t - l.s.H t) -
      (l.frame .visc).beta t x (biotSavart (l.p.ρ / l.p.R t) ((l.pair i).ω f t)) -
      (input l f).far t i x‖ ≤ Real.exp (-4 * l.p.cap) := by
  have ht' := l.p.I_subset _ ht
  have je : JetBoundAt 1 σ (l.p.G ^ (-3000 : ℝ) / l.p.R t)
      ((l.pair i).defect f t) (l.s.c.F t x) (2 * l.p.eps 40) :=
    ((d.forcing i).defect f t ht' _ trivial).mono (by unfold din; omega)
      (le_trans (by norm_num) d.hσ) (by pay [l.p.range ht'])
  have hv := (d.transfer ht' hx (k := 0) je).norm_le
  rw [map_zero, add_zero] at hv
  dsimp only [input]
  erw [(d.valid i f).error (q := l.frame .visc) ht (split _ f t)
    (je.smooth.differentiableAt (by simp))]
  exact hv.trans (by pay [l.p.range ht', l.p.eps_cap])

lemma actual (r : Region l.p N f y M a b)
    {e : Fluid} (he : e = .euler → f = .euler) :
    (setup l.p l.s e y M a b).Actual (input l f) (l.states f) := by
  intro i
  have hv := d.regular.pair i f
  have h5 := r.strip (show (5:ℝ) ≤ 8 by norm_num)
  refine ⟨body (l.pair i) f, d.equations r i e,
    fun t ht => ?_, fun t ht x hx => ?_, fun t ht x _ => ?_, fun t ht z => ?_,
    fun t ht x hx => (hv.g_size t (r.sub ht) x (h5 hx)).trans r.margin, fun t ht => ?_⟩
  all_goals dsimp only [setup, body]
  · cases f with
    | visc =>
      cases e
      · cases he rfl
      · exact (show (l.p.V ^ 2)⁻¹ = (1 / l.p.V) ^ 2 by rw [one_div, inv_pow])
    | euler =>
      change 0 = (0 / _) ^ 2
      simp
  · rw [depth d.schedule]
    exact d.velocity (r.sub ht) i (r.dom d.schedule (box_mono (by norm_num) hx))
  · rw [frame_m d.schedule]
    have hs := ((d.forcing i).src f t (r.sub' ht) ((l.p.frame l.s e).F t x)
      (mem_univ _)).order (l := 1) (by unfold din; omega)
    refine (add_le_add hs.norm_le (hs.curl (k := 0) zero_lt_one).norm_le).trans ?_
    change 2 * l.p.eps 40 + 3 * pdCost 0 1 1 * (2 * l.p.eps 40) ≤ _
    norm_num [pdCost]
    pay [r.range ht, l.p.eps_cap]
  · have hb : JetBoundAt 1 1 1 ((l.pair i).ω f t) z (Real.exp l.p.cap) := by
      refine ((hv.ω_crude t (r.sub ht) z (mem_univ _)).order (by omega)).weaken ?_
      change (l.p.eps 2)⁻¹ ≤ _
      pay [l.p.eps_cap]
    exact ⟨hb.norm_le, by simpa using hb.fderiv_le zero_lt_one le_rfl⟩
  · exact (((d.crude i (r.sub ht)).subset h5).order (by omega)).weaken (by pay [l.p.eps_cap])

end Provision
end VorticityPreparation.VortexLayer.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
