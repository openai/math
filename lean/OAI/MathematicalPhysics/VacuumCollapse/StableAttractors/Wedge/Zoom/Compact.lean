module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

/-!
# Compactification of moving ray equations

In full moving phase space, the vector field is exponentially small,
including derivatives (`Ends`; supplied in downstream files). Work near any ray in the basin. Reparametrize
the ray near its past end by **negative inverse time**, extending the field
by zero. This avoids tracking available derivative orders vs.
compactification exponents: the field remains flat to full order, with
derivatives still exponentially small.

Thus ordinary local ODE theory applies even at the past endpoint, so
there's no loss in taking limits or in derivative order. Get basin openness,
joint regularity of compactified ray observation in launch time and phase,
reference time, compactified time; label injectivity; finally symbol estimates
for the error by integrating over the brief segment from the compactified end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Compact

set_option autoImplicit false

noncomputable section

open Set Filter Topology

open scoped Dominance Est
open Ray Cyl

open scoped Accelerate

local notation "S" => ℝ × Phase 3

/-- Hypotheses local to one ray. In addition to the basin condition,
assume regularity on finite segments and decay of the moving field and
its derivatives near the limiting phase. Throughout this file we fix
the reference time to zero (restoring it where needed by dilations). -/
public structure Ends (Z : Zoom) (a : S) (k : ℕ∞) (β : ℝ) : Prop where
  chart : Z.Charted
  basin : Z.Basin a.1 a.2
  segment : ∀ u ≤ a.1, CAt k (fun b : S => Z.sample 0 b.1 b.2 u) a
  pos : 0 < β
  one : 1 ≤ k
  field {u : ℋ ℝ} {q : ℋ (Phase 3)}
    (hu : Follows u atBot) (hq : Cv q (Z.label 0 a.1 a.2)) :
    Ev (Ray.Good (Z.moving 0) 0 u q) ∧
    ordinary.Sym k (Function.uncurry (rhs (Z.moving 0) 0)) (u, q) 1 (Real.exp (β * u))

variable {Z : Zoom} {a : S} {k : ℕ∞} {β : ℝ}

/-! ## Transformed field -/

def flip (s : ℝ) := -s⁻¹

@[simp] theorem flip_flip (s : ℝ) : flip (flip s) = s := by simp [flip]

theorem flip_deriv {s} (hs : s ≠ 0) : HasDerivAt flip (s⁻¹ ^ 2) s := by
  simpa using! (hasDerivAt_inv hs).neg

@[simp] theorem flip_pos {s} : 0 < flip s ↔ s < 0 := by simp [flip]
@[simp] theorem flip_neg {s} : flip s < 0 ↔ 0 < s := by simp [flip]

theorem flip_mono {u v} (hv : v < 0) (h : u ≤ v) : flip u ≤ flip v :=
  neg_le_neg ((inv_le_inv_of_neg hv (h.trans_lt hv)).mpr h)

theorem flip_right : Tendsto flip (𝓝[>] 0) atBot :=
  tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero

theorem flip_past : Tendsto flip atBot (𝓝 0) := by
  simpa using! (show Tendsto (fun x : ℝ => x⁻¹) atBot (𝓝 0) from tendsto_inv_atBot_zero).neg

theorem absorb {s : ℋ ℝ} (hs : Follows s (𝓝[>] 0)) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ordinary.Dom (s⁻¹ ^ n * Real.exp (a * flip s)) 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n a ha).comp
    (tendsto_inv_nhdsGT_zero.comp hs)
  apply Cv.dom (a := 0)
  simpa only [Function.comp_def, Real.rpow_natCast, neg_mul, flip, mul_neg] using h

open Gauge

/-- Transformed field. -/
def R (Z : Zoom) (s : ℝ) (p : Phase 3) : Phase 3 :=
  if 0 < s then s⁻¹^2 • rhs (Z.moving 0) 0 (flip s) p else 0

local notation "uc" => Function.uncurry

namespace Ends
variable (h : Ends Z a k β)
include h

theorem transformed {s : ℋ ℝ} (hs : Follows s (𝓝[>] 0))
    {q : ℋ (Phase 3)} (hq : Cv q (Z.label 0 a.1 a.2)) :
    ordinary.Sym k (uc (R Z)) (s, q) (fun _ => s⁻¹^2)
      (s⁻¹^2 * Real.exp (β * flip s)) := by
  have hn : Ev (0 < s) := hs.ev self_mem_nhdsWithin
  have hd : ordinary.Dom s 1 := Cv.dom (hs.mono_right nhdsWithin_le_nhds)
  have hp : ordinary.Dom s⁻¹ (s⁻¹^2) := by dominance
  have id₀ : ordinary.Drift k id (s, q) (fun _ => s⁻¹) s :=
    .of_coord fun i => .coord_self i (by dominance)
  have inv := (id₀.fst.sym Dom.refl).inv
    (by change ordinary.Dom s ‖s‖; dominance) (hn.mono fun h => h.ne')
  have pre : ordinary.Drift k (fun x => (flip x.1, x.2)) (s, q) (fun _ => s⁻¹^2) 1 :=
    (inv.neg.drift.prodMk (id₀.snd.mono (by dominance))).reprice
      (fun _ => hp) (fun _ => by dominance only)
  have fld := (h.field (u := flip s) (flip_right.comp hs) hq).2.comp
    (f := fun x => (flip x.1, x.2)) (x := (s, q)) pre.fits_one
  refine (((inv.pow 2).cost_iso hp).smul fld).congr ?_
  evt [hn]
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show 0 < (s, q).1 from hn))] with x hx
  exact ite_eq_left hx

/-- Derivative costs s⁻² from `transformed` are absorbed in slower decay. -/
theorem bound {s : ℋ ℝ} (hs : Follows s (𝓝[>] 0))
    {q : ℋ (Phase 3)} (hq : Cv q (Z.label 0 a.1 a.2)) :
    ordinary.Sym k (uc (R Z)) (s, q) 1 (Real.exp (β/2 * flip s)) := by
  have hz := h.transformed hs hq
  refine ⟨hz.1, fun w hw hm => (hz.2 w hw hm).trans ?_⟩
  change ordinary.Dom _ (_ * (w.map (fun _ => 1)).prod)
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
  have he : ∀ t, Real.exp (β * t) = Real.exp (β/2 * t) ^ 2 := by
    intro t; rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [he]
  dominance only [absorb hs (half_pos h.pos) (2 + 2*w.length)]

theorem bound_all {x : ℋ S} (hx : Cv x (0, Z.label 0 a.1 a.2)) :
    ordinary.Sym k (uc (R Z)) x 1 (x.1 ^ 2) := by
  refine Sym.of_fin fun n hn => sym_fill ?_ ?_ hx
  · intro y _ ey
    evt [ey]
    exact ite_eq_right (by simpa only [ey] using lt_irrefl (0 : ℝ))
  intro x hx hx0
  by_cases hs : Ev (0 < x.1)
  · have hl : Follows x.1 (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hx.fst_nhds, hs⟩
    refine ((h.bound hl hx.snd_nhds).lower hn).mono ?_
    dominance [absorb hl (half_pos h.pos) 2]
  · refine (Sym.const (a := 0) Dom.zero).congr ?_
    evt [hx0, Ev.not_iff.mpr hs] with hx0 hs
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ((not_lt.mp hs).lt_of_ne hx0))]
      with y hy
    exact ite_eq_right hy.not_gt

theorem reg {n : ℕ} (hn : n ≤ k) : CAt n (uc (R Z)) (0, Z.label 0 a.1 a.2) :=
  Ev.const_iff.mp ((h.bound_all cv_const).uc n hn)

/-! ## Continuation to the endpoint -/

theorem good :
    ∀ᶠ x in 𝓝 ((0, Z.label 0 a.1 a.2) : ℝ × Phase 3),
      x.2.2 0 < 0 ∧ (0 < x.1 → Ray.Good (Z.moving 0) 0 (flip x.1) x.2) := by
  have hc : ContinuousAt (fun x : S => x.2.2 0) (0, Z.label 0 a.1 a.2) := by fun_prop
  refine (hc.eventually (gt_mem_nhds h.basin.neg)).and ?_
  apply eventually_of_follows
  intro x hx
  rw [Ev.imp_iff]
  intro hs
  have ht : Follows x.1 (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hx.fst_nhds, hs⟩
  exact (h.field (flip_right.comp ht) hx.snd_nhds).1

end Ends

def seed (Z : Zoom) (v : ℝ) (a : S) : Phase 3 :=
  Z.sample 0 a.1 a.2 (flip v)

def arc (Z : Zoom) (v : ℝ) (a : S) (s : ℝ) : Phase 3 :=
  Ode.flow (R Z) v s (seed Z v a)

/-- Properties of a short solution segment through the past endpoint.
`v` is a small *positive* time in compactified coordinates. -/
structure Thread (Z : Zoom) (v : ℝ) (a : S) : Prop where
  chart : Z.Charted
  pos : 0 < v
  early : flip v < a.1
  start : Flows Z.g 0 a.1 (flip v) a.2
  flows {s} (hs : |s| ≤ v) : Ode.Flows (R Z) v s (seed Z v a)
  negative : (arc Z v a 0).2 0 < 0
  good {s} (h : 0 < s) (hs : |s| ≤ v) :
    Ray.Good (Z.moving 0) 0 (flip s) (arc Z v a s)

variable {v : ℝ}

namespace Thread

variable (w : Thread Z v a)
include w

theorem to_seed {u} (hu : u ≤ flip v) :
    Flows (Z.moving 0) 0 (flip v) u (seed Z v a) ∧
    flow (Z.moving 0) 0 (flip v) u (seed Z v a) = arc Z v a (flip u) := by
  have hz := flip_neg.mpr w.pos
  let path := arc Z v a ∘ flip
  have aux {t} (ht : t ∈ uIcc (flip v) u) : 0 < flip t ∧ |flip t| ≤ v := by
    rw [uIcc_of_ge hu] at ht
    have hp := flip_pos.mpr (ht.2.trans_lt hz)
    exact ⟨hp, by simpa [abs_of_pos hp] using flip_mono hz ht.2⟩
  have sol : Sol (Z.moving 0) 0 path (uIcc (flip v) u) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simpa only [flip_flip] using! w.good (aux ht).1 (aux ht).2
    obtain ⟨hp, hm⟩ := aux ht
    have hn := (flip_pos.mp hp).ne
    have hd : HasDerivAt (arc Z v a) (R Z (flip t) (path t)) (flip t) :=
      (w.flows hm).hasDerivAt
    have hf := hd.scomp t (flip_deriv hn)
    rw [R, ite_eq_left hp, flip_flip, smul_smul] at hf
    rw [show t⁻¹ ^ 2 * (flip t)⁻¹ ^ 2 = 1 by unfold flip; field_simp, one_smul] at hf
    exact hf.hasDerivWithinAt
  have init : path (flip v) = seed Z v a := by simp [path, arc]
  rw [← init]
  -- right side arc independent of the displayed seed
  exact ⟨sol.flows, sol.flow_eq⟩

theorem through {u} (hu : u ≤ flip v) :
    Flows Z.g 0 a.1 u a.2 ∧ Z.sample 0 a.1 a.2 u = arc Z v a (flip u) := by
  obtain ⟨hf, he⟩ := w.chart.sample_flow w.start 0
  obtain ⟨hg, eq⟩ := w.to_seed hu
  change seed Z v a = _ at he
  rw [he] at hg eq
  have hs := (w.chart.flows_iff 0).mp (hf.trans hg)
  exact ⟨hs, by rw [(w.chart.sample_flow hs 0).2, ← hf.flow_trans hg, eq]⟩

theorem end_small : |(0 : ℝ)| ≤ v := by simpa using w.pos.le

theorem limit :
    Tendsto (Z.sample 0 a.1 a.2) atBot (𝓝 (arc Z v a 0)) := by
  have hc : ContinuousAt (arc Z v a) 0 :=
    (w.flows w.end_small).hasDerivAt.continuousAt
  refine (hc.tendsto.comp flip_past).congr' ?_
  filter_upwards [eventually_le_atBot (flip v)] with u hu
  exact (w.through hu).2.symm

theorem basin : Z.Basin a.1 a.2 := by
  refine basin_of_limit (fun u hu => ?_) w.limit w.negative
  rcases le_total u (flip v) with h | h
  · exact (w.through h).1
  · refine w.start.mono ?_
    rw [uIcc_of_ge w.early.le]
    exact ⟨h, hu⟩

theorem reverse :
    Ode.flow (R Z) 0 v (Z.label 0 a.1 a.2) = seed Z v a := by
  rw [label_eq w.limit]
  exact (w.flows w.end_small).flow_symm

omit w in
theorem injective {p q : Phase 3} {t} (w : Thread Z v (t, p))
    (w' : Thread Z v (t, q)) (he : Z.label 0 t p = Z.label 0 t q) : p = q := by
  have hs : seed Z v (t, p) = seed Z v (t, q) := by rw [← w.reverse, ← w'.reverse, he]
  apply flow_injOn w.start w'.start
  have hinj := Function.LeftInverse.injective (w.chart.emit_read 0 (flip v))
  exact hinj hs

theorem arc_nonpositive {s} (hs : |s| ≤ v) (hn : s ≤ 0) :
    arc Z v a s = Z.label 0 a.1 a.2 := by
  rw [label_eq w.limit]
  unfold arc
  rw [← (w.flows w.end_small).flow_change (w.flows hs)]
  refine ((w.flows w.end_small).change (w.flows hs)).flow_of_sol
    (z := fun _ => arc Z v a 0) ?_ rfl
  intro t ht
  rw [uIcc_of_ge hn] at ht
  rw [R, ite_eq_right ht.2.not_gt]
  exact hasDerivWithinAt_const _ _ _

end Thread

/-- Compactified sample: the moving-chart phase as a function of compactified
time and launch, extended by label on nonpositive times. -/
def B (Z : Zoom) (s : ℝ) (b : S) : Phase 3 :=
  if 0 < s then Z.sample 0 b.1 b.2 (flip s) else Z.label 0 b.1 b.2

theorem B_zero (Z : Zoom) (b : S) : B Z 0 b = Z.label 0 b.1 b.2 := ite_eq_right (lt_irrefl _)

theorem B_flip (Z : Zoom) {u} (hu : u < 0) (b : S) :
    B Z (flip u) b = Z.sample 0 b.1 b.2 u := by
  rw [B, ite_eq_left (flip_pos.mpr hu), flip_flip]

theorem Thread.arc_eq (w : Thread Z v a) {s : ℝ} (hs : |s| ≤ v) :
    B Z s a = arc Z v a s := by
  rw [B]
  split
  next hp =>
    have hm : flip s ≤ flip v := neg_le_neg
      (by simpa using one_div_le_one_div_of_le hp (le_trans (le_abs_self _) hs))
    simpa only [flip_flip] using! (w.through hm).2
  next hp => exact (w.arc_nonpositive hs (not_lt.mp hp)).symm

namespace Ends
variable (h : Ends Z a k β)
include h

theorem endpoint : Ode.Flows (R Z) 0 0 (Z.label 0 a.1 a.2) :=
  (Ode.regular_of_contDiffAt (h.reg (n := 1) h.one) (by simp)).flows

/-- Get a Thread: seed at small v > 0 (compactified time).
Here and next, existence and regularity through the end follow by
continuation from just the zero-length regular flow at endpoint. -/
theorem threads : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝 a, Thread Z v b := by
  let p := Z.label 0 a.1 a.2
  have hc : Tendsto
      (fun x => (x.2.1, Ode.flow (R Z) x.1 x.2.1 x.2.2))
      (𝓝 (0, 0, p)) (𝓝 (0, p)) := by
    simpa only [Ode.flow_self] using!
      (tendsto_id.snd_nhds.fst_nhds.prodMk_nhds h.endpoint.continuousAt)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp
    (h.endpoint.eventually.and (hc.eventually h.good))
  have hl : Tendsto (fun v => seed Z v a) (𝓝[>] 0) (𝓝 p) :=
    (h.basin.tendsto 0).comp flip_right
  filter_upwards [self_mem_nhdsWithin, flip_right.eventually (eventually_lt_atBot a.1),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε), hl.eventually (Metric.ball_mem_nhds p hε)]
    with v hv ht hvε hp
  change 0 < v at hv
  have cf : ContinuousAt (seed Z v) a := (h.segment _ ht.le).continuousAt
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht),
    (tendsto_id.fst_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id.snd_nhds)).eventually
      (h.basin.flows _ ht.le).eventually,
    cf.eventually (Metric.isOpen_ball.mem_nhds hp)] with b htb hf hp
  have hd (s) (hs : |s| ≤ v) : dist (v, s, seed Z v b) (0, 0, p) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (by simpa [abs_of_pos hv] using hvε) (max_lt (by simpa using hs.trans_lt hvε) hp)
  exact ⟨h.chart, hv, htb, hf, fun hs => (hb (hd _ hs)).1,
    (hb (hd 0 (by simpa using hv.le))).2.1, fun ha hs => (hb (hd _ hs)).2.2 ha⟩

theorem persists : ∀ᶠ b in 𝓝 a, Z.Basin b.1 b.2 := by
  obtain ⟨v, hv⟩ := h.threads.exists
  exact hv.mono fun _ hw => hw.basin

theorem deriv : ∀ᶠ x in 𝓝 ((0 : ℝ), a),
    HasDerivAt (fun s => B Z s x.2) (R Z x.1 (B Z x.1 x.2)) x.1 := by
  obtain ⟨v, hv⟩ := h.threads.exists
  have hv0 := hv.self_of_nhds.pos
  have hc : ContinuousAt (fun x => |x.1|) ((0 : ℝ), a) := by fun_prop
  filter_upwards [continuousAt_snd.eventually hv,
    hc.eventually (gt_mem_nhds (show |(0 : ℝ)| < v by simpa))] with x hw hs
  rw [hw.arc_eq hs.le]
  refine (hw.flows hs.le).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hs)] with s hs
  exact hw.arc_eq hs.le

theorem reg_nat {n : ℕ} (hn : n ≤ k) :
    CAt n (uc (B Z)) (0, a) := by
  let p := Z.label 0 a.1 a.2
  have hc : CAt n (fun x => Ode.flow (R Z) x.1 x.2.1 x.2.2) (0, 0, p) := by
    refine h.endpoint.contDiffAt ?_
    simp only [uIcc_self, mem_singleton_iff, forall_eq, Ode.flow_self]
    exact h.reg hn
  have ht : Tendsto (fun v => (v, 0, seed Z v a)) (𝓝[>] (0 : ℝ)) (𝓝 (0, (0 : ℝ), p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds ((h.basin.tendsto 0).comp flip_right))
  obtain ⟨v, hv, hr⟩ := (h.threads.and (ht.eventually hc.ev_nat)).exists
  have hs : CAt n (seed Z v) a := (h.segment _ hv.self_of_nhds.early.le).lower hn
  have ha : CAt n (fun x : ℝ × S => arc Z v x.2 x.1) (0, a) :=
    hr.chain (x := ((0 : ℝ), a)) (f := fun x => (v, x.1, seed Z v x.2)) (by est)
  refine ha.congr ?_
  filter_upwards [continuousAt_snd.eventually hv,
    (continuousAt_fst (p := ((0 : ℝ), a))).abs.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < v by simpa using hv.self_of_nhds.pos))] with x hw hm
  exact hw.arc_eq hm.le

theorem base : CAt k (uc (B Z)) (0, a) := by
  cases k with
  | top => exact contDiffAt_infty.mpr (fun n => h.reg_nat (n := n) le_top)
  | coe n => exact h.reg_nat le_rfl

/-- Regularity of the label. -/
public theorem label : CAt k (fun b : S => Z.label 0 b.1 b.2) a := by
  simp_rw [← B_zero Z]
  exact h.base.chain (f := fun b => (0, b)) (by est)

end Ends

/-! ## Restoring reference derivatives -/

/-- Compactified sample with reference time variation restored. -/
def J (Z : Zoom) (s : ℝ) (b : Launch) : Phase 3 :=
  dilPhase Z.b (depth Z.b 0 b.1) (B Z s b.2)

theorem J_flip (Z : Zoom) {u} (hu : u < 0) : J Z (flip u) = Z.view u := by
  funext b; rw [J, B_flip Z hu]; exact (Z.sample_change ..).symm

namespace Ends
variable (h : Ends Z a k β)
include h

theorem J_zero (r) : Z.aim =ᶠ[𝓝 (r, a)] J Z 0 := by
  filter_upwards [continuousAt_snd.eventually h.persists] with x hx
  rw [J, B_zero]
  exact hx.label_change ..

theorem joint (r) : CAt k (uc (J Z)) (0, r, a) := by
  let f (y : ℝ × Launch) := (depth Z.b 0 y.2.1, uc (B Z) (y.1, y.2.2))
  refine ((dilPhase_reg Z.b (f (0, r, a)) (depth_pos ..)).lower le_top).chain (f := f) ?_
  have := h.base
  unfold f depth
  est

theorem aim (r) : CAt k Z.aim (r, a) :=
  ((h.joint r).chain (f := fun b => (0, b)) (by est)).congr (h.J_zero r)

theorem cv {r} {l : ℋ Launch} (hl : Cv l (r, a)) {u : ℋ ℝ} (hu : Follows u atBot) :
    CvJet k (Z.view u) l Z.aim (r, a) := by
  have hc : Cv (flip u) 0 := flip_past.comp hu
  have hr := CvJet.fixed (h.joint _) (hc.prodMk_nhds hl)
  refine (hr.comp (x := l) (x₀ := (r, a)) (f := fun b => (flip u, b)) (f₀ := fun b => (0, b))
    ((CvJet.const hc).prodMk (.id hl))).congr ?_ (h.J_zero _)
  evt [hu.ev (eventually_lt_atBot 0)] with hn
  rw [← J_flip Z hn]; exact .refl ..

end Ends

/-- Station zoom criterion: having compactifiable moving ray equations
near each limiting phase gives C¹ decoding. -/
public theorem decodes (hc : Z.Charted)
    (h : ∀ {t p}, Z.Basin t p → Ends Z (t, p) 1 β) :
    Z.Decodes := by
  refine ⟨hc, fun hp => (h hp).persists, fun r hp => (h hp).aim r,
    fun hp ha hu => (h hp).cv ha hu, fun r t p hp q hq he => ?_⟩
  obtain ⟨v, hv, hw⟩ := ((h hp).threads.and (h hq).threads).exists
  apply hv.self_of_nhds.injective hw.self_of_nhds
  change Z.Basin t p at hp
  change Z.Basin t q at hq
  rw [hp.label_change 0 r, hq.label_change 0 r, he]

/-! ## Decay rate on smooth tails

`error_short`: estimate B(s) − label via the first derivative along
the path t ↦ B(ts). This derivative inherits symbol estimates with
exponential decay from the field by composition with t-stretch
and B itself (`path_deriv`); use `sym_step` for the mean value argument. -/

namespace Ends
variable (h : Ends Z a ⊤ β)
include h

/-- Moving the compactified query some or all of the way from s to 0
preserves the decay of the RHS. -/
theorem bound_short {s σ : ℋ ℝ} (hu : Cv σ 0)
    (hb : Ev (σ ∈ Icc 0 s)) {q : ℋ (Phase 3)} (hq : Cv q (Z.label 0 a.1 a.2)) :
    ordinary.Sym ⊤ (uc (R Z)) (σ, q) 1 (Real.exp (β/2 * flip s)) := by
  by_cases hp : Ev (0 < σ)
  · refine (h.bound (tendsto_nhdsWithin_iff.mpr ⟨hu, hp⟩) hq).mono (Dom.of_le ?_)
    evt [hp, hb]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (neg_le_neg ((inv_le_inv₀ (hp.trans_le hb.2) hp).mpr hb.2)) (half_pos h.pos).le)
  refine (h.bound_all (hu.prodMk_nhds hq)).mono (Dom.of_le ?_)
  evt [hb, Ev.not_iff.mpr hp] with hb hn
  simp [le_antisymm (not_lt.mp hn) hb.1, Real.exp_nonneg]

def path (Z : Zoom) (w : (ℝ × S) × ℝ) :=
  B Z (w.2 * w.1.1) w.1.2

variable {s : ℋ ℝ} (hs : Follows s (𝓝[>] 0)) {l : ℋ S} (hl : Cv l a)
include hs hl

theorem path_deriv (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
    ordinary.Sym ⊤ (fun y => _root_.deriv (fun u => path Z (y, u)) t) (s, l) 1
      (Real.exp (β/2 * flip s)) := by
  obtain ⟨t₀, -, ht'⟩ := exists_cv_mem isCompact_Icc ht
  have hx : Cv (s, l) (0, a) := (hs.mono_right nhdsWithin_le_nhds).prodMk_nhds hl
  have hm : Cv (t * s) 0 := by simpa using ht'.mul hx.fst_nhds
  have hb : Ev (t*s ∈ Icc 0 s) := by
    evt [ht, hs.ev self_mem_nhdsWithin] with ht hp
    exact ⟨mul_nonneg ht.1 (le_of_lt hp), mul_le_of_le_one_left (le_of_lt hp) ht.2⟩

  let Q (y : ℝ × S) := (y.1, uc (B Z) y)
  have hQ : CAt ⊤ Q (0, a) := contDiffAt_fst.prodMk h.base
  have hy := CvJet.fixed hQ (hm.prodMk_nhds hl)
  have hf := h.bound_short hm hb (q := (Q (t*s, l)).2)
    (by rw [← B_zero]; exact hy.val.snd_nhds)
  have hj := CvJet.id (k := ⊤) hx
  have hg := (((CvJet.const ht').mul hj.fst).prodMk hj.snd).sym
  have hv := (hf.comp (f := Q) hy.sym.drift.fits_one).comp (x := (s, l))
    (f := fun y => (t*y.1, y.2)) hg.drift.fits_one
  refine ((hj.fst.sym.smul hv).mono (by dominance only)).congr ?_
  have he := Cv.ev (hm.prodMk_nhds hl) h.deriv.eventually_nhds
  evt [he]
  filter_upwards [(((continuousAt_const (y := t)).mul continuousAt_fst).prodMk_nhds
    continuousAt_snd).eventually he] with y hy
  have hd : HasDerivAt (fun u => u * y.1) y.1 t := by
    simpa using (hasDerivAt_id' t).mul_const y.1
  exact (hy.scomp t hd).deriv

theorem error_short :
    ordinary.Sym ⊤ (fun y : ℝ × S => B Z y.1 y.2 - Z.label 0 y.2.1 y.2.2) (s, l) 1
      (Real.exp (β/2 * flip s)) := by
  have hx : Cv (s, l) (0, a) := (hs.mono_right nhdsWithin_le_nhds).prodMk_nhds hl
  have hr (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) : UCAt (⊤ + 1) (path Z) ((s, l), t) := by
    obtain ⟨t₀, -, ht'⟩ := exists_cv_mem isCompact_Icc ht
    have hc : CAt ⊤ (path Z) ((0, a), t₀) := by
      let g (w : (ℝ × S) × ℝ) := (w.2 * w.1.1, w.1.2)
      refine CAt.chain (f := g) (g := uc (B Z)) ?_ (by unfold g; est)
      simpa [g] using h.base
    simpa using (CvJet.fixed hc (hx.prodMk_nhds ht')).sym.1
  simpa [path, B_zero] using sym_step (path Z) hr (h.path_deriv hs hl)

omit hs

/-- Decay of sample to label at fixed reference time zero, with all
derivatives (also query time). Restore query variable by composition
with flip: s = −u⁻¹. -/
public theorem error {u : ℋ ℝ} (hu : Follows u atBot) :
    ordinary.Sym ⊤ (fun x : ℝ × S => Z.sample 0 x.2.1 x.2.2 x.1 - Z.label 0 x.2.1 x.2.2) (u, l) 1
      (Real.exp (β/2 * u)) := by
  have hn : Ev (u < 0) := hu.ev (eventually_lt_atBot 0)
  have hc : Cv (flip u) 0 := flip_past.comp hu
  have hd : ordinary.Dom u⁻¹ 1 := Cv.dom (tendsto_inv_atBot_zero.comp hu)
  have hs : Follows (flip u) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, hn.mono (fun h => flip_pos.mpr h)⟩
  have hj : ordinary.Drift ⊤ id (u, l) 1 1 := .id
  have ne := hn.mono fun h => h.ne
  have h₁ : ordinary.Sym ⊤ Prod.fst (u, l) 1 u :=
    (hj.fst.mono (t := u) (by dominance only [ne, hd])).sym Dom.refl
  have hf := (h₁.inv (by change ordinary.Dom u ‖u‖; dominance only) ne).neg.mono hd
  have hb := (h.error_short hs hl).comp (x := (u, l)) (f := fun x => (flip x.1, x.2))
    ((hf.drift.prodMk hj.snd).fits_one)
  simp only [flip_flip] at hb
  refine hb.congr ?_
  evt [hn]
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show (u, l).1 < 0 from hn))] with x hx
  simp only [Function.comp_apply, B_flip Z hx]

end Ends

/-- Depth tends to zero at past infinity. -/
public theorem limit_depth {b : Rates} (hb : 0 < b.κ) {u : ℋ ℝ} (hu : Follows u atBot) :
    Cv (depth b 0 u) 0 := by
  simp only [depth, sub_zero]
  exact Real.tendsto_exp_atBot.comp (hu.const_mul_atBot hb)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Compact
