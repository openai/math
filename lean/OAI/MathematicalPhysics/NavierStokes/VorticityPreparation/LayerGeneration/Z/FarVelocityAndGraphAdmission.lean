module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Roadmap
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
public import OAI.Analysis.Calculus.JetBounds.Interpolation

/-!
# Far velocity and graph admission

This checks the patch-theorem hypotheses for all legs, given a
physical play. Main issue: the **far velocity** supplied as data
to the propagation theorem. We need both values and the parameter
step (see `Eye`). Key estimates:

* `Play.light_prim`: small impulse for the relevant vorticity,
  even for the secant. On Fast we allow a large loss.
* `Play.far_jet`: Gevrey jets of the physical far velocity, using
  both the small incident and impulse cancellation in the outer kernel.
* `Leg.OK.transfer`: through β (velocity and its derivative in the
  frame, at physical point with given reference label).
* `Play.local_beta`: sharp local-frame bound. On Fast we interpolate
  the crude jets with a sharp value estimate from physical analysis.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

/-- A loss allowed only in the Fast calculation of crude far jets. -/
def Leg.fee (l : Leg) (p : TierBudgets) := if l.fast then p.tierBudget 270000 else (1 : ℝ)

lemma Leg.fee_ge (l : Leg) (p : TierBudgets) : 1 ≤ l.fee p := by
  unfold fee
  split
  · payfund []
  · exact le_rfl

/-- Splitting radius. -/
abbrev splitRadius (d : Rigging) (t : ℝ) := nearScale d / d.R t

/-- Physical jet radius. -/
abbrev farRadius (d : Rigging) (t : ℝ) := (d.p.tierBudget 151200 * d.R t)⁻¹

/-- Slightly smaller physical jet radius, allowing for interpolation. -/
abbrev innerRadius (d : Rigging) (t : ℝ) := (d.p.tierBudget 151300 * d.R t)⁻¹

/-- Label jet radius for far velocities, before further interpolation. -/
abbrev frameRadius (d : Rigging) := (d.p.tierBudget 151400)⁻¹

/-- Natural spatial axes in the labels, with vertical width R⁻³. -/
abbrev axes (d : Rigging) (t : ℝ) := vertScale ((d.R t ^ 3)⁻¹)

/-- Funding for kernel estimates. -/
structure KernelCost (p : TierBudgets) : Prop where
  shell : shellC 3 ≤ p.tierBudget 0
  kernel : newtonC ≤ p.tierBudget 0
  tail : TailBS.C ≤ p.tierBudget 0

lemma kernelCost : ∀ᶠ p in funded, KernelCost p := by
  filter_upwards [pennies (shellC 3), pennies newtonC, pennies TailBS.C] with _ s k t
  exact ⟨s, k, t⟩

open Metric

lemma recenter {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q σ r A} {f : F → G} {L : E →L[ℝ] F} {x y}
    (h : JetBoundAt q σ r (fun z => f (x + L y + L z)) 0 A) :
    JetBoundAt q σ r (fun z => f (x + L z)) y A := by
  rw [← neg_add_cancel y] at h
  simpa only [add_assoc, ← map_add, add_neg_cancel_left] using h.shift

namespace Leg.OK

variable {d : Rigging} {j : Part} {l : Leg} {vis : Bool}
    (hl : l.OK d j vis) (hd : d.OK)
include hl hd

lemma sub_plan : l.I ⊆ d.plan.I :=
  (hl.whole hd).trans (Icc_subset_Icc (by norm_num [LayerGeneration.start, release]) le_rfl)

variable {t : ℝ} (ht : t ∈ l.I)
include ht

lemma depth_range : d.p.Rf / d.p.geo ≤ d.R t ∧ d.R t ≤ d.p.V :=
  ⟨by
    cases hs : l.fast
    · exact (hl.pace hd hs ht).1
    · obtain rfl := hl.fast hs
      payfund [hd.r_fast ht], by payfund [hl.receipt hd ht]⟩

lemma radius_le : 0 < splitRadius d t ∧ splitRadius d t ≤ d.L := by
  unfold splitRadius nearScale
  constructor <;> payfund [hl.depth_range hd ht, hd.length_lower]

lemma radius_log :
    0 ≤ Real.log (d.L / splitRadius d t) ∧ Real.log (d.L / splitRadius d t) ≤ d.p.tierBudget 0 := by
  have rr := hl.radius_le hd ht
  apply log_cost d.p 0 ((one_le_div rr.1).mpr rr.2)
  unfold splitRadius nearScale
  payfund [hl.depth_range hd ht, hd.length_lower, hd.lengthShort]

/-- Incident unit; includes possible endpoint convention at g. -/
lemma inc_le :
    d.plan.incUnit d.p t ≤ l.fee d.p * d.R t ^ (-1.3:ℝ) := by
  unfold Plan.incUnit
  split
  · cases hs : l.fast
    · payfund [hl.pace hd hs ht, l.fee_ge d.p]
    · simp only [Leg.fee, hs, ite_true]
      payfund [hl.depth_range hd ht]
  · change d.R t ^ (-1.3:ℝ) ≤ _
    payfund [hl.depth_range hd ht, l.fee_ge d.p]

lemma axes_box (x : R3) {r y} (hy : ‖y‖ ≤ r) :
    x + axes d t y ∈ box x (j.width d) r :=
  have pos : 0 < (d.R t ^ 3)⁻¹ := by payfund [hl.depth_range hd ht]
  box_mono_left pos (hl.depth_width hd ht) ((box_apply pos.ne' _).mpr hy)

set_option backward.isDefEq.respectTransparency false in
/-- Transfer a physical jet at scale `innerRadius` into the frame.
Radius `frameRadius` is uniform in time. -/
lemma transfer {x} (hx : x ∈ (j.chart d).dom)
    {q : ℕ} {v : R3 → R3} {A : ℝ}
    (hv : JetBoundAt (q+1) 2 (innerRadius d t) v ((j.chart d).F t x) A) :
    JetBoundAt q 2 (frameRadius d)
      (fun y => (l.effective d j).beta t (x + axes d t y) v)
      0 (l.fee d.p * d.p.tierBudget 151400 * d.R t * A) := by
  have dep := hl.depth_range hd ht
  refine (((l.effective d j).beta_jet (j.deck hd).chart le_rfl (hl.sub ht) hx
    (by payfund [dep]) (by payfund [dep]) hv).shrink ?_).weaken ?_
  · change frameRadius d ≤ (innerRadius d t * d.R t / _) / _
    payfund [dep]
  · simp only [Frame.b, Frame.k, effective, frame, Rigging.frame, Part.chart, Flat.chart,
      Leg.fee]
    split <;> payfund [hl.receipt hd ht, dep, hd.q, hd.pitch, hv.nonneg]

end Leg.OK

/-! ## Impulses -/

/-- A periodic potential. -/
structure Prim (L : ℝ) (w m : R3 → R3) : Prop where
  reg : SpatiallyPeriodic 1 L m
  eqn : curl m = w

namespace Prim

variable {L : ℝ} {w w' m m' : R3 → R3} (h : Prim L w m)
include h

lemma diff : Differentiable ℝ m := h.reg.smooth.differentiable one_ne_zero

lemma sub (h' : Prim L w' m') : Prim L (w - w') (m - m') :=
  ⟨h.reg.sub h'.reg, funext fun _ => by
    rw [curl_op.sub_pi (h.diff _) (h'.diff _), h.eqn, h'.eqn]; rfl⟩

lemma smul (a : ℝ) : Prim L (a • w) (a • m) :=
  ⟨h.reg.smul a, by rw [curl_op.const_smul_pi, h.eqn]⟩

end Prim

namespace Play

variable {d : Rigging} {k : ℕ} {j : Part} {l : Leg} {c : Course}
    {u : ℝ} {s : Scan} {f : Pool} {g : Plot}
    (h : Play d k j l c u s f g) (hd : d.OK)
include h

lemma order_two : 2 ≤ c.k :=
  (show 2 ≤ crudeOrder k by unfold crudeOrder; omega).trans h.access.order

lemma order : (1 : ℕ∞ω) ≤ c.k := by norm_cast; exact Nat.le_trans (by decide) h.order_two
variable {t : ℝ} (ht : t ∈ l.I)

section
include ht

lemma prim_pair (i : Bool) :
    Prim d.L (f.w (d.p.pair u i) t) (f.m (d.p.pair u i) t) :=
  ⟨((h.flows.impulse.reg _ (h.access.pair _)).slice _ ht).of_le h.order,
    h.flows.curl_m _ (h.access.pair _) _ ht⟩

lemma prim_tan :
    Prim d.L (dParam f.w u t) (dParam f.m u t) :=
  ⟨((h.flows.impulse.tan _ h.access.turns).slice _ ht).of_le h.order,
    h.flows.curl_var _ h.access.turns _ ht⟩

lemma prim_direct (i : Eye) :
    Prim d.L (i.see d.p fun b => f.w (d.p.pair u b) t)
      (i.see d.p fun b => f.m (d.p.pair u b) t) := by
  cases i
  · exact h.prim_pair ht _
  · exact ((h.prim_pair ht _).sub (h.prim_pair ht _)).smul _

lemma prim_pot {B} (hb : f.Spool d.L u t B) :
    Prim d.L (dParam f.w u t) (pot (dParam f.m u t) B) :=
  ⟨(h.prim_tan ht).reg.add
    ⟨contDiff_diffOp (hf := hb.reg.smooth) grad_op (by norm_num), hb.reg.per.grad⟩, hb.curl_pot⟩

include hd

/-- Small impulse even for the secant. On slower legs, subtract
the same curl-free correction as on the tangent; what's left beyond
that corrected tangent is just a tiny remainder. -/
lemma light_prim (i : Eye) :
    ∃ m, Prim d.L (i.see d.p fun b => f.w (d.p.pair u b) t) m ∧
      ∀ x, ‖m x‖ ≤ 2 * l.fee d.p * d.R t ^ (-1.4:ℝ) := by
  cases hs : l.fast
  · simp only [Leg.fee, hs, Bool.false_eq_true, ↓reduceIte, mul_one]
    cases i with
    | side b =>
      exact ⟨_, h.prim_pair ht b, fun x =>
        ((h.light hs).base _ ht _ (h.access.pair b) x).trans
          (by payfund [h.ok.receipt hd ht])⟩
    | sec =>
      obtain ⟨B, hb, le⟩ := (h.light hs).tan _ ht _ h.access.turns
      have P := (h.prim_direct ht .sec).sub ((h.prim_tan ht).sub (h.prim_pot ht hb))
      rw [sub_self, sub_zero, sub_sub_eq_add_sub, add_sub_right_comm] at P
      refine ⟨_, P, fun x => ?_⟩
      have error := (h.access.error (h.flows.impulse.shot _ ht) x trivial).norm_le
      rw [Pi.add_apply, two_mul]
      exact (norm_add_le ..).trans (add_le_add
        (error.trans (by payfund [h.ok.receipt hd ht])) (le x))
  · refine ⟨_, h.prim_direct ht i, fun x =>
      (h.access.jet (h.flows.impulse.shot _ ht) i x trivial).norm_le.trans ?_⟩
    simp only [Leg.fee, hs, ite_true, (h.quick hs).1, head]
    payfund [h.ok.receipt hd ht]

end

section
include hd

/-! ## Physical far field -/

private lemma inc_reg (b) :
    CxRPer (high k) d.L (s.pt (d.p.pair u b)).w l.I := by
  cases hv : c.vis
  · obtain ⟨_, hs⟩ := (h.driven.euler hv).1
    exact (hs _ (h.access.one _)).reg.mono (h.ok.deep hd hv)
  · obtain ⟨_, _, hs⟩ := (h.driven.viscous hv).1
    exact (hs _ (h.access.one _)).w_reg.mono (h.ok.sub_plan hd)

private lemma valid (b) :
    Split.Valid d.L (splitRadius d) (f.w (d.p.pair u b)) (s.pt (d.p.pair u b)).w l.I where
  pos := by payfund [hd.length_lower]
  radius _ ht := (h.ok.radius_le hd ht).1
  continuousOn :=
    continuousOn_const.div hd.clock.smooth.continuous.continuousOn
      (fun _ ht => (hd.clock.pos (h.ok.whole hd ht)).ne')
  vort := (h.flows.vort.reg _ (h.access.pair _)).toSpatialContDiffOn.of_le h.order
  inc := ((h.inc_reg hd b).cxPer (by payfund [hd.length_lower])).toSpatialContDiffOn.of_le (by
    norm_cast; unfold high; omega)

include ht

private lemma inc_one (q : ℕ) (v : ℝ) (hv : |v| ≤ 1) :
    JetBoundOn q 2 d.p.geom⁻¹ ((s.pt v).w t) univ
      (d.p.P * l.fee d.p * d.R t ^ (-1.3:ℝ)) := by
  cases e : c.vis
  · obtain ⟨_, hs⟩ := (h.driven.euler e).1
    refine ((hs v hv).jet _ (h.ok.deep hd e ht) q).weaken ?_
    change d.p.P * d.R t ^ (-1.3:ℝ) ≤ _
    payfund [l.fee_ge d.p, h.ok.depth_range hd ht]
  · obtain ⟨_, _, hs⟩ := (h.driven.viscous e).1
    exact ((hs v hv).w_jet _ (h.ok.sub_plan hd ht) q).weaken
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.ok.inc_le hd ht) (d.p.pos _).le)

omit h hd ht in
lemma inc_step (p : TierBudgets) (s : Scan) (u t : ℝ) :
    step p (fun b => (s.pt (p.pair u b)).w t) = (s.pt 1).w t - (s.pt 0).w t :=
  step_unit p u (f := fun v => (s.pt v).w t) (s.base.w t) (s.tan.w t) (fun _ => rfl)

private lemma inc_eye (q : ℕ) (i : Eye) :
    JetBoundOn q 2 d.p.geom⁻¹ (i.see d.p fun b => (s.pt (d.p.pair u b)).w t)
      univ (2 * (d.p.P * l.fee d.p * d.R t ^ (-1.3:ℝ))) := by
  cases i with
  | side b =>
    exact (h.inc_one hd ht q _ (h.access.one b)).weaken
      (by payfund [l.fee_ge d.p, h.ok.depth_range hd ht])
  | sec =>
    rw [Eye.see, inc_step, two_mul]
    exact (h.inc_one hd ht q _ (by norm_num)).sub (h.inc_one hd ht q _ (by norm_num))

variable [KernelTheory]

lemma far_split (i : Eye) :
    i.see d.p (fun b => far d s f (d.p.pair u b) t) =
      let w := i.see d.p (fun b => f.w (d.p.pair u b) t)
      i.see d.p (fun b => (s.pt (d.p.pair u b)).w t) +
        (biotSavart d.L w - biotSavart (splitRadius d t) w) := by
  cases i
  · rfl
  · exact (h.valid hd true).secant ht (h.valid hd false) _

/-- Gevrey radius from the tail cutoff. -/
lemma far_jet (cost : KernelCost d.p) (i : Eye) (q : ℕ) :
    JetBoundOn q 2 (farRadius d t) (i.see d.p fun b => far d s f (d.p.pair u b) t)
      univ (l.fee d.p * d.R t ^ (-1.29:ℝ)) := by
  obtain ⟨m, hm, le⟩ := h.light_prim hd ht i
  obtain ⟨hr, hL⟩ := h.ok.radius_le hd ht
  have depth := h.ok.depth_range hd ht
  rw [h.far_split hd ht]
  intro x hx
  have hb := TailBS.jetNorm (x := x) hr hL hm.reg.smooth (fun y _ => le y) q
  rw [hm.eqn] at hb
  refine (((h.inc_eye hd ht q i x hx).shrink ?_).add (hb.shrink ?_)).weaken ?_
  · payfund [depth]
  · unfold splitRadius nearScale
    payfund [depth, TailBS.one_le, cost.tail]
  · payfund [depth, l.fee_ge d.p, TailBS.one_le, cost.tail, h.ok.radius_log hd ht]

/-! ## Back to β, and the role of the velocity defect -/

lemma far_beta (i : Eye) :
    i.see d.p ((input d j l c.vis u s f).far t) =
      fun x => (l.effective d j).beta t x (i.see d.p fun b => far d s f (d.p.pair u b) t) := by
  funext x
  rw [Eye.see_apply]
  exact i.see_beta _ _ _ _ fun b => (h.valid hd b).diff ht

omit [KernelTheory] in
private lemma split {x} (hx : x ∈ (j.chart d).dom) (v : ℝ) (hu : |v| ≤ 1) :
    ∃ e, f.v v t = d.H t + (s.pt v).w t + e + biotSavart d.L (f.w v t) ∧
      JetBoundAt 1 2 (innerRadius d t) e ((j.chart d).F t x) ((d.p.bond 249000)⁻¹) := by
  cases hv : c.vis
  · refine ⟨0, ?_, JetBoundAt.zero.weaken (by payfund [])⟩
    rw [(h.driven.euler hv).2.velocity v, add_zero]; rfl
  · refine ⟨(s.pt v).e t, ?_, ?_⟩
    · rw [(h.driven.viscous hv).2.velocity v]; rfl
    · obtain ⟨_, _, hs⟩ := (h.driven.viscous hv).1
      have near := (j.deck hd).near _ (h.ok.sub ht) _ hx
      exact (((hs _ hu).e_local _ (h.ok.sub_plan hd ht) ((j.chart d).F t x)
          (by rw [Metric.mem_closedBall, dist_zero_right]; payfund [near])).mono
        (by decide) (by norm_num) (by payfund [h.ok.depth_range hd ht])).weaken
          (defect_cost d.p)

lemma velocity {x} (hx : x ∈ (j.chart d).dom) (b : Bool) :
    ‖(l.effective d j).beta t x (f.v (d.p.pair u b) t - d.H t) -
      (l.effective d j).beta t x (biotSavart (splitRadius d t) (f.w (d.p.pair u b) t)) -
      (input d j l c.vis u s f).far t b x‖ ≤ (d.p.bond 248000)⁻¹ := by
  obtain ⟨e, eq, he⟩ := h.split hd ht hx _ (h.access.one b)
  have de := he.smooth.differentiableAt (by simp)
  dsimp only [input]
  erw [(h.valid hd b).error (q := l.effective d j) ht eq de]
  have le := (h.ok.transfer hd ht hx (q := 0) he).norm_le
  rw [map_zero, add_zero] at le
  refine le.trans ?_
  unfold Leg.fee
  split <;> payfund [h.ok.depth_range hd ht]

/-! ## The value bound from Fast physics — then logarithmic interpolation -/

omit h hd ht [KernelTheory] in
private lemma excess {p : TierBudgets} {i : Eye} {a b c : Bool → Graph.Vel}
    {A B C} (ha : ‖i.see p a‖ ≤ A) (hb : ‖i.see p b‖ ≤ B)
    (hc : ∀ v, ‖a v - b v - c v‖ ≤ C) :
    ‖i.see p c‖ ≤ A + B + p.factor * (C + C) := by
  have h := i.norm_see p hc
  rw [Eye.see_sub, Eye.see_sub] at h
  rw [← sub_sub_cancel (i.see p a - i.see p b) (i.see p c)]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add ha hb)) h)

private lemma fast_sup (hf : l.fast = true) {x} (hx : x ∈ j.lit d) (i : Eye) :
    ‖i.see d.p ((input d j l c.vis u s f).far t) x‖ ≤ d.p.T ^ (-0.04:ℝ) := by
  obtain rfl := h.ok.fast hf
  obtain ⟨rfl, u₀, r⟩ := h.quick hf
  have ha := h.access.along i (r.velocity _ ht _ hx)
  have hb := h.access.along i (r.near _ ht _ hx)
  rw [Eye.see_apply]
  exact (excess ha hb (h.velocity hd ht (j.lit_chart hd hx))).trans (by payfund [])

variable (cost : KernelCost d.p)
include cost

lemma label_jet (q : ℕ) (i : Eye) {x} (hx : x ∈ (j.chart d).dom) :
    JetBoundAt q 2 (frameRadius d)
      (fun y => i.see d.p ((input d j l c.vis u s f).far t) (x + axes d t y))
      0 (l.fee d.p ^ 2 * d.R t ^ (-0.28:ℝ)) := by
  have dep := h.ok.depth_range hd ht
  rw [h.far_beta hd ht]
  exact (h.ok.transfer hd ht hx ((h.far_jet hd ht cost i _ _ trivial).shrink
    (by payfund [dep]))).weaken (by payfund [dep, l.fee_ge d.p])

lemma local_beta (q : ℕ) (i : Eye) {x} (hx : x ∈ j.hearth d 0.12) :
    JetBoundAt q 2 (d.p.tierBudget 152000)⁻¹
      (fun y => i.see d.p ((input d j l c.vis u s f).far t) (x + axes d t y))
      0 ((((l.effective d j).c t)^3 * l.M^100)⁻¹) := by
  cases hs : l.fast
  · have hx' := j.lit_chart hd (j.sub (by norm_num) hx)
    refine ((h.label_jet hd ht cost q i hx').shrink (by payfund [])).weaken ?_
    simp only [Frame.c, Leg.effective, Leg.frame, Rigging.frame, Part.chart, Flat.chart,
      Leg.fee, hs, Bool.false_eq_true, ↓reduceIte]
    payfund [h.ok.pace hd hs ht]
  · obtain rfl := h.ok.fast hs
    have lit (y) (hy : y ∈ closedBall 0 (2 * frameRadius d)) :
        x + axes d t y ∈ j.lit d :=
      j.shift hd hx (r := 1) (by norm_num)
        (h.ok.axes_box hd ht x ((mem_closedBall_zero_iff.mp hy).trans (by payfund [])))
    have jet := interp_log (v := d.p.tierBudget 0) (k := q)
      (fun q y hy => recenter (h.label_jet hd ht cost q i (j.lit_chart hd (lit y hy))))
      (by payfund []) (by payfund []) (by
        rw [← d.p.bond_eq]
        change d.p.tierBudget 270000 ^ 2 * d.R t ^ (-0.28:ℝ) ≤ _
        payfund [h.ok.depth_range hd ht])
      (fun y hy => h.fast_sup hd ht hs (lit y hy) i)
    refine (jet.shrink (by payfund [])).weaken ?_
    change _ ≤ ((1:ℝ)^3 * (d.p.T ^ (0.0001:ℝ)) ^ 100)⁻¹
    payfund []

end

/-! ## Viscosity tolls and verification -/

private lemma zeta (hv : c.vis = true) (v : ℝ) (h' : |v| ≤ 1) :
    |(s.pt v).ζ| ≤ d.p.V ^ (-0.001:ℝ) := by
  obtain ⟨_, _, hs⟩ := (h.driven.viscous hv).1
  exact (hs v h').ζ

private lemma lower (hv : c.vis = true) (b) :
    1/4 ≤ 1 + (s.pt (d.p.pair u b)).ζ := by
  have le := (h.zeta hv _ (h.access.one b)).trans
    (by payfund [] : d.p.V ^ (-0.001:ℝ) ≤ 1/2)
  linarith only [(abs_le.mp le).1]

omit h in
private lemma root_lip {x y : ℝ} (hx : 1/4 ≤ 1 + x) (hy : 1/4 ≤ 1 + y) :
    |Real.sqrt (1+x) - Real.sqrt (1+y)| ≤ |x-y| := by
  have one {x : ℝ} (hx : 1/4 ≤ x) : 1/2 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le ((by norm_num : (1/2:ℝ)^2 ≤ 1/4).trans hx)
  have le : 1 ≤ Real.sqrt (1+x) + Real.sqrt (1+y) := by linarith only [one hx, one hy]
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (le.trans (le_abs_self _)))
  rw [← abs_mul, ← sq_sub_sq, Real.sq_sqrt (by linarith only [hx]),
    Real.sq_sqrt (by linarith only [hy]), add_sub_add_left_eq_sub]

private lemma ν (t b) :
    f.ν (d.p.pair u b) = ((input d j l c.vis u s f).root t b / l.V)^2 := by
  cases hv : c.vis
  · rw [(h.driven.euler hv).2.viscosity]
    simp [input]
  · rw [(h.driven.viscous hv).2.viscosity, h.ok.viscous hv, div_pow]
    change d.p.V ^ (-2:ℝ) * _ = Real.sqrt (1 + (s.pt (d.p.pair u b)).ζ) ^ 2 / _
    rw [Real.rpow_neg (by payfund []), Real.rpow_two,
      Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/4).trans (h.lower hv b)), div_eq_mul_inv, mul_comm]

include hd

private lemma viscous (hv : c.vis = true) (t : ℝ) :
    Graph.Both d.p.factor (fun i => (input d j l c.vis u s f).root t i - 1)
      ((l.M ^ 100)⁻¹) ((l.M ^ 100)⁻¹) := by
  rw [hv]
  dsimp only [input, ite_true]
  have m := h.ok.receipt hd h.ok.left
  constructor
  · intro i
    have le := root_lip (h.lower hv i) (y := 0) (by norm_num)
    rw [sub_zero, add_zero, Real.sqrt_one] at le
    exact (le.trans (h.zeta hv _ (h.access.one _))).trans (by payfund [m])
  · rw [sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (root_lip (h.lower hv _) (h.lower hv _))
      (abs_nonneg _)).trans ?_
    rw [← abs_mul]
    change |step d.p (fun i => (s.pt (d.p.pair u i)).ζ)| ≤ _
    rw [step_unit (f := fun v => (s.pt v).ζ) d.p u s.base.ζ s.tan.ζ (fun _ => rfl)]
    exact (abs_sub ..).trans (by payfund [m, h.zeta hv 0 (by simp), h.zeta hv 1 (by simp)])

variable [KernelTheory] {x} (hx : x ∈ j.hearth d 0.15) {cap : ℝ} (hc : cap ∈ capRange d.p)
include hx

private lemma good (cost : KernelCost d.p) :
    (l.setup d j x cap).Good 2 c.vis (input d j l c.vis u s f) where
  root_cont _ := continuousOnR_of_continuousOn continuousOn_const
  far_cont b _ ht _ hy :=
    have sub : (l.setup d j x cap).win 8 ⊆ (j.chart d).dom :=
      (j.shift hd hx (by norm_num)).trans (j.lit_chart hd)
    ((h.valid hd b).cont (q := l.effective d j) ht
      ((j.deck hd).chart.toIsChart.of_subset h.ok.sub) (sub hy)).mono (prod_mono Subset.rfl sub)
  inviscid hv := by rw [hv]; intros; rfl
  viscous hv t _ := h.viscous hd hv t
  far _ ht b _ hy q := h.local_beta hd ht cost q (.side b) (j.shift hd hx (by norm_num) hy)
  delta _ ht _ hy q := h.local_beta hd ht cost q .sec (j.shift hd hx (by norm_num) hy)

include hc

private lemma actual :
    (l.setup d j x cap).Actual (input d j l c.vis u s f) (hist d.p g u) := by
  have box6 : box x (j.width d) 6 ⊆ j.lit d := j.shift hd hx (by norm_num)
  have box5 : box x (j.width d) 5 ⊆ j.lit d := j.shift hd hx (by norm_num)
  have cost : c.A ≤ Real.exp cap := by payfund [h.access.cost.1, h.access.cost.2, cap_lo hc]
  intro b
  have hit := h.access.pair b
  refine ⟨g.body f d.H (d.p.pair u b),
    h.works.eqns _ hit _ _ _ box6 _ .rfl,
    fun t _ => h.ν t b,
    fun t ht y hy => ?_,
    fun t ht y _ => ?_,
    fun t ht y => ?_,
    fun t ht y hy => h.size _ hit _ ht _ (box5 hy),
    fun t ht => (((h.works.gs _ ht).base _ hit).order h.order_two).subset box5 |>.weaken cost⟩
  · exact (h.velocity hd ht (j.lit_chart hd (box6 hy)) b).trans
      (by change _ ≤ Real.exp (-4 * cap); payfund [cap_lo hc, cap_hi hc])
  · change ‖(0:R3)‖ + ‖(0:R3)‖ ≤ _
    rw [norm_zero, add_zero]
    exact mul_nonneg (h.ok.scales hd ht).m_pos.le (Real.exp_pos _).le
  · have hj := ((h.flows.vort.shot _ ht).base _ hit y trivial).weaken cost
    have dd := hj.fderiv_le zero_lt_one ((by decide : 1 ≤ 2).trans h.order_two)
    rw [div_one] at dd
    exact ⟨hj.norm_le, dd⟩

end Play

theorem admissionTheory [KernelTheory] : AdmissionTheory where
  admitLeg k C := by
    filter_upwards [kernelCost, stair C] with p cost st
    rintro d rfl hd j l c u s f g h x hx cap hc
    exact ⟨h.ok.setup_ok hd st hx hc, fun _ ht => h.ok.eulerScales hd ht,
      h.good hd hx cost, h.actual hd hx hc⟩

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
