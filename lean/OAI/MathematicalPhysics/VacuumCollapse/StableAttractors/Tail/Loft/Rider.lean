module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Keel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Quilt

/-!
# Upgrade: final estimates and assembly

After the local estimates and the
generic patch calculus, finish off the nonlinear and linear estimates,
with a clear nonlinear solution if available. Also obtain the interior
regularity needed for the larger-wedge trick. Includes the subsidiary wave.
The actual through-axis consequences are derived in Stripe.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

variable {c : Config} [c.Ready] {B : Loft c}

variable {P : Room B} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)}
variable {k : ℕ∞} {L : ℋ ℝ} {y : ℋ (X 4)} {z : P.pool.Spot}
variable {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)}

/-! ## Nonlinear -/

namespace Good
open scoped Source.Config
variable (h : B.Good)
include h

lemma cusp_base : B.unit.Patches 1 (Source.m B.b) B.p.cusp 0 := by
  apply h.unit_scene.pulse_patch
  · intro y hy
    simpa [unit, plain] using! h.chart.cusp_sym hy
  · intro y hy hl
    exact (h.lower_silent hy hl).mono fun g => g.self_of_nhds

/-- Output for either the repair or (with the larger-wedge trick) the actual solution.
In the second estimate the subtracted cusp is always computed using the actual solution. -/
lemma smooth_base {q : ℋ TenF}
    (hg : ∀ y : ℋ (X 4), B.Closed univ y → UCAt ⊤ q (B.p.phi y))
    (he : ∀ y : ℋ (X 4), B.Open univ y → Ev (q =ᶠ[𝓝 (B.p.phi y)] B.p.g)) :
    WSmooth B.G B.D univ 1 (Source.m B.b) (q ∘ B.p.phi) ∧
      WSmooth B.G B.D univ 1 (order c) (q ∘ B.p.phi - B.p.cusp) := by
  have cusp := h.cusp_base.smooth h.unit_scene
  suffices p : B.unit.Patches 1 (order c) (q ∘ B.p.phi - B.p.cusp) B.M from
    ⟨h.restore (p.smooth h.unit_scene) cusp, p.smooth h.unit_scene⟩
  rw [← bill_one univ 1 (B := B)]
  refine h.unit_scene.deliver h.prep h.sharp ?_ ?_ ?_
  · intro y _
    simpa only [bill, unit, plain, one_pow, mul_one] using! h.M_sym y
  · intro y hy
    exact uc_sub ((hg y hy).comp h.chart.phi.uc) (cusp.ucAt h.sound hy)
  · intro y hy
    evt [he y hy, h.through_phi (y := y)] with g t
    exact ((g.comp_tendsto t).sub (EventuallyEq.refl _ _)).sub (EventuallyEq.refl _ _)

lemma regular_clear (hg : ∀ y : ℋ (X 4), B.Closed univ y → UCAt ⊤ B.p.g (B.p.phi y)) :
    Clear B.G B.b B.D B.p := by
  obtain ⟨g, t⟩ := h.smooth_base hg fun _ _ => Ev.all (EventuallyEq.refl _ _)
  exact ⟨h.full_slots, g, t, h.cusp_base.pure h.unit_scene⟩

lemma smooth_ext : WSmooth B.G B.D univ 1 (Source.m B.b) (B.ext B.p.g ∘ B.p.phi) :=
  (h.smooth_base h.warm.smooth (fun _ => h.ext_germ _)).1

/-- Re-enter the warm estimates of Loft, now with additional control of the background. -/
lemma fresh : B.Fresh where
  slots := h.full_slots
  low y hy := by
    have hb : ((k c + 20 : ℕ) : ℝ) ≤ Source.m B.b := by budget c [h.m_range.1] [k]
    have q := h.to_lab (h.smooth_ext.raw h.sound hb (h.open_closed hy)) .refl
    push_cast at q
    exact q.congr ((h.ext_germ B.p.g hy).mono fun g => g.symm)
  high y hy js hj := by
    have hb : js.length ≤ Source.m B.b := by budget c [hj, h.m_range.1]
    have d := h.aligned_pds (f := B.ext B.p.g) h.smooth_ext js hb
    obtain ⟨_, hp⟩ := Patch.of_smooth h.unit_scene.slow d
    have hy' := h.open_closed hy
    exact (h.to_lab (h.unit_scene.tier hp hy' (.high (sub_nonneg.mpr hb)))
      (h.isotropic hy')).congr ((h.ext_germ B.p.g hy).mono fun g => pds_congr_ev js g.symm)

end Good

omit [c.Ready] in
lemma Scene.priced (h : Scene P) (hw : Envelope B.G B.b.κ P.I w) : B.Prices P.I P.R w :=
  ⟨h.time, h.large, hw⟩

/-! ## Subsidiary upgrade

`labAux` is the external source, i.e. operator of the lab equation applied to
the field, then pulled back by composition. Around open spots the only difference
with applying the wave operator to the pure remainder `rv` is the operator
applied to the regular piece (`edge`). Subtract the latter in two steps,
via the regular comparison `normal`. -/

abbrev labAux (B : Loft c) (g : ℋ VecF) : ℋ VecF := B.p.law.cF B.p.g g ∘ B.p.phi

structure Brace (P : Room B) (w : ℋ (ℝ → ℝ)) (field : ℋ VecF) : Prop
    extends Scene P where
  envelope : Envelope B.G B.b.κ P.I w
  warm_aux : B.Warm P.I P.R w field
  prepared : B.Prep P.I P.R w (auxHigh c) (B.rv field)
  receipt : Prepaid P w (auxOrder c) (B.labAux field)

abbrev normal (B : Loft c) (f : ℋ VecF) : ℋ VecF :=
  B.desk.cF B.M (B.regular f)

abbrev edge (B : Loft c) (f : ℋ VecF) : ℋ VecF :=
  B.desk.cF B.p.G (B.regular f)

namespace Brace

variable {f : ℋ VecF} (h : Brace P w f)
include h

lemma base (z : P.pool.Spot) :
    B.G.Sym ⊤ (B.regular f) z.y (fun _ => P.R) (w z.t) :=
  regular_sym h.toGood h.warm_aux h.pay (y := z.y) z.time

lemma iceAux (z : P.pool.Spot) :
    Ev (B.labAux f =ᶠ[𝓝 z.y] B.ice.cF B.p.g f ∘ B.p.phi) := by
  evt [h.quiet (h.focus_cv z), h.through_phi (y := z.y)] with g t
  filter_upwards [t.eventually g] with y hy using hy.2.2.2 _

lemma normal_under (hz : z.Open) (hl : B.Under z.y) :
    Ev (B.labAux f =ᶠ[𝓝 z.y] B.normal f) := by
  have hy := inside z hz
  evt [h.iceAux z, h.lab_M, h.cancel (B.rep f),
    h.under_actual B.p.g hy hl, h.under_actual f hy hl, h.through_phi (y := z.y)] with e m q g a t
  unfold normal Wedge.Desk.cF regular
  rw [m, q]
  exact e.trans ((c_congr g a B.ice).symm.comp_tendsto t)

lemma source (hz : z.Open) : z.At ⊤ (B.labAux f - B.normal f) (fee z (auxOrder c) w) := by
  refine h.receipt.balance h.toScene ?_ (fun _ _ => Ev.all (EventuallyEq.refl _ _))
    (fun r _ => ?_) (fun _ => h.normal_under) z hz
  · unfold auxOrder
    linarith only [order_lo (c := c)]
  · have q := Shell.sym_freeze ((h.hard_cribs r).regular_cF (h.hard r 1) (h.base r))
    apply q.mono
    change B.G.Dom (_ * P.R ^ 2) _
    dominance only [h.large, r_big (c := c)]

lemma error (hz : z.Open) : z.At ⊤ (B.edge f - B.normal f) (fee z (auxOrder c) w) := by
  have bg : z.At ⊤ (B.regular f) (w z.t) := h.regular_at z (h.base z)
  have T := h.hard z 1
  have bs := T.shifts (k := ⊤) (spot_lift (z := z) (bg.lower le_top) 1)
  have g := h.actual hz
  have q := (h.hard_cribs z).diff_cF T g.hard_chips (chip_small z) bs
  apply (hard_freeze (f := B.edge f - B.normal f) q).mono
  change B.G.Dom (_ * (_ * (P.R / z.d) ^ 2)) _
  unfold chip fee auxOrder
  dominance only [z.d_pos, d_small z, h.large, r_big (c := c)]

lemma rhs (hz : z.Open) : z.At ⊤ (Pool.lhs (B.desk.cWave B.p.G) (B.rv f))
    (fee z (auxOrder c) w) := by
  refine (barter (h.error hz) ?_).mp (h.source hz)
  have v := h.actual hz
  evt [h.aligned z.y, v.cut, (h.base z).uc 2 le_top, h.prepared.reg (inside z hz),
    h.iceAux z, h.lab_G, h.cancel f] with a t b r i g k
  filter_upwards [a, t, b.ev (by simp), r, i] with y ay ty by' ry iy
  have s : f ∘ B.p.phi = B.regular f + B.rv f := by simp [rv]
  have d := split_c ay ty (by simpa using by') ry s
  rw [Wedge.Desk.cF, g, k] at d
  simp only [edge, Pi.sub_apply, iy.trans d]
  rw [sub_right_comm, add_sub_cancel_right]

lemma fly : Sharp P w (auxOrder c) (B.rv f) :=
  h.boost aux_range h.envelope h.prepared
    (fun _ hz => (h.actual hz).model_c)
    h.rateC (fun _ hz _ _ => (h.rhs hz).lower le_top)

lemma patch : P.Patches (bill P w) (auxOrder c) (B.ext f ∘ B.p.phi) (B.regular f) := by
  refine h.deliver h.prepared h.fly (fun y ht =>
    (regular_sym h.toGood h.warm_aux h.pay (y := y) ht).mono (h.pay_bill_self w _))
    (fun y hy => (h.warm_aux.smooth y hy).comp h.chart.phi.uc) ?_
  intro y hy
  evt [h.ext_germ f hy, h.through_phi (y := y)] with e t
  exact (e.comp_tendsto t).sub (EventuallyEq.refl _ _)

end Brace

/-! ## Linear -/

/-- Setting for metric-linear boost. Obtained from the History hypotheses; additionally
we assume the base upgraded (Clear) for the full linear conclusion. -/
structure Kick (P : Room B) (w : ℋ (ℝ → ℝ)) (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) : Prop
    extends B.Pilot P.I P.R w u x, Scene P where
  speed : Ev (u.speed = 0)
  receipt : Prepaid P w (order c) (u.force ∘ B.p.phi)

lemma Kick.prepared (h : Kick P w u x) : B.Prep P.I P.R w (high c) (B.dv u x) :=
  h.prepare h.speed

lemma Scene.kick (hs : Scene P) (hw : Envelope B.G B.b.κ P.I w)
    (hx : History B.G B.D B.p P.I w u x)
    (hf : Prepaid P w (order c) (u.force ∘ B.p.phi)) :
    Kick P w u x where
  toScene := hs
  primed := hs.fresh
  prices := hs.priced hw
  paid_in := hf.input hs (by linarith only [order_lo (c := c)])
  speed := hx.speed
  line := ⟨hx.lin, hx.slots, hx.g, hx.snap⟩
  cue t ht :=
    ⟨hs.toGood, hx.profile t ht, hx.contained, hx.fits, hx.valid, by
      evrw [hx.speed]; exact .zero⟩
  receipt := hf

namespace Kick
variable (h : Kick P w u x)
include h

/-- At each open spot we can apply the linear replay argument. -/
lemma swing (hz : z.Open) :
    Swing P z (w z.t * P.R ^ c.r) u x (B.rep x.g) where
  toActual := h.actual hz
  cue := h.cue_extra z.time
  speed := h.speed
  seats := h.slots_var z.time
  base y hy := by
    have e : Ev (B.p.phi y 0 = z.t) := hy.time
    have q := h.relief.rep (B.p.phi y) (by evrw [e]; exact z.time)
    evrw [e] at q
    exact q.mono (h.prices.extra _)
  coherent := h.coherent z.time
  reg := h.prepared.reg (inside z hz)

lemma force (hz : z.Open) : Ev (B.invoice x =ᶠ[𝓝 z.y] u.force ∘ B.p.phi) := by
  have hj := inside z hz
  unfold Open at hj
  evt [h.quiet (h.focus_cv z), h.line.lin, h.through_phi (y := z.y),
    hj, h.prices.past, h.wedge] with q g t j p d
  filter_upwards [t.eventually q,
    (continuous_apply 0).continuousAt.eventually (p.1.mem_nhds j.1),
    mem_interior_iff_mem_nhds.mp j.2] with y q a b
  exact (q.2.2.1 x.g).symm.trans (g.wave ⟨y, ⟨by rwa [d], a⟩, rfl⟩)

/-- The equation itself, with subtraction of the regular comparison `credit`. -/
lemma fund (hz : z.Open) :
    z.At ⊤ (B.invoice x - B.credit x (B.rep x.g)) (fee z (order c) w) := by
  refine h.receipt.balance h.toScene (by linarith) (fun _ => h.force) (fun r hr => ?_)
    (fun r hr hl => ?_) z hz
  · apply (h.swing hr).credit_sym.mono
    unfold Swing.pc
    dominance only [h.large]
  · have hy := inside r hr
    exact h.credit_eq (h.actual hr).eqn
      (h.under_actual B.p.g hy hl) (h.under_actual x.g hy hl)

/-- RHS for pure remainder equation: difference of the above and the replay error `due`. -/
lemma rhs (hz : z.Open) :
    z.At ⊤ (Pool.lhs (B.desk.eWave B.p.G) (B.dv u x)) (fee z (order c) w) := by
  exact ((h.swing hz).balance (by
    unfold claim fee
    dominance only [h.large])).mp (h.fund hz)

lemma dv_sharp : Sharp P w (order c) (B.dv u x) :=
  h.boost range h.prices.envelope h.prepared
    (fun _ hz => (h.actual hz).model_e) h.rateE
    (fun _ hz _ _ => (h.rhs hz).lower le_top)

end Kick

/-! ### Representatives of the linear variation

Here the base solution itself has already been upgraded.
To get results through the boundary we can take any lab
representative smooth on the punctured part and differentiable
on the ray. This covers both the actual solution (when solving
in a larger wedge) and the repair. -/

structure Rep (B : Loft c) (I : ℋ (Set ℝ)) (x : ℋ (Run c ℝ)) (q : ℋ TenF) : Prop where
  smooth (y : ℋ (X 4)) : B.Closed I y → UCAt ⊤ q (B.p.phi y)
  ray : Ev (∀ t ∈ I, DifferentiableAt ℝ q (B.p.ray t))
  agrees : Ev (EqOn q x.g B.p.domain)

/-- The moving-chart correction term. -/
def shift (B : Loft c) (x : ℋ (Run c ℝ)) : ℋ TenF :=
  fun y => ∑ i, Axes.coord i (B.p.displace x y) • pd i B.p.g (B.p.phi y)

variable {q : ℋ TenF}

namespace Kick
variable (h : Kick P w u x)
include h

lemma repair : B.Rep P.I x (B.ext x.g) where
  smooth := h.relief.smooth
  ray := by
    evt [h.repair_domain.1, h.time, h.line.lin] with d t g
    intro s hs
    exact (d.con t (f := x.g) (fun z hz => g.reg.g z ((Play.Charts.lab _).mpr hz))
      _ (by simpa [Play.ray_time])).diff one_W
  agrees := h.agree _

lemma actual_rep (hq : ∀ y : ℋ (X 4), B.Closed P.I y → UCAt ⊤ x.g (B.p.phi y)) :
    B.Rep P.I x x.g :=
  ⟨hq, h.dx_ray, Ev.all (fun _ => rfl)⟩

lemma var_slot (t : ℋ ℝ) (ht : Ev (t ∈ P.I)) :
    B.G.Sym ⊤ x.slots t (fun _ => P.R) (bill P w t) :=
  (h.slots_var ht).mono (h.pay_bill w _)

variable (hc : Clear B.G B.b B.D B.p) (r : B.Rep P.I x q)

include hc in
lemma shift_est (hy : B.Closed P.I y) (t : Tier P y (Source.m B.b - 1) k L) :
    B.G.Sym k (B.shift x) y (fun _ => L) (bill P w (y 0)) := by
  have a := (h.chart.displace_sym (y := y) h.pay (h.var_slot _ hy.time_in)).cost
    (fun _ => h.raise t hy)
  apply Sym.sum
  intro i _
  obtain ⟨_, p⟩ := Patch.of_smooth h.slow (h.aligned_first (I := P.I) hc i)
  simpa using! ((a.lower le_top).coord i).smul (h.tier p hy t)

section
open scoped VDom
include r

lemma cusp_germ (hy : B.Closed P.I y) :
    Ev (B.p.linCusp u (substitute x q) =ᶠ[𝓝 y] dcusp B.p u x) :=
  h.dcusp_substitute r.ray r.agrees hy

lemma cusp_patch :
    P.Patches (bill P w) (Source.m B.b) (B.p.linCusp u (substitute x q)) 0 := by
  apply h.pulse_patch
  · intro y hy
    apply Sym.congr _ (h.cusp_germ r hy)
    exact (h.dcusp_bound h.speed hy).mono (by vdom [h.pay_bill w (y 0)])
  · intro y hy hl
    evt [h.cusp_germ r hy, (h.cue _ hy.time_in).lower_dcusp (x := x) hy hl h.speed] with e d
    exact (e.trans d).self_of_nhds

lemma carry_rep (hy : B.Closed P.I y) :
    Ev (B.p.linG (substitute x q) =ᶠ[𝓝 y] carry B.p x B.p.g q) :=
  h.linG_germ hy ((r.smooth y hy).lower le_top)

lemma aligned_rep (hy : B.Closed P.I y) :
    Ev (B.p.linG (substitute x q) =ᶠ[𝓝 y] (q ∘ B.p.phi + B.shift x)) := by
  evt [h.carry_rep r hy] with e
  unfold carry at e
  simp_rw [fderiv_eq_sum] at e
  exact e

lemma lab_expr (hy : B.Closed P.I y) :
    Ev (q ∘ B.p.phi =ᶠ[𝓝 y] B.p.linG (substitute x q) - B.shift x) := by
  evt [h.aligned_rep r hy] with e
  filter_upwards [e] with z e
  exact (eq_sub_iff_add_eq.mpr e.symm)

include hc in
/-- `Sharp` → patch, applied to the linear remainder. Here the improved nonlinear
regularity `hc` enters, for the correction term at the punctured boundary. -/
lemma tail_patch :
    P.Patches (bill P w) (order c) (B.p.linTail u (substitute x q)) (B.dM x) := by
  refine h.deliver h.prepared h.dv_sharp
    (fun y ht => (h.dM_sym (y := y) ht).mono (h.pay_bill w _)) ?_ ?_
  · intro y hy
    have s := ((r.smooth y hy).comp h.chart.phi.uc).add
      (h.shift_est hc hy (.high h.after)).uc
    exact uc_sub (s.congr (h.aligned_rep r hy))
      ((h.cusp_patch r).uc h.slow hy.time_in (hy.mono (·.2)))
  · intro y hy
    have hz := h.open_closed hy
    evt [h.carry_rep r hz, h.cusp_germ r hz, r.agrees, hy, h.interior_iff,
      h.through_phi (y := y)] with e d eq hy o t
    have a : carry B.p x B.p.g q =ᶠ[𝓝 y] carry B.p x B.p.g x.g := by
      filter_upwards [t.eventually (mem_interior_iff_mem_nhds.mp ((o y).mpr hy.2))]
        with z hz using congrArg (· + _) (eq hz)
    exact ((e.trans a).sub d).sub (EventuallyEq.refl _ _)

end

include hc

lemma lab_low (hy : B.Closed P.I y) :
    B.G.Sym (hem c + 1) (B.ext x.g ∘ B.p.phi) y (fun _ => P.R) (bill P w (y 0)) := by
  have l := h.paid.trans (sub_le_self _ zero_le_one)
  have cu := h.tier (h.cusp_patch h.repair) hy (.low l)
  have g := (h.tier (h.tail_patch hc h.repair) hy (.low (l.trans h.order_gt))).add cu
  simp only [Play.linTail, Pi.sub_apply, sub_add_cancel] at g
  simpa using! (g.sub (h.shift_est hc hy (.low h.paid))).congr (h.lab_expr h.repair hy)

end Kick

lemma Kick.linClear (h : Kick (B.plain I) w u x)
    (hc : Clear B.G B.b B.D B.p) (r : B.Rep I x q) :
    LinClear B.G B.b B.D B.p I w u (substitute x q) := by
  have cu := h.cusp_patch r
  have tail := h.tail_patch hc r
  rw [bill_one] at cu tail
  have t := tail.smooth h.toScene
  have g := h.restore t (cu.smooth h.toScene)
  have slot (z : ℋ ℝ) (hz : Ev (z ∈ I)) : B.G.Sym ⊤ x.slots z 1 (w z) := by
    simpa only [bill, plain, one_pow, mul_one] using! h.var_slot z hz
  refine ⟨slot, g, t, cu.pure h.toScene, ?_⟩
  have g' := g.lower h.sound (w' := w) (fun _ _ => .refl) (sub_le_self _ zero_le_one)
  have hv : WSmooth B.G B.D I w (Source.m B.b - 1) (B.p.displace x) :=
    .of_regular fun _ hy => h.chart.displace_sym .refl (slot _ (hy.mono (·.1)))
  have adv : WSmooth B.G B.D I w (Source.m B.b - 1) (B.shift x) :=
    h.smooth_eval (d := fun i => pd i B.p.g ∘ B.p.phi) h.after hv (h.aligned_first hc)
  exact h.smooth_germ h.time (g'.sub adv) (fun _ hy => h.lab_expr r hy)

lemma Good.smooth_case (h : B.Good) (hw : Envelope B.G B.b.κ I w)
    (hx : History B.G B.D B.p I w u x)
    (hf : WSmooth B.G B.D I w (order c - 1) (u.force ∘ B.p.phi)) :
    Kick (B.plain I) w u x := by
  have hs := h.plain_scene hx.past
  obtain ⟨_, hp⟩ := Patch.of_smooth hs.slow hf
  exact hs.kick hw hx ⟨_, _, Ev.all (fun _ => rfl), hp⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
