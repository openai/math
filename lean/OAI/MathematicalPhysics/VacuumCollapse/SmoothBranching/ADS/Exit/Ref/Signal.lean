module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref.Orbit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# The probe's odd-fluence signature

This proves `SignalAPI` (`makeSignal`). This is in the service of
ADS aprobe (especially ap6): capture the asymmetry in
the packet and control all other contributions to **odd**
fluence, including those of a possibly radiating tail.

## Mechanics

* `Flight.compare`: straight Gronwall along generators in the
  compact orbit description; compare states, compare derivatives
  of news. Initial-value estimates work in either direction.
* Reach the packet: compare to the baseline model. Get very good,
  cubic agreement by the start of packet. Also, *across* mirror
  labels one has cubic agreement on that pre-packet interval
  (`Experiment.pre`, `pre_fluence`), by driving the reflected
  path (one can use the start of packet to anchor the news,
  rather than verifying mirror parity of every rim quantity).
* On packet: beat reading `heard_beat`. Again compare to baseline.
  Use exact linearity in the curvature and Taylor in the connection
  (`response_law`). The curvature difference accounts for
  the beat itself. The connection difference needs to be controlled
  only in primitive, since it enters (to first order) multiplied
  by a slowly varying linear coefficient (`response`). Use a
  simple corrected Gronwall (`muted`). Baseline news is absent here:
  the fluence is that of the beat, with small error.
* Coarse mirror agreement of orbits globally, cubic on the
  off-belt labels, just from straight Gronwall as before.
  This gives the initial tip comparisons `tip_gap`, `tip_gap_far`.

## The tail comparison

1. Use the off-belt comparisons to obtain cubic agreement at the tip
   for *all* labels, **modulo bottom-slot shifts**. This is because
   the tip data, apart from bottom slots, come from a fixed number of
   shared parameters (`alignment` etc.). So we can interpolate
   from just two off-belt labels (`align_gap`).
2. Implement projective reparametrization by a tilt of tractor data
   along an individual generator. This gives another approximate
   solution of the same orbit system (`Clock.Setting.run_clock`):
   same fields, shifted ticks. This saves having to identify changes
   to a whole smooth family of tail charts.
3. The reparametrization and tilt account precisely for the bottom-slot
   freedoms (`choose_clock`). Thus the tilted orbit (first label) and
   reflected orbit (second label) have cubic tip agreement in *all*
   variables. Then compare these orbits from the tip back up the tail,
   using cubic mirror defect near the second orbit. We don't need
   such low defect at reindexed ticks, which may have left the tail.
4. Use that projective reparametrization preserves fluence up to
   moving endpoints; the transition at the packet costs cubic because
   news there is small (`tail` here, `Projective.compare` in `Flow`).
   This completes the comparison without needing to synchronize
   antipodal Bondi times deep in the tail.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open _root_.Filter _root_.Set Cartan Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Signal

variable {M : Model} {ρ σ : ℝ} {z : Depth} {f : Hy Rig} {x : Hy (V 3)}
variable {s u v a : Hy ℝ}

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {q r : Hy (ℝ → E)} {p : Hy (ℝ → G)}

lemma Trail.prod (h : Trail u v q) (k : Trail u v p) :
    Trail u v (fun t => (q t, p t)) :=
  fun t ht => filter_all _ => (¡(h t ht)).prodMk ¡(k t ht)

lemma Trail.prod_der (h : Trail u v q) (k : Trail u v p) (hs : In u v s) :
    Ev (deriv (fun t => (q t, p t)) s = (deriv q s, deriv p s)) :=
  filter_all _ => ((¡(h.diff hs)).hasDerivAt.prodMk (¡(k.diff hs)).hasDerivAt).deriv

lemma Trail.follow [CompleteSpace E] (h : Trail u v q) (k : Trail u v r) (len : v - u ≲ 1)
    (init : Gap a (q u) (r u))
    (d : ∀ t : Hy ℝ, In u v t → Gap a (deriv q t) (deriv r t))
    (hs : In u v s) : Gap a (q s) (r s) :=
  gap_of ((h.sub k).gronwall_const len init.cost (fun t ht =>
    (norm_eq (h.sub_der k ht)).1.trans ((d t ht).cost.trans (by ugrow []))) s hs)

lemma Trail.clm (L : E →L[ℝ] G) (h : Trail u v q) : Trail u v (fun t => L (q t)) :=
  fun t ht => filter_all _ => L.contDiff.contDiffAt.comp _ ¡(h t ht)

end

/-! ### Comparisons of driven generators -/

/-- A flight on a segment; packages the orbit bounds and ODEs used here. -/
structure Flight (z : Depth) (u v : Hy ℝ) (y : Hy (ℝ → Y))
    (P : Hy (ℝ → News)) (k : Hy (ℝ → Sound)) : Prop where
  path : Trail u v y
  wave : Trail u v P
  tick {s : Hy ℝ} : In u v s → In 0 1 s
  fit {s : Hy ℝ} : In u v s → Fit (y s)
  bdd {s : Hy ℝ} : In u v s → Bdd (k s)
  ready {s : Hy ℝ} : In u v s → Ready (k s).1
  follows {s : Hy ℝ} : In u v s → Gap z.R⁻¹ (deriv y s, deriv P s) (drive (s, k s, y s))

abbrev arc (M : Model) (f : Rig) := orbit false M f

lemma Fine.flight (h : Fine M ρ z f) (unit : Ev (rad x = 1)) (hu : In 0 1 u) (hv : In 0 1 v) :
    Flight z u v (arc M f x) (half M f x) (sound M f x) :=
  have hx := Angle.unit unit
  ⟨(h.trail hx false).cut hu hv, (h.trailP hx).cut hu hv, fun hs => hs.trans hu hv,
    fun hs => h.fit hx (hs.trans hu hv) false, fun hs => h.soundCost hx (hs.trans hu hv),
    fun hs => h.ready hx (hs.trans hu hv), fun hs =>
      have i := hs.trans hu hv
      (h.toCalm.residual hx i false).prod (h.half_residual unit i false)⟩

namespace Flight

variable {y y' : Hy (ℝ → Y)} {P P' : Hy (ℝ → News)} {k' : Hy (ℝ → Sound)}

lemma easy (h : Flight z u v y' P' k') (hs : In u v s) :
    Easy drive (s, k' s, y' s) :=
  easy_drive (.real (h.tick hs).tick_cost) (h.bdd hs).fst (h.bdd hs).snd (h.ready hs) (h.fit hs)

lemma length (h : Flight z u v y' P' k') : v - u ≲ 1 :=
  ((h.tick .stop).bound (h.tick .start)).trans (.const _)

/-- Compare paths if the initial state and driving fields agree. The
fields can be compared just at the second position. -/
lemma compare (h : Flight z u v y P (fun s => hear f (y s).p)) (w : Flight z u v y' P' k')
    (pay : z.R⁻¹ ≲ a) (init : Gap a (y u) (y' u))
    (along : ∀ s : Hy ℝ, In u v s →
      Easy (hear f) (y s).p ∧ Gap a (hear f (y' s).p) (k' s))
    (hs : In u v s) :
    Gap a (y s) (y' s) ∧ Gap a (deriv P s) (deriv P' s) := by
  have step {t b : Hy ℝ} (ht : In u v t) (ba : a ≲ b) (yc : Gap b (y t) (y' t)) :
      Gap b (deriv y t, deriv P t) (deriv y' t, deriv P' t) := by
    have kc : Gap b (hear f (y t).p) (k' t) := by
      by_cases tiny : b ≺ 1
      · obtain ⟨e, g⟩ := along t ht
        have c := yc.fst.fst.symm.cost
        exact ((e.lip (c.trans_strict tiny)).symm.mono c).trans (g.mono ba)
      · exact gap_of (((h.bdd ht).sub (w.bdd ht)).cost.trans (by ugrow [tiny]))
    have c := (Compare.refl.prod (kc.prod yc)).map (h.easy ht) (w.easy ht)
    exact (((h.follows ht).mono (pay.trans ba)).trans c).trans
      ((w.follows ht).symm.mono (pay.trans ba))
  have yc : Gap a (y s) (y' s) := by
    refine gap_of ((h.path.sub w.path).gronwall_const h.length init.cost ?_ s hs)
    intro t ht
    exact (norm_eq (h.path.sub_der w.path ht)).1.trans
      (step ht (by ugrow []) (gap_of (by ugrow []))).fst.cost
  exact ⟨yc, (step hs .rfl yc).snd⟩

end Flight

/-! ### The experiment -/

variable {c d : ℝ} {ζ b : Hy ℝ}

/-- All hypotheses for reading the signal. -/
structure Experiment (M : Model) (ρ σ : ℝ) (z : Depth) (f : Hy Rig) (c d : ℝ)
    (a ζ b : Hy ℝ) : Prop extends Sent M z f c d a ζ b where
  field : Fine M ρ z f
  base : Fine M σ z M.f

namespace Experiment

variable (w : Experiment M ρ σ z f c d a ζ b)
include w

lemma left : Bulk c := .fixed w.cuts.1 (w.cuts.2.1.trans w.cuts.2.2).le
lemma right : Bulk d := .fixed (w.cuts.1.trans w.cuts.2.1) w.cuts.2.2.le

lemma cube : z.R⁻¹ ≲ a ^ 3 := w.sizes.1
lemma tolerates : a ^ 3 ≲ ζ := by ugrow [w.sizes, w.small]
lemma tolerates_pay : z.R⁻¹ ≲ ζ := w.cube.trans w.tolerates

lemma packet_times (hs : In d c s) : Ev (s ∈ Icc c d) :=
  hs.symm.icc (.of_forall w.cuts.2.1.le)

variable (ux : Ev (rad x = 1))
include ux

/-- Baseline quietude on the packet. -/
lemma silence (hs : In d c s) : Ev (half M M.f x s = 0) :=
  filter_all _ => w.quiet x ¡ux s ¡(w.packet_times hs)

/-- Comparison down to the packet. -/
lemma reach :
    Gap (a ^ 3) (arc M f x d) (arc M M.f x d) ∧ ‖half M f x d‖ ≲ a ^ 3 := by
  have hx := Angle.unit ux
  have h := w.field.flight ux .stop w.right.tick
  have k := w.base.flight ux .stop w.right.tick
  have init := Rim.matched (a := a ^ 3) w.field.toCalm w.base w.matched hx false
  have cmp {s : Hy ℝ} (hs : In 1 d s) :=
    h.compare (f := f) k w.cube init.1.gap (fun s hs =>
      ⟨w.field.easy (w.field.point_post hx (h.tick hs)),
        gap_of ((w.packet x ux).pre s (hs.symm.icc (.of_forall w.cuts.2.2.le)))⟩) hs
  exact ⟨(cmp .stop).1, ((h.wave.follow k.wave h.length init.2.gap
    (fun _ hs => (cmp hs).2) .stop).trans (.of_eq (w.silence ux .start))).size⟩

end Experiment

/-! ### Packet response -/

/-- Total input. -/
def inlet (M : Model) (f : Rig) (x : V 3) (s : ℝ) : Input :=
  (s, sound M f x s, arc M f x s)

/-- Connection input direction. -/
def plug : Fiber →L[ℝ] Input :=
  (0 : Fiber →L[ℝ] ℝ).prod (((ContinuousLinearMap.id ℝ Fiber).prod 0).prod 0)

/-- Probe field evaluated at baseline position. -/
abbrev seat (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  hear f (point M M.f x s)

def knock (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  seat M f x s - sound M M.f x s

abbrev pulse (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  Signal.read M.line M.f (tx s x) (knock M f x s).2

def response (M : Model) (x : V 3) (s : ℝ) :=
  fderiv ℝ drive (inlet M M.f x s)

/-- Linearization of the drive in the field slots only.
Use exact linearity for the curvature part; freeze first the
position and state, then the connection. -/
lemma response_law {k k' : Hy Sound} {y : Hy Y}
    (e : Easy drive (s, k, y)) (tiny : a ≺ 1) (cost : Gap a k' k) :
    Gap (a ^ 2)
      (drive (s, k', y) - drive (s, k, y) - (0, press s k.1 (k' - k).2 y))
      (fderiv ℝ drive (s, k, y) (plug (k' - k).1)) := by
  have i := e.linearize (Compare.refl.prod ((cost.fst.prod .refl).prod .refl))
    (Compare.refl.prod ((Compare.refl.prod cost.snd).prod .refl)) tiny
  refine (i.eq_left ?_).eq_right ?_
  · exact .of_forall (by
      intro
      rw [Prod.snd_sub, press_sub]
      change _ = drive (s, k', y) - _
      rw [sub_sub]
      simp only [drive, Prod.mk_add_mk, add_zero, add_sub_cancel])
  · exact .of_forall (by
      intro
      simp only [Prod.mk_sub_mk, sub_self]
      rfl)

lemma cd_read {l : Lace} {f : Rig} {t : ℝ} {p : ℝ → V 4} {K : ℝ → Curvy}
    (kl : ContDiffAt ℝ ∞ l.state (p t))
    (ke : ContDiffAt ℝ ∞ (l.E f) (p t))
    (kn : l.lam (p t) ≠ 0) (hp : ContDiffAt ℝ ∞ p t) (hk : ContDiffAt ℝ ∞ K t) :
    ContDiffAt ℝ ∞ (fun s => Signal.read l f (p s) (K s)) t := by
  have v := fun i => contDiffAt_pi.mp ((kl.fst.pd i (m := ∞) (by simp)).comp _ hp)
  refine contDiffAt_matrix.mpr fun i j =>
    ((contDiffAt_pi.mp hp 0).div (kl.snd.fst.comp _ hp) kn).mul (contDiffAt_pi.mp
      (ContDiffAt.matrix_mulVec ?_ (contDiffAt_pi.mp (ke.comp _ hp) j)) 1)
  exact ContDiffAt.sum (fun a _ => ContDiffAt.sum (fun b _ =>
    ((v 0 a).mul (v i.succ b)).smul (contDiffAt_pi.mp (contDiffAt_pi.mp hk a) b)))

/-- The unknown error to be estimated by corrected Gronwall. -/
def mute (M : Model) (f : Rig) (d : ℝ) (x : V 3) (s : ℝ) : Y × News :=
  (arc M f x s, half M f x s) - (arc M M.f x s, half M M.f x s) - (0, beat M f d x s)

namespace Experiment
variable (w : Experiment M ρ σ z f c d a ζ b) (ux : Ev (rad x = 1))
include w ux

omit ux in
lemma time (hs : In d c s) : In 0 1 s := hs.trans w.right.tick w.left.tick

lemma knock_jet (hs : In d c s) : SmoothJetAt .base 1 (knock M f x) s :=
  have hx := Angle.unit ux
  have h := w.time hs
  have p := path (w.base.stateFirm hx h).fst hx h
  have q := w.base.point_post hx h
  (p.comp_left (w.field.heard q)).sub (p.comp_left (w.base.heard q))

lemma slow_response (hs : In d c s) : AllJetAt .base 1 (response M x) s :=
  have hx := Angle.unit ux
  have h := w.time hs
  have p := path (w.base.poseCost hx h false) hx h
  have k := p.fst.fst.comp_left (w.base.heard (w.base.point_post hx h))
  have t := JAt.id (s := True) (Budget.bound_base.mpr (Bdd.real h.tick_cost).cost)
  (t.prodMk (k.prodMk p)).jet.comp_left
    ((w.base.flight ux .start .stop).easy h).fd.jet

lemma pulse_trail : Trail d c (pulse M f x) := by
  intro s hs
  have hx := Angle.unit ux
  have h := w.time hs
  have p (x : V 3) : ContDiff ℝ ∞ (fun s => tx s x) :=
    (txCLE 3).contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact filter_all _ =>
    (cd_read (l := line M M.f) (f := M.f) (p := fun s => tx s x) (t := s)
      ¡(w.base.state hx h).sm ¡(w.base.frame hx h).snd.fst.sm
      ¡(w.base.lam_ne hx h) (p x).contDiffAt ¡(w.knock_jet ux hs).snd.sm).of_le (by simp)

lemma beat_trail : Trail d c (beat M f d x) := (w.pulse_trail ux).prim.1

lemma zero_trail : Trail d c (fun s => ((0 : Y), beat M f d x s)) :=
  Trail.prod (fun _ _ => .of_forall contDiffAt_const) (w.beat_trail ux)

lemma mute_trail : Trail d c (mute M f d x) :=
  have h := w.field.flight ux w.right.tick w.left.tick
  have k := w.base.flight ux w.right.tick w.left.tick
  ((h.path.prod h.wave).sub (k.path.prod k.wave)).sub (w.zero_trail ux)

lemma mute_der (hs : In d c s) :
    Gap z.R⁻¹ (deriv (mute M f d x) s)
      (drive (inlet M f x s) - drive (inlet M M.f x s) -
        (0, press s (conn M M.f x s) (knock M f x s).2 (arc M M.f x s))) := by
  have hx := Angle.unit ux
  have h := w.field.flight ux w.right.tick w.left.tick
  have k := w.base.flight ux w.right.tick w.left.tick
  have tapped := w.base.tapped hx (w.time hs)
    (Budget.bound_base.mp (w.knock_jet ux hs).snd.val) false
  refine (((h.follows hs).sub (k.follows hs)).sub
    ((Compare.const 0).prod tapped.gap)).eq_left ?_
  have dz : Ev (deriv (fun s => ((0 : Y), beat M f d x s)) s = (0, pulse M f x s)) := by
    have dp : Ev (deriv (beat M f d x) s = pulse M f x s) := (w.pulse_trail ux).prim.2 s hs
    exact filter_all _ => by
      have i := (¡((w.beat_trail ux).diff hs)).hasDerivAt
      rw [¡dp] at i
      have dz := (hasDerivAt_const s (0 : Y)).prodMk i
      exact dz.deriv
  have hp := h.path.prod h.wave
  have kp := k.path.prod k.wave
  exact filter_all _ => by
    unfold mute
    rw [¡((hp.sub kp).sub_der (w.zero_trail ux) hs), ¡(hp.sub_der kp hs)]
    rw [¡(h.path.prod_der h.wave hs), ¡(k.path.prod_der k.wave hs), ¡dz]
    rfl

lemma mute_step (hs : In d c s) :
    Gap (‖mute M f d x s‖ + |ζ|) (deriv (mute M f d x) s)
      (response M x s (plug (knock M f x s).1)) := by
  have hx := Angle.unit ux
  have h := w.field.flight ux w.right.tick w.left.tick
  have k := w.base.flight ux w.right.tick w.left.tick
  have t := w.time hs
  have val := w.field.easy (w.base.point_post hx t)
  have e := easy_drive (.real t.tick_cost) val.val.fst val.val.snd
    (w.field.prepared (w.base.point_post hx t)) (k.fit hs)
  -- Price in terms of current error to freeze position and state
  have y : Gap ‖mute M f d x s‖ (arc M f x s) (arc M M.f x s) := by
    apply gap_of
    simpa only [mute, Prod.fst_sub, sub_zero] using
      fst_via (show ‖mute M f d x s‖ ≲ _ from .rfl)
  have snd := y.fst.fst.map (w.field.easy (w.field.point_post hx t)) val
  have freeze := (Compare.refl.prod (snd.gap.prod y)).map (h.easy hs) e
  have response := response_law (k.easy hs) w.small (gap_of
    ((w.packet x ux).size s (w.packet_times hs)))
  exact ((w.mute_der ux hs).mono (by ugrow [w.tolerates_pay])).trans
    ((((freeze.gap.sub .refl).sub .refl).mono (by ugrow [])).trans
      (response.mono (by ugrow [w.sizes])))

lemma mute_init : ‖mute M f d x d‖ ≲ ζ := by
  have h := w.reach ux
  refine Bound.trans (.of_ev_eq ?_) ((via_prod h.1.cost h.2).trans w.tolerates)
  exact filter_all _ => by
    simp only [mute, Prod.mk_sub_mk, beat, intervalIntegral.integral_same,
      ¡(w.silence ux .start), sub_zero]

lemma muted (hs : In d c s) : ‖mute M f d x s‖ ≲ ζ := by
  have h : Trail d c (fun s => (knock M f x s).1) :=
    fun _ ht => ((w.knock_jet ux ht).fst.jet 1).cd
  refine (w.mute_trail ux).beaten (h.clm plug) (fun _ ht => ((w.slow_response ux ht) 1).cd)
    (.const _) (w.mute_init ux) ?_ ?_ (fun _ => w.mute_step ux) _ hs
  · intro s hs
    let p : Hy Fiber := ∫ t in d..s, (knock M f x t).1
    have pay : ‖p‖ ≲ ζ := (w.packet x ux).prim s (w.packet_times hs)
    have r : ‖plug p‖ ≲ ζ := (clm_cost plug p).trans (by ugrow [pay])
    refine Bound.trans (.of_ev_eq ?_) r
    exact filter_all _ => congrArg norm
      (plug.intervalIntegral_comp_comm ¡(h.cut .start hs).through.int)
  · intro t ht
    have j := w.slow_response ux ht
    exact ⟨Budget.bound_base.mp j.val, (Bdd.fixed 1).clm (Budget.bound_base.mp j.fderiv.val)⟩

/-- The pulse is heard. The cost is quadratic or set by
the connection primitive error, not its pointwise size. -/
lemma heard_beat (hs : In c d s) :
    Gap ζ (half M f x s) (beat M f d x s) ∧ ‖beat M f d x s‖ ≲ b := by
  refine ⟨gap_of (Bound.trans (.of_ev_eq ?_) (snd_via (w.muted ux hs.symm))),
    (w.packet x ux).beats s (w.packet_times hs.symm)⟩
  exact filter_all _ => by simp only [mute, Prod.snd_sub, ¡(w.silence ux hs.symm), sub_zero]

lemma tail_head : ‖half M f x c‖ ≲ a := by
  obtain ⟨k, h⟩ := w.heard_beat ux .start
  exact ((k.mono (by ugrow [w.sizes])).trans ((Compare.zero h).mono w.sizes.2.2.2)).size

lemma packet_fluence :
    Gap (ζ * b) (fluence (half M f x) c d) (fluence (beat M f d x) c d) :=
  Compare.real (w.left.compare w.right
    ((w.field.strong (.unit ux)).lit (w.left.safe z) (w.right.safe z))
    (w.left.lit w.right (w.beat_trail ux).symm.through)
    w.sizes.2.2.1 (fun _ hs => (w.heard_beat ux hs).imp_left Compare.cost))

end Experiment

/-! ### The reflected generator -/

lemma via_clm {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] {q : Hy (ℝ → E)} (L : E →L[ℝ] G)
    (h : Ev (DifferentiableAt ℝ q s)) :
    Ev (deriv (fun t => L (q t)) s = L (deriv q s)) :=
  filter_all _ => (L.hasFDerivAt.comp_hasDerivAt s (¡h).hasDerivAt).deriv

lemma Bdd.via {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] {x : Hy E} (h : Bdd x) (L : E →L[ℝ] G) :
    Bdd (L x) := h.clm (.fixed L)

namespace Reflection

def R4 : V 4 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  { toFun := mirror4
    map_add' := fun _ _ => funext fun _ => mul_add ..
    map_smul' := fun _ _ => funext fun _ => mul_left_comm .. }

def R6 : V 6 →L[ℝ] V 6 := LinearMap.toContinuousLinearMap
  { toFun := mirror6
    map_add' := fun _ _ => funext fun _ => mul_add ..
    map_smul' := fun _ _ => funext fun _ => mul_left_comm .. }

def RB : Mat 6 6 →L[ℝ] Mat 6 6 := LinearMap.toContinuousLinearMap
  { toFun := mirrorB
    map_add' := fun _ _ => Matrix.ext fun _ _ => mul_add ..
    map_smul' := fun _ _ => Matrix.ext fun _ _ => mul_left_comm .. }

def reflect (p : Sound) : Sound := (mirrorA p.1, mirrorF p.2)

def RY : Y →L[ℝ] Y := LinearMap.toContinuousLinearMap
  { toFun := fun y =>
      ((R4 y.p, y.lam, R6 y.vel), (fun i => -R6 (y.E i)), R6 y.N)
    map_add' := by
      intro x y
      refine Prod.ext (Prod.ext (map_add ..) (Prod.ext rfl (map_add ..)))
        (Prod.ext (funext fun i => map_add (-R6) _ _) (map_add ..))
    map_smul' := by
      intro r x
      refine Prod.ext (Prod.ext (map_smul ..) (Prod.ext rfl (map_smul ..)))
        (Prod.ext (funext fun i => map_smul (-R6) _ _) (map_smul ..)) }

lemma sign_sq (i) : sign4 i * sign4 i = 1 := by unfold sign4; split <;> simp

lemma tx_reflect (r x) : R4 (tx r x) = tx r (-x) := by
  change mirror4 _ = _
  ext i
  cases i using Fin.cases <;> simp [mirror4, sign4]

lemma middle_reflect (w : V 6) : middle (R6 w) = R4 (middle w) := by
  funext i
  have e : sign6 i.succ.succ = sign4 i := by
    cases i using Fin.cases <;> simp [sign6, sign4]
  exact congrArg (· * middle w i) e

lemma one (w : V 6) : R6 w 1 = w 1 := one_mul _

lemma fixed : R6 X = X := by
  funext i
  by_cases h : i = 1
  · exact h ▸ one _
  · change sign6 _ * _ = _
    rw [X, Pi.single_eq_of_ne h, mul_zero]

lemma mv (B : Mat 6 6) (w : V 6) :
    RB B *ᵥ R6 w = R6 (B *ᵥ w) := by
  ext i
  change (∑ j, (sign6 i * sign6 j * B i j) * (sign6 j * w j)) =
    sign6 i * (∑ j, B i j * w j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : sign6 j * sign6 j = 1 := by unfold sign6; split <;> simp
  rarith [h * (sign6 i * B i j * w j)]

lemma mv_X (B : Mat 6 6) : RB B *ᵥ X = R6 (B *ᵥ X) := by rw [← mv, fixed]

def sign : Mat 4 4 := Matrix.diagonal sign4

lemma sign_inv : sign * sign = 1 := by
  simp [sign, Matrix.diagonal_mul_diagonal, sign_sq]

lemma via_sign (p : V 4) : R4 p = sign *ᵥ p :=
  funext (fun _ => (Matrix.mulVec_diagonal ..).symm)

lemma cof (A : Fiber) : coframe (mirrorA A) = sign * coframe A * sign := by
  ext i j
  rw [sign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change middle ((sign4 j • RB (A j)) *ᵥ X) i = _
  rw [Matrix.smul_mulVec, mv_X, middle_smul, middle_reflect]
  exact mul_comm ..

lemma read_reflect (A : Fiber) (r : ℝ) (w : V 6) :
    readV (mirrorA A) r (R6 w) = R4 (readV A r w) := by
  rw [readV, readV, cof, middle_reflect, map_smul, via_sign, via_sign,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv sign_inv,
    Matrix.mulVec_mulVec, mul_assoc, mul_assoc, sign_inv, mul_one, ← Matrix.mulVec_mulVec]

lemma along_reflect (A : Fiber) (p : V 4) : along (mirrorA A) (R4 p) = RB (along A p) := by
  rw [along, along, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change (sign4 i * p i) • sign4 i • RB (A i) = _
  rw [smul_smul, mul_right_comm, sign_sq, one_mul]

lemma speed_reflect (A : Fiber) (y : Y) :
    speed (mirrorA A) (RY y) = R4 (speed A y) :=
  read_reflect ..

lemma push_reflect (A : Fiber) (y : Y) :
    push (mirrorA A) (RY y) = RB (push A y) := by
  rw [push, speed_reflect, along_reflect, push]

lemma drift_reflect (A : Fiber) (y : Y) :
    drift (mirrorA A) (RY y) = RY (drift A y) := by
  refine Prod.ext (Prod.ext (speed_reflect A y) (Prod.ext ?_ ?_))
    (Prod.ext (funext fun i => ?_) ?_)
  · change R6 y.vel 1 - y.lam * (push (mirrorA A) (RY y) *ᵥ X) 1 = _
    rw [push_reflect, mv_X, one, one]
    rfl
  · change -(push (mirrorA A) (RY y) *ᵥ R6 y.vel) = R6 (-_)
    rw [push_reflect, mv, map_neg]
    rfl
  · change -(push (mirrorA A) (RY y) *ᵥ -R6 (y.E i)) = -R6 (-_)
    rw [push_reflect, Matrix.mulVec_neg, mv, map_neg]
  · change -(push (mirrorA A) (RY y) *ᵥ R6 y.N) = R6 (-_)
    rw [push_reflect, mv, map_neg]

lemma middle_neg (w : V 6) : middle (-w) = -middle w := rfl

lemma screen_reflect (s : ℝ) (A : Fiber) (y : Y) (i) :
    screenV s (mirrorA A) (RY y) i = -R4 (screenV s A y i) := by
  change s • readV _ y.lam (-R6 (y.E i)) = _
  rw [screenV, map_smul, ← read_reflect, readV, readV, middle_neg, Matrix.mulVec_neg, smul_neg, smul_neg]

lemma two_reflect (K : Curvy) (p q : V 4) :
    two (mirrorF K) (R4 p) (-R4 q) = -RB (two K p q) := by
  rw [two, two, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← neg_smul]
  change ((sign4 i * p i) * -(sign4 j * q j)) • (sign4 i * sign4 j) • RB (K i j) = _
  rw [smul_smul]
  congr 1
  rarith [sign_sq i * (p i * q j * (sign4 j) ^ 2), sign_sq j * (p i * q j)]

lemma press_reflect (s : ℝ) (A : Fiber) (K : Curvy) (y : Y) :
    press s (mirrorA A) (mirrorF K) (RY y) = press s A K y := by
  ext i j
  rw [press, tap, Matrix.of_apply, speed_reflect, screen_reflect, two_reflect,
    show (RY y).E j = -R6 (y.E j) from rfl, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, mv, one]
  rfl

lemma cost {p : Hy Sound} (h : Bdd p) : Bdd (reflect p) :=
  .prod (.pi fun i => .smul (.fixed _) ((h.fst.eval i).via RB))
    (.pi fun i => .pi fun j => .smul (.fixed _) (((h.snd.eval i).eval j).via RB))

lemma ready {A : Hy Fiber} (h : Ready A) (bdd : Bdd (mirrorA A)) : Ready (mirrorA A) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, n⟩ := bdd.near; exact .of_near (near_coframe n)
  · refine h.det.trans (.of_ev_eq (.of_forall ?_))
    intro
    rw [cof, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, sign_inv,
      Matrix.det_one, one_mul]

end Reflection
open Reflection

lemma Flight.reflected {y : Hy (ℝ → Y)} {P : Hy (ℝ → News)} {k : Hy (ℝ → Sound)}
    (h : Flight z u v y P k) :
    Flight z u v (fun t => RY (y t)) P (fun t => reflect (k t)) where
  path := h.path.clm RY
  wave := h.wave
  tick := h.tick
  fit hs := ⟨(h.fit hs).bdd.clm (.fixed _), (h.fit hs).lam⟩
  bdd hs := cost (h.bdd hs)
  ready hs := Reflection.ready (h.ready hs) (cost (h.bdd hs)).fst
  follows hs :=
    have g := h.follows hs
    (((g.fst.clm (.fixed RY)).eq_left (via_clm RY (h.path.diff hs))).prod g.snd).eq_right
      (.of_forall (Prod.ext (drift_reflect ..) (press_reflect ..)))

namespace Rim

lemma along_neg (A : Fiber) (p : V 4) : along A (-p) = -along A p := by
  simp only [along, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

lemma reflected_der {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {q : V 3 → G}
    {x : V 3} (L : G →L[ℝ] G) (h : ∀ y, y ≠ 0 → q y = L (q (-y)))
    (hne : x ≠ 0) (k : DifferentiableAt ℝ q (-x)) (i) :
    pd i q x = -L (pd i q (-x)) := by
  have n : DifferentiableAt ℝ (fun y => -y) x := differentiableAt_id.neg
  have e : q =ᶠ[𝓝 x] (fun y => L (q (-y))) := (eventually_ne_nhds hne).mono h
  rw [(e.pd i).self_of_nhds, pd_clm_comp (f := fun y => q (-y)) L (k.comp x n), pd_fun_comp k n,
    pd_fun_neg, show pd i (fun y => y) x = _ from pd_id, map_neg, map_neg]
  rfl

lemma reflects (m : M.Valid ∞) {f : Rig} (k : Matched M f)
    {x : V 3} (hn : x ≠ 0)
    (h : DifferentiableAt ℝ (line M f).state (tx 1 x))
    (j : DifferentiableAt ℝ (line M f).state (tx 1 (-x))) :
    arc M f x 1 = RY (arc M f (-x) 1) := by
  have hp (x : V 3) (hn : x ≠ 0) : p₀ M x = R4 (p₀ M (-x)) := by
    rw [p₀, p₀, m.plot_rim hn, m.plot_rim (neg_ne_zero.mpr hn), tx_reflect, dir_neg,
      smul_neg, neg_neg]
  have hr (x : V 3) (hn : x ≠ 0) : r₀ M x = r₀ M (-x) := (k.factor x hn).symm
  have kv (x : V 3) (hn : x ≠ 0) := k.parity _ (m.mem_rim (neg_ne_zero.mpr hn))
  have hv (x : V 3) (hn : x ≠ 0) : v₀ M f x = R6 (v₀ M f (-x)) := by
    rw [v₀, v₀, map_sub, map_smul, Reflection.fixed, hp x hn, hr x hn]
    exact congrArg _ (kv x hn).2.symm
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (map_zero R6).symm)
  · let act : State → State := fun y => (R4 y.1, y.2.1, R6 y.2.2)
    change (line M f).state (tx 1 x) = act ((line M f).state (tx 1 (-x)))
    rw [at_rim, at_rim, hp x hn, hr x hn, hv x hn]
  · have d : DifferentiableAt ℝ (fun y => (p₀ M y, r₀ M y, v₀ M f y)) (-x) := by
      simp only [← at_rim]
      exact j.comp _ ((txCLE 3).differentiableAt.comp _
        ((differentiableAt_const _).prodMk differentiableAt_id))
    have A : f.A (p₀ M x) = mirrorA (f.A (p₀ M (-x))) := by rw [hp x hn]; exact (kv x hn).1.symm
    change (line M f).E f _ _ = -R6 ((line M f).E f _ _)
    rw [E_eq h, E_eq j, E₀, E₀, A₀, A, reflected_der R4 hp hn d.fst,
      reflected_der R6 hv hn d.snd.snd, along_neg, along_reflect, hv x hn,
      Matrix.neg_mulVec, mv, map_add, neg_add]
    rfl

end Rim

lemma neg_unit (u : Ev (rad x = 1)) : Ev (rad (-x) = 1) := by simpa only [rad_neg] using u

namespace Experiment

variable (w : Experiment M ρ σ z f c d a ζ b) (ux : Ev (rad x = 1))
include w ux

lemma mirror_start : Ev (arc M f x 1 = RY (arc M f (-x) 1)) :=
  have hx := Angle.unit ux
  filter_all _ => Rim.reflects w.field.blend.valid ¡w.matched ¡hx.ne
    ((¡(w.field.state hx .stop).sm).differentiableAt (by simp))
    ((¡(w.field.state hx.neg .stop).sm).differentiableAt (by simp))

omit w ux in
def Fault (M : Model) (f : Hy Rig) (x : Hy (V 3)) (s r : Hy ℝ) : Prop :=
  Gap r (hear f (RY (arc M f (-x) s)).p) (reflect (sound M f (-x) s))

lemma mirror_price (hs : In 0 1 s) :
    Fault M f x s a ∧
      (Ev (s ≤ c ∨ d ≤ s ∨ 1 / 2 ≤ |x 2|) → Fault M f x s (a ^ 3)) :=
  have u := neg_unit ux
  have k := w.parity _ u s (hs.icc ev01) _ (w.field.point_near (.unit u) hs)
  ⟨(gap_of k.1).symm, fun h =>
    (gap_of (k.2 (by simpa only [Pi.neg_apply, abs_neg] using h))).symm⟩

lemma mirror_run {r : Hy ℝ} (hu : In 0 1 u) (pay : z.R⁻¹ ≲ r)
    (k : ∀ s : Hy ℝ, In u 1 s → Fault M f x s r) (hs : In u 1 s) :
    Gap r (arc M f x s) (RY (arc M f (-x) s)) ∧
    Gap r (deriv (half M f x) s) (deriv (half M f (-x)) s) :=
  have h := w.field.flight ux .stop hu
  h.compare (f := f) (w.field.flight (neg_unit ux) .stop hu).reflected pay
    (.of_eq (w.mirror_start ux))
    (fun _ ht => ⟨w.field.easy (w.field.point_post (.unit ux) (h.tick ht)), k _ ht.symm⟩) hs.symm

lemma pre (hs : In d 1 s) : Gap (a ^ 3) (half M f x s) (half M f (-x) s) := by
  have u := neg_unit ux
  have h := w.field.flight ux w.right.tick .stop
  have k := w.field.flight u w.right.tick .stop
  refine h.wave.follow k.wave h.length
    ((Compare.zero (w.reach ux).2).trans (Compare.zero (w.reach u).2).symm) ?_ hs
  intro s hs
  refine (w.mirror_run ux w.right.tick w.cube
    (fun _ ht => (w.mirror_price ux (h.tick ht)).2 ?_) hs).2
  exact (ht.icc w.right.tick.tick_le).mono fun ht => Or.inr (.inl ht.1)

lemma tip_gap : Gap a (arc M f x 0) (RY (arc M f (-x) 0)) :=
  (w.mirror_run ux .start (by ugrow [w.sizes]) (fun _ hs => (w.mirror_price ux hs).1) .start).1

lemma tip_gap_far (far : Ev (1 / 2 ≤ |x 2|)) :
    Gap (a ^ 3) (arc M f x 0) (RY (arc M f (-x) 0)) :=
  (w.mirror_run ux .start w.cube (fun _ hs =>
    (w.mirror_price ux hs).2 (far.mono fun h => Or.inr (.inr h))) .start).1

lemma pre_fluence :
    Gap (a ^ 3) (fluence (half M f x) d 1) (fluence (half M f (-x)) d 1) := by
  have h := w.field.strong (.unit ux)
  have k := w.field.strong (.unit (neg_unit ux))
  have small : a ^ 3 ≲ 1 := by ugrow [w.small]
  have e := w.right.compare Bulk.one (h.lit (w.right.safe z) .one) (k.lit (w.right.safe z) .one)
    small fun s hs => by
      have t := w.right.between Bulk.one hs
      exact ⟨(w.pre ux hs).cost, (Budget.bound_base.mp (k.cost (t.safe z))).trans t.tick.tick_cost⟩
  exact Compare.real (by simpa only [mul_one] using e)

end Experiment

/-! ### Alignment at the tip

Ignoring tractor bottom-slot ambiguities, the tip data for
the orbit are obtained from one matrix and two constants.
So off-belt comparisons force good tip agreement in *all*
directions (modulo reparametrization).
-/

/-- The datum alignment induces on input p. -/
def align (M : Model) (f : Rig) (p : V 4) :=
  (line M f).alignment *ᵥ p

/-- The reflected alignment datum. -/
def opposite (M : Model) (f : Rig) (p : V 4) :=
  R4 (align M f (R4 p))

namespace Axis

def zenith : V 3 := Pi.single 2 1

lemma unit : rad zenith = 1 := by simp [rad, zenith]

lemma far : 1 / 2 ≤ |zenith 2| := by norm_num [zenith]

lemma decompose (p : V 4) :
    ((-p 0 + p 3) / 2) • tx (-1) zenith +
      ((-p 0 - p 3) / 2) • tx (-1) (-zenith) +
      p 1 • tx 0 (screen zenith 0) +
      p 2 • tx 0 (screen zenith 1) = p := by
  rw [screen, dir, unit]
  ext i
  cases i using Fin.cases with
  | zero => simp; rarith
  | succ i =>
    simp only [Pi.add_apply, Pi.smul_apply, tx_succ]
    fin_cases i <;> simp [zenith, Matrix.vecMulVec]
    rarith

lemma interpolate {p : Hy (V 4)} (h : Bdd p)
    (up : Gap a (align M f (tx (-1) zenith)) (opposite M f (tx (-1) zenith)))
    (dn : Gap a (align M f (tx (-1) (-zenith))) (opposite M f (tx (-1) (-zenith))))
    (equator : ∀ i, Gap a (align M f (tx 0 (screen zenith i))) (opposite M f (tx 0 (screen zenith i)))) :
    Gap a (align M f p) (opposite M f p) := by
  simp only [opposite] at *
  have e := show @Eq (Hy (V 4)) _ (@p) from funext fun _ => decompose p
  rw [← e]
  simp only [align, Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul]
  refine (((up.scale (.real ?_)).add (dn.scale (.real ?_))).add
    ((equator 0).scale (h.eval 1))).add ((equator 1).scale (h.eval 2))
  all_goals ugrow [(h.eval 0).val, (h.eval 3).val]

end Axis

lemma screen_even (x : V 3) : screen (-x) = screen x := by
  ext
  simp [screen, dir_neg]

lemma tx_zero_neg (x : V 3) : tx 0 (-x) = -tx 0 x := by
  ext i
  cases i using Fin.cases <;> simp

lemma Bdd.tx (r : ℝ) (h : Bdd x) : Bdd (tx r x) :=
  ((Bdd.fixed r).prod h).via (txCLE 3).toContinuousLinearMap

lemma Angle.screen_row (h : Angle x) (i) : Bdd (screen x i) :=
  Bdd.eval (p := fun i => screen x i) h.screen_bdd i

abbrev tip (M : Model) (f : Rig) (x : V 3) := arc M f x 0
abbrev reflectedTip (M : Model) (f : Rig) (x : V 3) := RY (tip M f (-x))

namespace Experiment

variable (w : Experiment M ρ σ z f c d a ζ b) (ux : Ev (rad x = 1))
include w ux

lemma alignment :
    Gap (a ^ 3) (middle (tip M f x).vel) (align M f (tx (-1) x)) ∧
      ∀ i, Gap (a ^ 3) (middle ((tip M f x).E i)) (align M f (tx 0 (screen x i))) := by
  have hx := Angle.unit ux
  constructor
  · exact ((w.field.via_tip hx (.of_forall fun _ k => k.vel)).mono w.cube).eq_right
      (filter_all _ => by rw [dir, ¡ux, inv_one, one_smul]; rfl)
  · exact fun i => ((w.field.via_tip hx (.of_forall fun _ k => k.E i)).mono w.cube).eq_left
      (filter_all _ => by rw [¡ux, one_smul]; rfl)

lemma reflected_alignment :
    Gap (a ^ 3) (middle (reflectedTip M f x).vel) (opposite M f (tx (-1) x)) ∧
      ∀ i, Gap (a ^ 3) (middle ((reflectedTip M f x).E i)) (opposite M f (tx 0 (screen x i))) := by
  have h := w.alignment (neg_unit ux)
  constructor
  · simp only [opposite, tx_reflect]
    exact (h.1.clm (.fixed R4)).eq_left (.of_forall (middle_reflect _))
  · intro i
    change Gap _ (middle (-R6 ((tip M f (-x)).E i))) _
    simpa only [middle_neg, middle_reflect, screen_even, opposite, tx_reflect, tx_zero_neg,
      align, Matrix.mulVec_neg, map_neg] using ((h.2 i).clm (.fixed R4)).neg

lemma align_far (far : Ev (1 / 2 ≤ |x 2|)) :
    Gap (a ^ 3) (align M f (tx (-1) x)) (opposite M f (tx (-1) x)) ∧
      ∀ i, Gap (a ^ 3) (align M f (tx 0 (screen x i))) (opposite M f (tx 0 (screen x i))) :=
  have g := w.tip_gap_far ux far
  have u := w.alignment ux
  have v := w.reflected_alignment ux
  ⟨u.1.symm.trans (g.fst.snd.snd.mid.trans v.1),
    fun i => (u.2 i).symm.trans ((g.snd.fst.eval i).mid.trans (v.2 i))⟩

omit ux in
lemma align_gap {p : Hy (V 4)} (h : Bdd p) :
    Gap (a ^ 3) (align M f p) (opposite M f p) := by
  have kz := w.align_far (.of_forall Axis.unit) (.of_forall Axis.far)
  exact Axis.interpolate h kz.1
    (w.align_far (neg_unit (.of_forall Axis.unit))
      (by simp only [Pi.neg_apply, abs_neg]; exact .of_forall Axis.far)).1 kz.2

lemma middle_gap :
    Gap (a ^ 3) (middle (tip M f x).vel) (middle (reflectedTip M f x).vel) ∧
      ∀ i, Gap (a ^ 3) (middle ((tip M f x).E i)) (middle ((reflectedTip M f x).E i)) :=
  have hx := Angle.unit ux
  have u := w.alignment ux
  have v := w.reflected_alignment ux
  ⟨u.1.trans ((w.align_gap (.tx _ hx.cost)).trans v.1.symm),
    fun i => (u.2 i).trans ((w.align_gap (.tx _ (hx.screen_row i))).trans (v.2 i).symm)⟩

lemma independent {y : Hy (V 3)} (uy : Ev (rad y = 1)) :
    Gap (a ^ 3) (tip M f x).p (tip M f y).p ∧
      Gap (a ^ 3) (tip M f x).lam (tip M f y).lam :=
  have hx := Angle.unit ux
  have hy := Angle.unit uy
  ⟨((w.field.via_tip hx (.of_forall fun _ k => k.pos)).trans
    (w.field.via_tip hy (.of_forall fun _ k => k.pos)).symm).mono w.cube,
    ((w.field.via_tip hx (.of_forall fun _ k => k.lam)).trans
    (w.field.via_tip hy (.of_forall fun _ k => k.lam)).symm).mono w.cube⟩

lemma endpoint_gap :
    Gap (a ^ 3) (tip M f x).p (reflectedTip M f x).p ∧
      Gap (a ^ 3) (tip M f x).lam (reflectedTip M f x).lam :=
  have h := w.independent ux (.of_forall Axis.unit)
  have k := w.independent (neg_unit ux) (neg_unit (.of_forall Axis.unit))
  have e := (w.tip_gap_far (.of_forall Axis.unit) (.of_forall Axis.far)).fst
  ⟨(h.1.trans e.fst).trans (k.1.clm (.fixed R4)).symm,
    (h.2.trans e.snd.fst).trans k.2.symm⟩

lemma tip_fit : Fit (tip M f x) :=
  w.field.fit (.unit ux) .start false

lemma top_small :
    (tip M f x).vel 0 ≲ a ^ 3 ∧ ∀ i, (tip M f x).E i 0 ≲ a ^ 3 := by
  have hx := Angle.unit ux
  have b := w.tip_fit ux
  have h := w.field.intercept hx .start false
  simp only [intercept, zero_smul, sub_zero] at h
  let I : Hy (V 6) := (line M f).I f (tx 0 x)
  have k {v : Hy (V 6)} (bv : Bdd v) (kv : Gap z.R⁻¹ (pair I v) 0) : v 0 ≲ a ^ 3 := by
    have g : (tip M f x).lam * v 0 - 0 ≲ z.R⁻¹ := by
      simpa only [pair_smul_left, pair_X_left] using
        ((h.symm.tractor (R := True) (.same bv)).trans kv).val
    ugrow [g, b.lam, w.cube]
  exact ⟨k b.bdd.fst.snd.snd (w.field.via_law hx .start (.of_forall fun _ q => q.gram.iv)),
    fun i => k (b.bdd.snd.fst.eval i)
      ((w.field.via_law hx .start (.of_forall fun _ q => q.gram.ei i)).eq_left
        (.of_forall (pair_comm ..)))⟩

lemma top_gap :
    Gap (a ^ 3) ((tip M f x).vel 0) ((reflectedTip M f x).vel 0) ∧
      ∀ i, Gap (a ^ 3) ((tip M f x).E i 0) ((reflectedTip M f x).E i 0) := by
  have h := w.top_small ux
  have k := w.top_small (neg_unit ux)
  constructor
  · refine Compare.real ?_
    change _ - (1 : ℝ) * (tip M f (-x)).vel 0 ≲ _
    ugrow [h.1, k.1]
  · intro i
    refine Compare.real ?_
    change _ - -((1 : ℝ) * (tip M f (-x)).E i 0) ≲ _
    ugrow [h.2 i, k.2 i]

end Experiment

/-! ### Projective change of clock

A projective reparametrization (fixing 0, derivative 1 there) of
generators is the right gauge change to compare tails from the tip.
It accounts for the bottom-slot ambiguity in V. There is a similar
ambiguity in E; we needn't follow derivatives of the shift in angle,
but can transport this ambiguity directly along the single generator.

At tick s, the original tick is r = s/(1+βs). Add multiples β, γ
of the intercept to V and E, multiply λ by 1+βs. Since
the intercept is parallel (for the exact drift), this is compatible
with transport; and since curvature kills the intercept (up to tiny
errors), the half-news P is just reindexed.
-/

namespace Clock

def rate (β s : ℝ) := (dial β s)⁻¹ ^ 2

def adjust (β : ℝ) (γ : V 3) (s : ℝ) (y : Y) : Y :=
  let j := intercept (retick β s) y
  ((y.p, dial β s * y.lam, y.vel + β • j), (fun i => y.E i + γ i • j), y.N)

def rewind (β : ℝ) (γ : V 3) (path : ℝ → Y) (s : ℝ) :=
  adjust β γ s (path (retick β s))

def interceptDot (r : ℝ) (y d : Y) :=
  d.lam • X - (r • d.vel + y.vel)

def slope (β : ℝ) (γ : V 3) (s : ℝ) (y d : Y) : Y :=
  let dj := rate β s • interceptDot (retick β s) y d
  let dy := rate β s • d
  ((dy.p, β * y.lam + dial β s * dy.lam, dy.vel + β • dj),
    (fun i => dy.E i + γ i • dj), dy.N)

section
variable {β s : ℝ}

lemma split {y : ℝ → Y} {d : Y} (h : HasDerivAt y d s) :
    HasDerivAt (fun t => (y t).p) d.p s ∧
    HasDerivAt (fun t => (y t).lam) d.lam s ∧
    HasDerivAt (fun t => (y t).vel) d.vel s ∧
    HasDerivAt (fun t => (y t).E) d.E s ∧
    HasDerivAt (fun t => (y t).N) d.N s :=
  ⟨h.fst.fst, h.fst.snd.fst, h.fst.snd.snd, h.snd.fst, h.snd.snd⟩

lemma derivative {y : ℝ → Y} {d : Y} (h : HasDerivAt y d (retick β s))
    (ne : dial β s ≠ 0) (γ : V 3) :
    HasDerivAt (rewind β γ y) (slope β γ s (y (retick β s)) d) s := by
  let r := retick β s
  have dj : HasDerivAt (fun t => intercept t (y t)) (interceptDot r (y r) d) r := by
    obtain ⟨_, lh, vh, _⟩ := split h
    have e := (hasDerivAt_id' r).smul vh
    rw [one_smul] at e
    exact (lh.smul_const X).sub e
  have dr := retick_der ne
  have gj := dj.scomp s dr
  have gy := h.scomp s dr
  obtain ⟨p', lr, v', e', n⟩ := split gy
  have x := (dial_der β s).mul lr
  have vb := gj.const_smul β
  have v := v'.add vb
  have e (i) :=
    have vb := gj.const_smul (γ i)
    (hasDerivAt_pi.mp e' i).add vb
  have ee := hasDerivAt_pi.mpr e
  have p := x.prodMk v
  have q := ee.prodMk n
  exact (p'.prodMk p).prodMk q

lemma parallel {A : Fiber} {y : Y} (h : Solder A y) (r : ℝ) :
    interceptDot r y (drift A y) = -(push A y *ᵥ intercept r y) := by
  rw [interceptDot, intercept, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    show (drift A y).vel = -(push A y *ᵥ y.vel) from rfl, smul_neg]
  unfold Solder at h
  rw [← h]
  abel

lemma read_shift (A : Fiber) (y : Y) (w : V 6) (τ r b : ℝ) :
    readV A (τ * y.lam) (w + b • intercept r y) =
      τ⁻¹ • (readV A y.lam w - (b * r) • speed A y) := by
  have m : middle (intercept r y) = -(r • middle y.vel) := by
    rw [intercept, sub_eq_add_neg, middle_add, middle_smul, middle_X, smul_zero,
      zero_add, middle_neg, middle_smul]
  rw [speed, readV, readV, readV, middle_add, middle_smul, m, smul_neg, smul_smul,
    Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, mul_inv, ← smul_smul,
    smul_add y.lam⁻¹, smul_neg, smul_comm y.lam⁻¹, sub_eq_add_neg]

lemma inv_eq (ne : dial β s ≠ 0) : 1 - β * retick β s = (dial β s)⁻¹ := by
  rw [retick, div_eq_mul_inv]
  have e := mul_inv_cancel₀ ne
  unfold dial at *
  rarith [e]

lemma faster (A : Fiber) (y : Y) (γ : V 3) (ne : dial β s ≠ 0) :
    speed A (adjust β γ s y) = rate β s • speed A y := by
  change readV A (_ * _) (_ + _ • intercept _ _) = _
  rw [read_shift]
  change _ • (speed A y - _ • speed A y) = _
  rw [rate, sq, ← smul_smul (dial β s)⁻¹ (dial β s)⁻¹]
  congr 1
  rw [← inv_eq ne, sub_smul, one_smul]

lemma wider (A : Fiber) (y : Y) (γ : V 3) (i) :
    screenV s A (adjust β γ s y) i =
      screenV (retick β s) A y i - (retick β s * (γ i * retick β s)) • speed A y := by
  change s • readV A (_ * _) (_ + _ • intercept _ _) = _
  rw [read_shift, smul_smul, smul_sub, smul_smul, screenV, retick, div_eq_mul_inv]

lemma force (A : Fiber) (y : Y) (γ : V 3) (ne : dial β s ≠ 0) :
    push A (adjust β γ s y) = rate β s • push A y := by
  rw [push, faster A y γ ne]
  simp only [push, along, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

lemma lam_force (A : Fiber) (y : Y) (γ : V 3) (ne : dial β s ≠ 0) :
    (drift A (adjust β γ s y)).lam =
      β * y.lam + dial β s * (rate β s * (drift A y).lam) := by
  change (y.vel + β • intercept (retick β s) y) 1 -
    dial β s * y.lam * (push A (adjust β γ s y) *ᵥ X) 1 =
    β * y.lam + dial β s * (rate β s * (y.vel 1 - y.lam * (push A y *ᵥ X) 1))
  rw [force A y γ ne, Matrix.smul_mulVec]
  simp only [intercept, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, X_one, smul_eq_mul]
  unfold rate
  rarith [inv_eq ne * (y.vel 1), mul_inv_cancel₀ ne * ((dial β s)⁻¹ * y.vel 1)]

lemma drift_eq {A : Fiber} {y : Y} (γ : V 3) (ne : dial β s ≠ 0) (h : Solder A y) :
    drift A (adjust β γ s y) = slope β γ s y (drift A y) := by
  let r := retick β s
  have add (w : V 6) (b : ℝ) :
      -(push A (adjust β γ s y) *ᵥ (w + b • intercept r y)) =
        rate β s • -(push A y *ᵥ w) +
          b • rate β s • interceptDot r y (drift A y) := by
    rw [force A y γ ne, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      parallel h, smul_add, neg_add, smul_comm, smul_neg, smul_neg, smul_neg]
  refine Prod.ext (Prod.ext (faster A y γ ne)
    (Prod.ext (lam_force A y γ ne) (add y.vel β)))
    (Prod.ext (funext fun i => add (y.E i) (γ i)) ?_)
  change -(push A (adjust β γ s y) *ᵥ y.N) = rate β s • -(push A y *ᵥ y.N)
  rw [force A y γ ne, Matrix.smul_mulVec, smul_neg]

def Curled (K : Curvy) := ∀ v, two K v v = 0

lemma curled_F (A : Conn) (p : V 4) : Curled (Cartan.F A p) := by
  intro v
  suffices e : two (Cartan.F A p) v v = -two (Cartan.F A p) v v by
    ext i j
    have r := congrArg (fun x => x i j) e
    simp only [Matrix.neg_apply] at r
    rw [Matrix.zero_apply]
    rarith [r]
  rw [two, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_comm, ← smul_neg]
  congr 1
  unfold Cartan.F
  abel

lemma two_clock {K : Curvy} (k : Curled K) (v w : V 4) (r b : ℝ) :
    two K (r • v) (w - b • v) = r • two K v w := by
  suffices two K (r • v) (w - b • v) = r • two K v w - (r * b) • two K v v by
    rw [this, k, smul_zero, sub_zero]
  simp only [two, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rarith

lemma press_change (A : Fiber) {K : Curvy} (k : Curled K) (y : Y) (γ : V 3)
    (ne : dial β s ≠ 0) (i j) :
    let r := retick β s
    press s A K (adjust β γ s y) i j - rate β s * press r A K y i j =
      r / y.lam * rate β s * γ j *
        (two K (speed A y) (screenV r A y i) *ᵥ intercept r y) 1 := by
  intro r
  have e : s / (adjust β γ s y).lam = r / y.lam :=
    (div_div s (dial β s) y.lam).symm
  rw [press, tap, Matrix.of_apply, e, faster A y γ ne, wider, two_clock k,
    Matrix.smul_mulVec, show (adjust β γ s y).E j = y.E j + γ j • intercept r y from rfl,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [press, tap, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rarith

end

variable {β : Hy ℝ} {γ : Hy (V 3)}

lemma retime_regular {y : ℝ → Y} {β s : ℝ} (γ : V 3)
    (k : ContDiffAt ℝ 1 (retick β) s) (h : ContDiffAt ℝ 1 y (retick β s)) :
    ContDiffAt ℝ 1 (rewind β γ y) s := by
  have g := h.comp _ k
  have j := (g.fst.snd.fst.fun_smul (contDiffAt_const (c := X))).sub
    (k.fun_smul g.fst.snd.snd)
  have v := g.fst.snd.snd.add ((contDiffAt_const (c := β)).fun_smul j)
  exact (g.fst.fst.prodMk ((((dial_cd β).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.mul
    g.fst.snd.fst).prodMk v)).prodMk
    ((contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp g.snd.fst i).add
      (contDiffAt_const.fun_smul j)).prodMk g.snd.snd)

/-- Clock settings for a tail. -/
structure Setting (β : Hy ℝ) (γ : Hy (V 3)) (u : Hy ℝ) : Prop extends Projective β u where
  vector : Bdd γ

namespace Setting
variable (m : Setting β γ u)
include m

lemma nonzero (hs : In 0 u s) : Ev (dial β s ≠ 0) := (m.dial_pos hs).mono ne_of_gt
lemma speed (hs : In 0 u s) : Bdd (rate β s) :=
  .real (by unfold rate; ugrow [m.dial_cost hs])
lemma size : Bdd β := .real m.small.bound

lemma fit {y : Hy Y} (hs : In 0 u s) (h : Fit y) : Fit (adjust β γ s y) := by
  have l : (adjust β γ s y).lam ≐ 1 := by
    change dial β s * y.lam ≐ 1
    ugrow [h.lam, m.dial_cost hs]
  have b := h.bdd
  have j : Bdd (intercept (retick β s) y) :=
    (b.fst.snd.fst.smul (.fixed X)).sub ((Bdd.real (m.run hs).tick_cost).smul b.fst.snd.snd)
  exact ⟨(b.fst.fst.prod ((Bdd.real l.1).prod (b.fst.snd.snd.add (m.size.smul j)))).prod
    ((Bdd.pi fun i => (b.snd.fst.eval i).add ((m.vector.eval i).smul j)).prod b.snd.snd), l⟩

lemma slope_gap {y d e : Hy Y} (hs : In 0 u s) (g : Gap a d e) :
    Gap a (slope β γ s y d) (slope β γ s y e) := by
  have i : Gap a (interceptDot (retick β s) y d) (interceptDot (retick β s) y e) :=
    (g.fst.snd.fst.smul_fixed (.fixed X)).sub
      ((g.fst.snd.snd.scale (.real (m.run hs).tick_cost)).add .refl)
  have v := g.scale (m.speed hs)
  have j := i.scale (m.speed hs)
  exact (v.fst.fst.prod ((Compare.refl.add
    (v.fst.snd.fst.scale (.real (m.dial_cost hs).1))).prod (v.fst.snd.snd.add (j.scale m.size)))).prod
    ((Compare.pi (fun i => (v.snd.fst.eval i).add (j.scale (m.vector.eval i)))).prod v.snd.snd)

lemma drift_gap (h : Fine M ρ z f) (hx : Angle x) (hs : In 0 u s) :
    Gap z.R⁻¹ (deriv (rewind β γ (arc M f x)) s)
      (drift (conn M f x (retick β s)) (rewind β γ (arc M f x) s)) := by
  have r := m.run hs
  exact ((m.slope_gap hs (h.toCalm.residual hx r false)).eq_left
    (filter_all _ => (derivative (¡((h.trail hx false).diff r)).hasDerivAt ¡(m.nonzero hs) γ).deriv)
    ).eq_right (filter_all _ => drift_eq γ ¡(m.nonzero hs) (¡(h.solder hx r false)).2.2)

end Setting
end Clock

/-! ### Curvature annihilation -/

lemma get_cost {E : Type} [NormedAddCommGroup E] (r : CEFE.Two E) (i j : Fin 4) :
    ‖r.get i j‖ ≤ ‖r‖ := by
  have h (k) := (norm_le_pi_norm r.1 k).trans (norm_fst_le r)
  have g (k) := (norm_le_pi_norm r.2 k).trans (norm_snd_le r)
  have hn (k) := (norm_neg _).le.trans (h k)
  have gn (k) := (norm_neg _).le.trans (g k)
  have hz : ‖(0 : E)‖ ≤ ‖r‖ := (norm_zero).le.trans (norm_nonneg _)
  fin_cases i <;> fin_cases j
  · exact hz
  · exact h 0
  · exact h 1
  · exact h 2
  · exact hn 0
  · exact hz
  · exact g 2
  · exact gn 1
  · exact hn 1
  · exact gn 2
  · exact hz
  · exact g 0
  · exact hn 2
  · exact g 1
  · exact gn 0
  · exact hz

lemma via_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}
    (h : Bdd s) (k : ‖x‖ ≲ a) : ‖s • x‖ ≲ a := by
  simp only [norm_smul]
  ugrow [h.cost, k]

lemma via_sum {E ι : Type} [NormedAddCommGroup E] [Fintype ι] {x : Hy (ι → E)}
    (h : ∀ i, ‖x i‖ ≲ a) : ‖∑ i, x i‖ ≲ a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sum_le ..)))
    (.sum (fun i _ => h i))

namespace Fine
variable (field : Fine M ρ z f)
include field

lemma annihilate {p : Hy (V 4)} (hp : Post M p) (i j : Fin 4) :
    Gap z.R⁻¹ (Cartan.F f.A p i j *ᵥ f.I p) 0 := by
  have room := field.blend.defect p (field.room hp)
  let e : Hy CEFE.TAlg := (CEFE.unsplitAt f.raw p 0).F.get i j
  have k : ‖e‖ ≲ z.R⁻¹ :=
    Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
      ((get_cost _ i j).trans ((norm_fst_le _).trans ((norm_snd_le _).trans
        (le_add_of_nonneg_right (abs_nonneg _))))))) (pay room)
  have ib : Pair z.R⁻¹ _ _ := Compare.same (Budget.bound_base.mp (field.I_firm hp).val)
  refine (((Compare.zero k).clm (.fixed CEFE.TAlg.matCL)).mv ib).by_err ?_
  exact filter_all _ => by
    rw [map_zero, Matrix.zero_mulVec]
    change _ = ((CEFE.unsplitAt f.raw p 0).F.get i j).mat *ᵥ (f.raw p).I.vec - _
    rw [CEFE.F_mat ((¡(field.regular hp)).cd_raw.differentiableAt (by simp)),
      Matrix.sub_mulVec, CEFE.insertJ_mulVec_i]
    simp only [sub_zero]
    rfl

lemma annihilate_tick (hx : Angle x) (hs : In 0 1 s) (i j : Fin 4) :
    ‖(sound M f x s).2 i j *ᵥ intercept s (arc M f x s)‖ ≲ z.R⁻¹ :=
  (((field.toCalm.intercept hx hs false).symm.mv_left
      (((field.soundCost hx hs).snd.eval i).eval j)).trans
      (field.annihilate (field.point_post hx hs) i j)).size

lemma annihilate_planar (hx : Angle x) (hs : In 0 1 s) (i) :
    ‖two (sound M f x s).2 (speed (conn M f x s) (arc M f x s))
        (screenV s (conn M f x s) (arc M f x s) i) *ᵥ intercept s (arc M f x s)‖ ≲ z.R⁻¹ := by
  have r := field.ready hx hs
  have v := field.fit hx hs false
  have y : Pair 1 _ _ := Compare.same v.bdd
  have k : Pair 1 _ _ := Compare.same (field.connCost hx hs)
  have d := (k.speed y r r v v).left
  have w := (k.screenV y r r v v (.same (.real hs.tick_cost)) i).left
  simp only [two, Matrix.sum_mulVec, Matrix.smul_mulVec]
  exact via_sum fun j => via_sum fun l =>
    via_smul ((d.eval j).smul (w.eval l)) (field.annihilate_tick hx hs j l)

end Fine

open Clock
variable {β : Hy ℝ} {γ : Hy (V 3)}

namespace Clock.Setting

lemma push_wave (m : Setting β γ u) (h : Fine M ρ z f) (hx : Angle x) (hs : In 0 u s) :
    let r : Hy ℝ := retick β s
    let y : Hy Y := arc M f x r
    let k : Hy Sound := sound M f x r
    Gap z.R⁻¹ (press s k.1 k.2 (adjust β γ s y))
      (rate β s • press r k.1 k.2 y) := by
  intro r y k
  have hr := m.run hs
  have q : Bdd (r / y.lam) := by
    unfold r y
    exact .real (by ugrow [(h.fit hx hr false).lam, hr.tick_cost])
  refine Compare.mat fun i j => gap_of ((norm_eq ?_).1.trans
    (via_smul ((q.smul (m.speed hs)).smul (m.vector.eval j))
      (eval_via (h.annihilate_planar hx hr i) 1)))
  exact filter_all _ => press_change _ (curled_F _ _) _ _ ¡(m.nonzero hs) i j

lemma run_clock (m : Setting β γ u) (h : Fine M ρ z f) (ux : Ev (rad x = 1)) :
    Flight z 0 u (rewind β γ (arc M f x)) (fun s => half M f x (retick β s))
      (fun s => sound M f x (retick β s)) := by
  have hx := Angle.unit ux
  have w := h.flight ux .start .stop
  refine ⟨?_, m.trail w.wave, fun hs => m.tick hs, fun hs => m.fit hs (w.fit (m.run hs)),
    fun hs => w.bdd (m.run hs), fun hs => w.ready (m.run hs), ?_⟩
  · intro s hs
    exact filter_all _ => retime_regular γ ((¡(m.cd hs)).of_le (by simp))
      ¡(w.path _ (m.run hs))
  · intro s hs
    have r := m.run hs
    exact (m.drift_gap h hx hs).prod
      ((((w.follows r).snd.scale (m.speed hs)).eq_left
        (filter_all _ => ((¡(w.wave.diff r)).hasDerivAt.scomp s
          (retick_der ¡(m.nonzero hs))).deriv)).trans (m.push_wave h hx hs).symm)

end Clock.Setting

/-! ### Tail comparison and assembly -/

def tilt (y : Y) (p q : V 6) := (q 1 - p 1) / y.lam

lemma tilt_estimate {y : Hy Y} {p q : Hy (V 6)} {r : Hy ℝ} (k : Fit y)
    (h : Gap a p q) (top : Gap r (p 0) (q 0)) (mid : Gap r (middle p) (middle q)) :
    tilt y p q ≲ a ∧ Gap r (p + tilt y p q • intercept 0 y) q := by
  constructor
  · unfold tilt; ugrow [k.lam, (h.symm.eval 1).val]
  simp only [tilt, intercept, zero_smul, sub_zero, smul_smul]
  refine Compare.pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [Pi.add_apply, Pi.smul_apply, X_zero, smul_zero, add_zero] using top
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      refine .of_eq ?_
      filter_upwards [k.nonzero] with i hi
      rw [div_mul_cancel₀ _ hi, Pi.add_apply, Pi.smul_apply,
        show (0 : Fin 5).succ = 1 from rfl, X_one, smul_eq_mul, mul_one, add_sub_cancel]
    | succ i =>
      apply (mid.eval i).eq_left
      exact .of_forall (by
        intro
        rw [Pi.add_apply, Pi.smul_apply, X,
          Pi.single_eq_of_ne (show i.succ.succ ≠ 1 by fin_cases i <;> decide), smul_zero, add_zero]
        rfl)

namespace Experiment

variable (w : Experiment M ρ σ z f c d a ζ b) (ux : Ev (rad x = 1))
include w ux

lemma choose_clock :
    ∃ (β : Hy ℝ) (γ : Hy (V 3)), Setting β γ c ∧ β ≲ a ∧
    Gap (a ^ 3) (rewind β γ (arc M f x) 0) (reflectedTip M f x) := by
  let y : Hy Y := tip M f x
  let y' : Hy Y := reflectedTip M f x
  let β : Hy ℝ := tilt y y.vel y'.vel
  let γ : Hy (V 3) := fun i => tilt y (y.E i) (y'.E i)
  have fit := w.tip_fit ux
  have h := w.tip_gap ux
  have ht := w.top_gap ux
  have hm := w.middle_gap ux
  have k := tilt_estimate fit h.fst.snd.snd ht.1 hm.1
  have g (i) := tilt_estimate fit (h.snd.fst.eval i) (ht.2 i) (hm.2 i)
  have p := w.endpoint_gap ux
  have low : c < 1 := w.cuts.2.1.trans w.cuts.2.2
  refine ⟨β, γ, ⟨⟨k.1.trans_strict w.small, w.left, fixed_lower _ (sub_ne_zero.mpr low.ne')⟩,
    .pi (fun i => .real ((g i).1.trans w.small.bound))⟩, k.1, ?_⟩
  simp only [rewind, adjust, retick_zero, dial, mul_zero, add_zero, one_mul]
  exact (p.1.prod (p.2.prod k.2)).prod ((Compare.pi (fun i => (g i).2)).prod
    (.of_eq (.of_forall (map_zero R6).symm)))

lemma tail :
    Gap (a ^ 3) (fluence (half M f x) z.R⁻¹ c) (fluence (half M f (-x)) z.R⁻¹ c) := by
  obtain ⟨β, γ, m, hb, start⟩ := w.choose_clock ux
  have hx := Angle.unit ux
  have h := m.run_clock w.field ux
  have k := (w.field.flight (neg_unit ux) .start w.left.tick).reflected
  refine Compare.real (m.compare (w.field.strong hx) (w.field.strong hx.neg)
    hb (w.tail_head ux) w.cube (fun s hs => ?_))
  refine (h.compare (f := f) k w.cube start (fun t ht => ?_) hs).2.cost
  exact ⟨w.field.easy (w.field.point_post hx (m.run ht)),
    (w.mirror_price ux (m.tick ht)).2
      ((ht.icc w.left.tick.tick_nn).right.mono Or.inl)⟩

lemma split :
    Ev (fluor M.sl f z.R x = fluence (half M f x) z.R⁻¹ c +
      (fluence (half M f x) c d + fluence (half M f x) d 1)) := by
  have k := w.field.strong (.unit ux)
  exact filter_all _ => by
    rw [¡(k.add (w.left.safe z) (w.right.safe z) .one),
      ¡(k.add .cut (w.left.safe z) .one)]
    rfl

lemma odd :
    Gap (a ^ 3 + b * ζ) (fluor M.sl f z.R x - fluor M.sl f z.R (-x))
      (fluence (beat M f d x) c d - fluence (beat M f d (-x)) c d) := by
  have uy := neg_unit ux
  have a₁ : a ^ 3 ≲ a ^ 3 + b * ζ := by ugrow [w.positive]
  have a₂ : ζ * b ≲ a ^ 3 + b * ζ := by ugrow [w.positive]
  refine (((w.tail ux).mono a₁).add (((w.pre_fluence ux).mono a₁).add
    (((w.packet_fluence ux).sub (w.packet_fluence uy)).mono a₂))).by_err ?_
  exact filter_all _ => by rw [¡(w.split ux), ¡(w.split uy)]; rarith

end Experiment

public theorem makeSignal [CoastAPI] [PadAPI] [CurveAPI] [ScriAPI] : SignalAPI where
  signal h sent _ ux :=
    let ⟨field, _, base⟩ := fine h
    (Experiment.odd ⟨sent, field, base⟩ ux).val

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Ref.makeSignal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref
