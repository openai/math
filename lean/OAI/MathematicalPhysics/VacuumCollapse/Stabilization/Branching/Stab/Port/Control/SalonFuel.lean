module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Force
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVPoleProbe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Emitter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

open scoped Names

open_stabilization_methods

/-!
# Weaving twisted forcings

Operations for macro reconstruction in Hk4–Hl.
Split a twisted smooth force in causal halves. Their jump across a
period is a brief force. Conversely every brief force can be repeated
twistedly, with such a splitting. Keep control of local jets,
with full signed-weight control for the half extending into the past.

The point is to use retarded play for one half, Green play for the
other. We derive the resulting defect in twistedness (a finite-mode
jump), and the play readings as a series.

We also show how to handle passive emitters and clearance: repeating
smooth forces in the lamp construction, support and cost bounds, and
why our passive listeners avoid laser diamonds.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Transport
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Local control -/

abbrev Force := Ground (Ten ℝ)
abbrev Wire := Cx Force

def move (s : ℝ) : Wire →ₗ[ℂ] Wire :=
  Cx.map (⟨⟨shiftForce s, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Force →ₗ[ℝ] Force)

lemma move_apply (s : ℝ) (F : Wire) (w : ℂ) :
    move s F w = shiftForce s (F w) := rfl

lemma move_neg (s : ℝ) (F : Wire) : move s (move (-s) F) = F := by
  refine Cx.ext fun w => funext fun t => ?_
  change F w (t + s + -s) = _
  rw [add_neg_cancel_right]

lemma move_inj (s : ℝ) : Function.Injective (move s) := by
  refine Function.LeftInverse.injective (g := move (-s)) fun F => ?_
  simpa only [neg_neg] using move_neg (-s) F

def Now (F : Wire) : Prop := ∀ w, Ha.Profile ⊤ (F w)

structure Local (β : Budget) (F : Hy Wire) : Prop where
  now : Ev (Now F)
  jets (w : Hy ℂ) (x : Hy (V 4)) :
    ‖w‖ ≲ 1 → x 0 ≲ 1 → AllJetAt β 1 (F w).uncurry x

section
variable {F G : Wire}

lemma Now.zero : Now 0 := fun _ => Brief.zero.1

lemma Now.add (f : Now F) (g : Now G) : Now (F + G) :=
  fun _ => profile_add (f _) (g _)

lemma Now.smul (f : Now F) (z : ℂ) : Now (z • F) := fun _ => f _

lemma Now.move (f : Now F) (s : ℝ) : Now (move s F) :=
  fun _ => profile_shift (f _) _

end

lemma finiteMul {w z : Hy ℂ} (hw : ‖w‖ ≲ 1) (hz : ‖z‖ ≲ 1) : ‖w*z‖ ≲ 1 := by
  simpa only [norm_mul, one_mul] using hw.mul hz

variable {β : Budget}

namespace Local

variable {F G : Hy Wire}

lemma zero : Local β 0 :=
  ⟨.of_forall Now.zero, fun _ _ _ _ => AllJetAt.zero⟩

lemma add (f : Local β F) (g : Local β G) : Local β (F + G) :=
  ⟨(f.now.and g.now).mono fun e => e.1.add e.2, fun w x hw hx =>
    (f.jets w x hw hx).add (g.jets w x hw hx)⟩

lemma smul (f : Local β F) {z : Hy ℂ} (hz : ‖z‖ ≲ 1) : Local β (z • F) :=
  ⟨f.now.mono fun h => h.smul _, fun w x hw hx => f.jets (w*z) x (finiteMul hw hz) hx⟩

lemma sub (f : Local β F) (g : Local β G) : Local β (F - G) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    f.add (g.smul (Bound.const ‖(-1 : ℂ)‖))

lemma move (f : Local β F) (s : ℝ) : Local β (move s F) := by
  refine ⟨f.now.mono fun h => h.move _, fun w x hw hx => ?_⟩
  simp only [move_apply, shiftForce_uncurry]
  apply AllJetAt.comp_add_left
  refine f.jets _ _ hw ?_
  simpa only [Pi.add_apply, tx_zero] using (Bound.const s).add hx

end Local

lemma jet_pair {F : Hy Wire} (x : Hy (V 4)) (w : Hy ℂ)
    (re : AllJetAt β 1 F.re.uncurry x) (im : AllJetAt β 1 F.im.uncurry x)
    {A : Hy ℝ} (hw : ‖w‖ ≲ A) : AllJetAt β A (F w).uncurry x := by
  have rw' : w.re ≲ A :=
    (Bound.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans
      (le_abs_self (‖w‖))))).trans hw
  have iw : w.im ≲ A :=
    (Bound.of_abs_le (.of_forall ((Complex.abs_im_le_norm _).trans
      (le_abs_self (‖w‖))))).trans hw
  simp only [Cx.formula]
  simpa only [mul_one] using!
    (re.const_smul (β.of_bound rw')).sub (im.const_smul (β.of_bound iw))

lemma Local.std {F : Wire} (d : Now F) : Local β F :=
  ⟨.of_forall d, fun w x hw hx => jet_pair x w
    (profile_jets (d _) x hx) (profile_jets (d _) x hx) hw⟩

/-! ## Splitting -/

def Late (s : ℝ) (F : Wire) := ∀ w, Past s (F w)
def Early (s : ℝ) (F : Wire) := ∀ w, Future s (F w)

/-- A splitting across one period, with jump A. -/
structure Loom where
  H : Wire
  J : Wire
  A : Wire

namespace Loom

def total (u : Loom) : Wire := u.H + u.J

structure Laws (P : ℝ) (z : ℂ) (u : Loom) : Prop where
  pos : 0 < P
  nz : z ≠ 0
  late : ∃ s, Late s u.H
  early : ∃ t, Early t u.J
  nowH : Now u.H
  nowJ : Now u.J
  moveH : move P u.H = z • u.H + move P u.A
  twist : move P u.total = z • u.total

structure Card (β : Budget) (P : ℝ) (z : Hy ℂ) (u : Hy Loom) : Prop where
  laws : Ev (Laws P z u)
  late : ∃ s : ℝ, Ev (Late s u.H)
  early : ∃ t : ℝ, Ev (Early t u.J)
  H : Local β u.H
  J : Local β u.J
  A : Local β u.A

variable {P r : ℝ}

namespace Laws

variable {z : ℂ} {u : Loom} (g : Laws P z u)
include g

lemma moveJ : move P u.J = z • u.J - move P u.A := by
  have e := g.twist
  rw [total, map_add, g.moveH, smul_add, add_assoc, add_right_inj] at e
  exact eq_sub_of_add_eq' e

lemma knot : u.A = u.H - z • move (-P) u.H := by
  apply move_inj P
  rw [map_sub, map_smul, move_neg, g.moveH, add_sub_cancel_left]

lemma knot' : u.A = z • move (-P) u.J - u.J := by
  apply move_inj P
  rw [map_sub, map_smul, move_neg, g.moveJ, sub_sub_cancel]

lemma ret (w) : RetForce (u.H w) :=
  ⟨g.nowH w, g.late.choose, g.late.choose_spec w⟩

lemma retA (w) : RetForce (u.A w) := by
  rw [g.knot]
  exact (g.ret w).sub ((g.ret _).shift _)

lemma lateA {s} (hs : Late s u.H) : Late s u.A := by
  intro w t ht
  rw [g.knot, Cx.sub_apply, Pi.sub_apply, Cx.smul_apply, move_apply, shiftForce,
    hs _ _ ht, hs _ _ (by linarith [g.pos]), sub_zero]

lemma earlyA {s} (hs : Early s u.J) : Early (s+P) u.A := by
  intro w t ht
  rw [g.knot', Cx.sub_apply, Pi.sub_apply, Cx.smul_apply, move_apply, shiftForce,
    hs _ _ (by linarith), hs _ _ (by linarith [g.pos]), sub_zero]

lemma brief (w) : Brief (u.A w) :=
  ⟨(g.retA w).1, (g.retA w).2, _, g.earlyA g.early.choose_spec w⟩

lemma iter (n : ℕ) (w) :
    shiftForce (n*P) (u.total (w*(z⁻¹)^n)) = u.total w := by
  induction n with
  | zero =>
    funext t
    simp [shiftForce]
  | succ n ih =>
    have h := congrArg (fun F : Wire => F (w*(z⁻¹)^(n+1))) g.twist
    simp only [move_apply, Cx.smul_apply, pow_succ, ← mul_assoc, inv_mul_cancel_right₀ g.nz] at h
    funext t
    rw [shiftForce, pow_succ, ← mul_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (congrFun h _).trans (congrFun ih t)

lemma std : Card β P z u :=
  ⟨.of_forall g, ⟨_, .of_forall g.late.choose_spec⟩, ⟨_, .of_forall g.early.choose_spec⟩,
   Local.std g.nowH, Local.std g.nowJ, Local.std (fun w => (g.retA w).1)⟩

end Laws

namespace Card

variable {z : Hy ℂ} {u : Hy Loom} (h : Card β P z u)
include h

lemma pos : 0 < P := ev_const.mp (h.laws.mono fun g => g.pos)

lemma total : Local β u.total := h.H.add h.J

variable {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
include hw

lemma ret : TameRet β (u.H w) :=
  ⟨h.H.now.mono (fun g => g w), ⟨_, h.late.choose_spec.mono fun e => e w⟩,
    fun x => h.H.jets w x hw⟩

lemma brief : TameBrief β (u.A w) := by
  obtain ⟨s, hs⟩ := h.late
  obtain ⟨t, ht⟩ := h.early
  exact ⟨⟨h.A.now.mono fun g => g w,
    ⟨s, (h.laws.and hs).mono fun e => e.1.lateA e.2 w⟩,
    fun x => h.A.jets w x hw⟩, t+P, (h.laws.and ht).mono fun e => e.1.earlyA e.2 w⟩

/-! ## The signed weight -/

variable (hr : r ≤ 0) (hz : Ev (‖z⁻¹‖ ≤ Real.exp (-r*P)))
include hr hz

lemma pastJet (x : Hy (V 4)) (hx : Ev (x 0 < 0)) :
    AllJetAt β (Real.exp (r * x 0)) (u.total w).uncurry x := by
  have ex : Ev (∃ n : ℕ, x 0 + n*P ∈ Icc (-P) 0) := by
    refine hx.mono fun hx' => ?_
    let y := -(x 0) / P
    refine ⟨⌊y⌋₊, ?_, ?_⟩
    · have e := (div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one y)
      linarith
    · have e := (le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg (neg_nonneg.mpr hx'.le) h.pos.le))
      linarith
  obtain ⟨n, hn⟩ := ev_exists.mp ex
  let y : Hy (V 4) := tx (n*P) 0 + x
  have ny : y 0 ≲ 1 := by
    refine bound_one_iff.mpr ⟨P, hn.mono fun e => ?_⟩
    simpa only [y, Pi.add_apply, tx_zero, add_comm] using abs_le.mpr ⟨e.1, e.2.trans h.pos.le⟩
  have cost : ‖(z⁻¹)^n‖ ≲ Real.exp (r * x 0) := by
    refine Bound.of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hz, hn] with _ e b
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) e n).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, neg_mul, mul_neg, mul_left_comm, ← mul_neg]
    exact mul_le_mul_of_nonpos_left (by linarith [b.2]) hr
  have cost' : ‖w*(z⁻¹)^n‖ ≲ Real.exp (r * x 0) := by
    simpa only [norm_mul, one_mul] using hw.mul cost
  refine ((jet_pair y _ (h.total.jets 1 y (.const _) ny)
    (h.total.jets _ y (.const _) ny) cost').comp_add_left _).congr ?_
  exact h.laws.mono fun g => Eq.eventuallyEq
    (((congrArg Ground.uncurry (g.iter n w)).symm).trans (shiftForce_uncurry ..))

lemma weight (x : Hy (V 4)) :
    AllJetAt β (Real.exp (r * x 0)) (u.J w).uncurry x := by
  obtain ⟨s, hs⟩ := h.late
  obtain ⟨t, ht⟩ := h.early
  rcases ev_or.mp (.of_forall (lt_or_ge (x 0) (min s 0))) with past|later
  · refine (h.pastJet hw hr hz x (past.mono fun e => (lt_min_iff.mp e).2)).congr ?_
    filter_upwards [past, hs] with _ e lo
    filter_upwards [((continuous_apply 0).tendsto x) (gt_mem_nhds (lt_min_iff.mp e).1)]
      with y hy
    rw [Ground.uncurry_apply, Ground.uncurry_apply, Loom.total, Cx.add_apply,
      Pi.add_apply, lo _ _ hy.le, zero_add]
  rcases ev_or.mp (.of_forall (lt_or_ge t (x 0))) with late|mid
  · refine AllJetAt.zero.congr ?_
    filter_upwards [late, ht] with _ e hi
    filter_upwards [((continuous_apply 0).tendsto x) (lt_mem_nhds e)] with y hy
    exact congrFun (hi _ _ hy.le) _
  · have nx : x 0 ≲ 1 :=
      bound_one_iff.mpr ⟨max (-(min s 0)) t,
        (later.and mid).mono fun e => abs_le'.mpr
          ⟨le_max_of_le_right e.2, le_max_of_le_left (neg_le_neg e.1)⟩⟩
    refine (h.J.jets w x hw nx).mono (β.of_bound ?_)
    apply Bound.of_at (Real.exp (-(r*t)))
    filter_upwards [mid] with _ e
    rw [abs_one, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonpos_left e hr]

end Card

lemma Laws.full {z : ℂ} {u : Loom} (g : Laws P z u)
    (hr : r ≤ 0) (hz : ‖z⁻¹‖ ≤ Real.exp (-r*P)) (w : ℂ) : FullForce r (u.J w) :=
  ⟨g.nowJ w, g.std.weight (.const _) hr (.of_forall hz)⟩

lemma Card.full {z : Hy ℂ} {u : Hy Loom} (h : Card β P z u)
    (hr : r ≤ 0) (hz : Ev (‖z⁻¹‖ ≤ Real.exp (-r*P))) {w : Hy ℂ} (hw : ‖w‖ ≲ 1) :
    TameFull β r (u.J w) :=
  ⟨(h.laws.and hz).mono fun e => e.1.full hr e.2 w, h.weight hw hr hz⟩

end Loom

/-! ## External force splitting -/

def ahead : Wire →ₗ[ℂ] Wire :=
  Cx.map {
    toFun := fun F t => Real.smoothTransition t • F t
    map_add' := fun _ _ => funext fun _ => smul_add ..
    map_smul' := fun c _ => funext fun _ => smul_comm _ c _
  }

lemma ahead_field (F : Wire) (w : ℂ) :
    (ahead F w).uncurry = fun x => Real.smoothTransition (x 0) • (F w).uncurry x := rfl

lemma Local.ahead {F : Hy Wire} (f : Local β F) : Local β (ahead F) where
  now := f.now.mono fun g w =>
    ⟨(Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).smul (g w).cd,
     fun t x k => congrArg (Real.smoothTransition t • ·) ((g w).per t x k)⟩
  jets w x hw hx := by
    let l := (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)
    have j : AllJetAt β 1 (fun y => y 0) x :=
      AllJetAt.of_clm (x := x) (L := l)
        (β.of_bound (.const _)) (β.of_bound hx.abs)
    obtain ⟨M, hM⟩ := bound_one_iff.mp hx
    have t := j.comp_left (AllJetAt.of_compact (isCompact_Icc (a := -M) (b := M))
      (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
      (hM.mono fun e => abs_le.mp e))
    simpa only [ahead_field, mul_one] using t.smul (f.jets w x hw hx)

def external (P : ℝ) (z : ℂ) (F : Wire) : Loom where
  H := ahead F
  J := F - ahead F
  A := ahead F - z • move (-P) (ahead F)

lemma total_external (P : ℝ) (z : ℂ) (F : Wire) : (external P z F).total = F :=
  add_sub_cancel ..

variable {P : ℝ}

lemma externalCard {z : Hy ℂ} {F : Hy Wire} (f : Local β F) (hp : 0 < P)
    (hz : ‖z‖ ≲ 1) (nz : Ev (z ≠ 0)) (twist : Ev (move P F = z • F)) :
    Loom.Card β P z (external P z F) := by
  have hs : Ev (Late 0 (ahead F)) := .of_forall fun w t ht => by
    change Real.smoothTransition t • F w t = 0
    rw [Real.smoothTransition.zero_of_nonpos ht, zero_smul]
  have ht : Ev (Early 1 (F - ahead F)) := .of_forall fun w t ht => by
    change F w t - Real.smoothTransition t • F w t = 0
    rw [Real.smoothTransition.one_of_one_le ht, one_smul, sub_self]
  refine ⟨?_, ⟨_, hs⟩, ⟨_, ht⟩, f.ahead, f.sub f.ahead, f.ahead.sub ((f.ahead.move _).smul hz)⟩
  filter_upwards [hs, ht, f.ahead.now, (f.sub f.ahead).now, nz, twist] with _ s t h j n e
  refine ⟨hp, n, ⟨_, s⟩, ⟨_, t⟩, h, j, ?_, by rwa [total_external]⟩
  dsimp only [external]
  rw [map_sub, map_smul, move_neg, add_sub_cancel]

/-! ## Repetition of a brief pulse -/

def turns (P : ℝ) (z : ℂ) (F : Wire) (n : ℕ) :=
  ∑ k ∈ Finset.range n, z^k • move (k*P) F

def rest (f : ℕ → Wire) (t : ℝ) : ℕ :=
  Classical.epsilon fun n => ∀ m ≥ n, ∀ w, f m w t = f n w t

def restAt (f : ℕ → Wire) : Wire :=
  Cx.ofLinear {
    toFun := fun w t => f (rest f t) w t
    map_add' := fun x y => funext fun t => congrFun (map_add (f (rest f t)) x y) t
    map_smul' := fun c x => funext fun t => congrFun (map_smul (f (rest f t)) c x) t
  }

lemma restAt_eq {f : ℕ → Wire} {n : ℕ} {t : ℝ} (h : ∀ m ≥ n, ∀ w, f m w t = f n w t) (w) :
    restAt f w t = f n w t := by
  rcases le_total n (rest f t) with le|le
  · exact h _ le _
  · have e : ∀ m ≥ rest f t, ∀ w, f m w t = f (rest f t) w t :=
      Classical.epsilon_spec (show ∃ n, ∀ m ≥ n, ∀ w, f m w t = f n w t from ⟨n, h⟩)
    exact (e _ le w).symm

/-- Repeating into a half line: shifted pulses. -/
def roll (P : ℝ) (z : ℂ) (F : Wire) := restAt (turns P z F)

/-- Can repeat if the pulse vanishes in the right direction. -/
def Stop (P s : ℝ) (F : Wire) :=
  (0 < P ∧ Early s F) ∨ (P < 0 ∧ Late s F)

section

variable {F : Wire} {s : ℝ}

lemma turns_succ (F : Wire) (P : ℝ) (z : ℂ) (n : ℕ) :
    turns P z F (n+1) = F + z • move P (turns P z F n) := by
  rw [turns, Finset.sum_range_succ', turns, map_sum, Finset.smul_sum, add_comm]
  congr 1
  · rw [Nat.cast_zero, zero_mul, pow_zero, one_smul]
    exact Cx.ext fun w => funext fun t => by rw [move_apply, shiftForce, add_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_smul, pow_succ']
    refine congrArg ((z*z^k) • ·) (Cx.ext fun w => funext fun t => ?_)
    simp only [move_apply, shiftForce, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (_*P), add_assoc]

lemma roll_rest (P : ℝ) {t : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, n ≤ k → ∀ w, F w (t+k*P) = 0) (z w : ℂ) :
    roll P z F w t = turns P z F n w t := by
  apply restAt_eq
  intro m hm v
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [turns, Finset.sum_range_succ, Cx.add_apply, Pi.add_apply, Cx.smul_apply, move_apply,
      shiftForce, h k hk, add_zero]
    exact ih

lemma roll_window (P s T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Wire, Stop P s G → ∀ t, |t| ≤ T → ∀ z w,
      roll P z G w t = turns P z G n w t := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((|s|+T)/|P|)
  filter_upwards [eventually_ge_atTop N] with n hn G hg t ht
  refine roll_rest _ (fun k hk w => ?_)
  have lo := hN.trans (Nat.cast_le.mpr (hn.trans hk))
  rcases hg with ⟨hp, g⟩|⟨hp, g⟩
  · rw [abs_of_pos hp, div_le_iff₀ hp] at lo
    exact g w _ (by linarith [le_abs_self s, neg_le_abs t])
  · rw [abs_of_neg hp, div_le_iff₀ (neg_pos.mpr hp)] at lo
    exact g w _ (by linarith [neg_le_abs s, le_abs_self t])

lemma roll_patch (P s T : ℝ) :
    ∃ n, ∀ G : Wire, Stop P s G → ∀ x : V 4, |x 0| ≤ T → ∀ z w,
      (roll P z G w).uncurry =ᶠ[𝓝 x] (turns P z G n w).uncurry := by
  obtain ⟨n, h⟩ := (roll_window P s (T+1)).exists
  refine ⟨n, fun G g x hx z w => ?_⟩
  filter_upwards [((continuous_apply 0).abs.tendsto x)
    (ge_mem_nhds (hx.trans_lt (lt_add_one T)))] with y hy
  exact congrFun (h G g _ hy z w) _

lemma Stop.limit (g : Stop P s F) (t : ℝ) (z w : ℂ) :
    ∀ᶠ n in atTop, roll P z F w t = turns P z F n w t :=
  (roll_window P s |t|).mono fun _ h => h F g t le_rfl z w

lemma Stop.recur (g : Stop P s F) (z : ℂ) :
    roll P z F = F + z • move P (roll P z F) := by
  refine Cx.ext fun w => funext fun t => ?_
  obtain ⟨n, e, p⟩ := (((tendsto_add_atTop_nat 1).eventually (g.limit t z w)).and
    (g.limit (t+P) z (w*z))).exists
  rw [e, turns_succ]
  simp only [Cx.add_apply, Cx.smul_apply, Pi.add_apply, move_apply, shiftForce, p]

lemma roll_late (hp : P < 0) (g : Late s F) (z : ℂ) : Late s (roll P z F) := by
  intro w t ht
  rw [roll_rest P (n := 0) (fun k _ _ => g _ _ ((add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hp.le)).trans ht))]
  simp [turns]

lemma roll_early (hp : 0 < P) (g : Early s F) (z : ℂ) : Early s (roll P z F) := by
  intro w t ht
  rw [roll_rest P (n := 0) (fun k _ _ => g _ _ (ht.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg k) hp.le))))]
  simp [turns]

lemma roll_now (g : Stop P s F) (hf : Now F) (z : ℂ) : Now (roll P z F) := by
  have ht (n) : Now (turns P z F n) := by
    induction n with
    | zero => simpa only [turns, Finset.range_zero, Finset.sum_empty] using Now.zero
    | succ n ih =>
      rw [turns_succ]
      exact hf.add ((ih.move P).smul z)
  intro w
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨n, h⟩ := roll_patch P s |x 0|
    exact (ht n w).cd.contDiffAt.congr_of_eventuallyEq (h F g x le_rfl z w)
  · intro t
    obtain ⟨n, h⟩ := (g.limit t z w).exists
    rw [h]
    exact (ht n w).per t

end

lemma roll_local {F : Hy Wire} {z : Hy ℂ} {s : ℝ}
    (g : Ev (Stop P s F)) (f : Local β F) (hz : ‖z‖ ≲ 1) :
    Local β (roll P z F) where
  now := (g.and f.now).mono fun e => roll_now e.1 e.2 _
  jets w x hw hx := by
    have ht (n : ℕ) : Local β (turns P z F n) := by
      induction n with
      | zero =>
        simp only [turns, Finset.range_zero, Finset.sum_empty]
        exact Local.zero
      | succ n ih =>
        simp only [turns_succ]
        exact f.add ((ih.move P).smul hz)
    obtain ⟨T, hT⟩ := bound_one_iff.mp hx
    obtain ⟨n, h⟩ := roll_patch P s T
    exact ((ht n).jets w x hw hx).congr ((g.and hT).mono fun e => h F e.1 x e.2 z w)

def pulse (P : ℝ) (z : ℂ) (F : Wire) : Loom where
  H := roll (-P) z F
  J := roll P z⁻¹ F - F
  A := F

lemma pulse_late {s} {F : Wire} (hp : 0 < P) (hf : Late s F) (z : ℂ) :
    Late s (pulse P z F).H := roll_late (neg_lt_zero.mpr hp) hf _

lemma pulse_early {s} {F : Wire} (hp : 0 < P) (hf : Early s F) (z : ℂ) :
    Early s (pulse P z F).J := by
  intro w t ht
  change _ - F w t = 0
  exact sub_eq_zero.mpr ((roll_early hp hf z⁻¹ w t ht).trans (hf w t ht).symm)

lemma pulse_laws {s t} {F : Wire} (hp : 0 < P)
    (d : Now F) (late : Late s F) (early : Early t F)
    {z : ℂ} (nz : z ≠ 0) : Loom.Laws P z (pulse P z F) := by
  have nh : Stop (-P) s F := .inr ⟨neg_lt_zero.mpr hp, late⟩
  have nj : Stop P t F := .inl ⟨hp, early⟩
  have jr : (pulse P z F).J = z⁻¹ • move P (roll P z⁻¹ F) :=
    sub_eq_iff_eq_add'.mpr (nj.recur _)
  have mh : move P (roll (-P) z F) = z • roll (-P) z F + move P F := by
    nth_rw 1 [nh.recur z]
    rw [map_add, map_smul, move_neg, add_comm]
  refine ⟨hp, nz, ⟨_, pulse_late hp late z⟩, ⟨_, pulse_early hp early z⟩,
    roll_now nh d z, ?_, mh, ?_⟩
  · rw [jr]
    exact ((roll_now nj d _).move _).smul _
  · have e := congrArg (z • ·) jr
    rw [smul_smul, mul_inv_cancel₀ nz, one_smul] at e
    rw [Loom.total, map_add, smul_add, e]
    dsimp only [pulse]
    rw [mh, map_sub, add_assoc, add_sub_cancel]

lemma pulseCard {F : Hy Wire} {z : Hy ℂ} {s t : ℝ}
    (hp : 0 < P) (d : Local β F) (late : Ev (Late s F)) (early : Ev (Early t F))
    (hz : ‖z‖ ≲ 1) (q : ‖z⁻¹‖ ≲ 1) (nz : Ev (z ≠ 0)) :
    Loom.Card β P z (pulse P z F) where
  laws := by
    filter_upwards [d.now, late, early, nz] with _ a h j n using pulse_laws hp a h j n
  late := ⟨s, late.mono fun e => pulse_late hp e z⟩
  early := ⟨t, early.mono fun e => pulse_early hp e z⟩
  H := roll_local (late.mono fun e => .inr ⟨neg_lt_zero.mpr hp, e⟩) d hz
  J := (roll_local (early.mono fun e => .inl ⟨hp, e⟩) d q).sub d
  A := d

lemma Stop.unique {F : Wire} {s : ℝ} (g : Stop P s F) (x : V 4)
    (alone : ∀ k : ℕ, k ≠ 0 → ∀ w, (F w).uncurry (tx (k*P) 0 + x) = 0) (z w : ℂ) :
    (roll P z F w).uncurry x = (F w).uncurry x := by
  obtain ⟨n, hn, e⟩ := ((eventually_gt_atTop 0).and (g.limit (x 0) z w)).exists
  rw [Ground.uncurry_apply, e, turns, Cx.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [pow_zero, one_smul, Nat.cast_zero, zero_mul, move_apply, shiftForce, add_zero]; rfl
  · intro k _ hk
    rw [Cx.smul_apply, move_apply]
    change (shiftForce _ (F _)).uncurry x = _
    rw [shiftForce_uncurry]
    exact alone k hk _

lemma pulse_unique {F : Wire} {s t : ℝ} (hp : 0 < P)
    (late : Late s F) (early : Early t F) (x : V 4)
    (alone : ∀ k : ℤ, k ≠ 0 → ∀ w, (F w).uncurry (tx (k*P) 0 + x) = 0) (z w : ℂ) :
    ((pulse P z F).total w).uncurry x = (F w).uncurry x := by
  have nh : Stop (-P) s F := .inr ⟨neg_lt_zero.mpr hp, late⟩
  have nj : Stop P t F := .inl ⟨hp, early⟩
  change (roll (-P) z F w).uncurry x +
    ((roll P z⁻¹ F w).uncurry x - (F w).uncurry x) = _
  rw [nh.unique, nj.unique, sub_self, add_zero]
  · intro k hk
    simpa using alone k (by exact_mod_cast hk)
  · intro k hk
    simpa using alone (-k) (by simpa)

/-! ## Combining macro plays -/

open SmoothBranching.Distr
variable [Tracks] {e : Cal.Env} {d : ℕ}

structure Tone (b : Scope e d) (F : Force) (a : Song e.θ) : Prop where
  drive : a.drive = Drive.accel F
  plays : b.τ.Plays a
  reads {z} : z ∈ b.recv → b.Reads a z
  field {x} : x ∈ b.heart → Sm a.u.uncurry x
  sky {z} : z ∈ b.recv → Sm (b.read a) z
  resid {x} : x ∈ b.heart → sp x ∈ Ha.ki → x ∉ b.τ.setup.locus →
    lapp b.lc a.u.uncurry x = F.uncurry x

structure Music (b : Scope e d) (β : Budget) (F : Hy Wire) (a : Hy (Cx (Song e.θ))) : Prop where
  input : Local β F
  tone : Ev (∀ w, Tone b (F w) (a w))
  tame {w : Hy ℂ} : ‖w‖ ≲ 1 → b.Tame β 1 (a w)

variable {b : Scope e d}

lemma tone {F a} (h : b.Played F a) : Tone b F a :=
  ⟨h.drive, h.plays, h.reads, h.field, h.sky, fun _ => h.resid⟩

omit [Tracks] in
lemma wave_add (c : V 4 → WJ.LC SymIx ℝ) {x : V 4} {f g : V 4 → Ten ℝ}
    (df : ContDiffAt ℝ ∞ f x) (dg : ContDiffAt ℝ ∞ g x) :
    lapp c (f+g) x = lapp c f x + lapp c g x := by
  rw [lapp, lapp, lapp, j2_add (df.of_le (by decide)) (dg.of_le (by decide)),
    WJ.LC.resid_add]

omit [Tracks] in
lemma field_add {θ : Turf} (a b : Song θ) :
    (a+b).u.uncurry = a.u.uncurry + b.u.uncurry := by
  rfl

lemma Tone.add [StateAPI] [Sky.ReadAPI] {F G a u}
    (f : Tone b F a) (g : Tone b G u) : Tone b (F+G) (a+u) where
  drive := by rw [map_add, f.drive, g.drive, map_add]
  plays := f.plays.add g.plays
  reads hz := by
    rw [Scope.Reads, map_add, map_add]
    exact Sky.ReadAPI.add (f.reads hz) (g.reads hz)
  field hx := by rw [field_add]; exact (f.field hx).add (g.field hx)
  sky hz := by rw [map_add]; exact (f.sky hz).add (g.sky hz)
  resid hx hk hl := by
    rw [field_add, wave_add _ (f.field hx).cd (g.field hx).cd, f.resid hx hk hl, g.resid hx hk hl]
    rfl

lemma tame_add [StateAPI] {a u : Hy (Song e.θ)} (h : b.Tame β 1 a) (k : b.Tame β 1 u) : b.Tame β 1 (a+u) where
  slice := by
    simp only [map_add]
    exact EvValid.add (Ev.of_forall st_valid) h.slice k.slice
  field hx _ hy := (h.field hx hy).add (k.field hx hy)
  sky hx _ hy := by
    simp only [map_add]
    exact (h.sky hx hy).add (k.sky hx hy)

lemma Music.add [StateAPI] [Sky.ReadAPI] {F G : Hy Wire} {a u : Hy (Cx (Song e.θ))}
    (f : Music b β F a) (g : Music b β G u) : Music b β (F+G) (a+u) where
  input := f.input.add g.input
  tone := (f.tone.and g.tone).mono fun e w => (e.1 w).add (e.2 w)
  tame := fun {w} hw => by
    simp only [Cx.add_apply]
    exact tame_add (f.tame (w := w) hw) (g.tame (w := w) hw)

lemma Music.mode (m : b.Macros) {v : Hy (Cx (V d))}
    (hv : ∀ w : Hy ℂ, ‖w‖ ≲ 1 → ‖v w‖ ≲[β] 1) :
    Music b β 0 (Cx.map b.mode v) where
  input := Local.zero
  tone := .of_forall fun w => Transport.tone (m.mode (v w))
  tame hw := m.mode_bound (hv _ hw)

lemma Music.add_sum [StateAPI] [Sky.ReadAPI] {F : Hy Wire} {a : Hy (Cx (Song e.θ))}
    (f : Music b β F a) {I : Type} {G : Hy (I → Wire)} {v : Hy (I → Cx (Song e.θ))}
    (s : Finset I) (g : ∀ i, Music b β (G i) (v i)) :
    Music b β (F + ∑ i ∈ s, G i) (a + ∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using f
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, add_left_comm] using (g i).add ih

/-! ## Loom play -/

def weave (b : Scope e d) (u : Loom) : Cx (Song e.θ) :=
  Cx.map b.ret u.H + Cx.map b.green u.J

theorem Loom.Card.music [StateAPI] [Sky.ReadAPI] {z : Hy ℂ} {u : Hy Loom}
    (h : Loom.Card β P z u) (m : b.Macros)
    (hr : b.r ≤ 0) (hz : Ev (‖z⁻¹‖ ≤ Real.exp (-b.r*P))) :
    Music b β u.total (weave b u) where
  input := h.total
  tone := (h.laws.and hz).mono fun g w =>
    (tone (m.ret (g.1.ret w))).add (tone (m.green (g.1.full hr g.2 w)))
  tame := fun {w} hw =>
    tame_add (m.ret_bound (h.ret (w := w) hw)) (m.green_bound (h.full hr hz (w := w) hw))

lemma Loom.Laws.defect {z : ℂ} {u : Loom} (g : Loom.Laws P z u)
    (m : b.Macros) (hr : b.r ≤ 0) (hz : ‖z⁻¹‖ ≤ Real.exp (-b.r*P))
    {N : ℕ} (hP : P = N * b.P) (w : ℂ) :
    Song.shift b.P N (weave b u w) = weave b u (w*z)
      + b.mode ((b.A ^ N) (b.B (u.A w))) := by
  have eH : shiftForce P (u.H w) = u.H (w*z) + shiftForce P (u.A w) :=
    congrArg (fun F : Wire => F w) g.moveH
  have eJ : shiftForce P (u.J w) = u.J (w*z) - shiftForce P (u.A w) :=
    congrArg (fun F : Wire => F w) g.moveJ
  have eB := m.B_shift (g.brief w) N
  rw [Int.cast_natCast, zpow_natCast, ← hP] at eB
  simp only [weave, Cx.add_apply, Cx.map_apply]
  rw [map_add, m.ret_shift (g.ret w), m.green_shift (g.full hr hz w), Int.cast_natCast, ← hP,
    eH, eJ, map_add, map_sub, ← eB, ← m.ret_green ((g.brief w).shift P)]
  abel

/-- Complex port reading at one sky. -/
def mic (b : Scope e d) (c : Sky) : Cx (Song e.θ) →ₗ[ℂ] ℂ :=
  Cx.realEquiv.symm.toLinearMap.comp (Cx.map ((LinearMap.proj c).comp b.read))

omit [Tracks] in
lemma re_mic (b : Scope e d) (c : Sky) (a : Cx (Song e.θ)) :
    (mic b c a).re = b.read (a 1) c := rfl

omit [Tracks] in
lemma im_mic (b : Scope e d) (c : Sky) (a : Cx (Song e.θ)) :
    (mic b c a).im = b.read (a (-Complex.I)) c := rfl

namespace Loom.Laws

variable {z : ℂ} {u : Loom} (g : Laws P z u)
variable (m : b.Macros) {c : Sky} (hc : c ∈ b.recv)
variable {N : ℕ} (hP : P = N * b.P)

include m hc hP in
lemma green_mic {F : Wire} (f : ∀ w, FullForce b.r (F w)) :
    mic b (c.shift P) (Cx.map b.green F) = mic b c (Cx.map b.green (move P F)) := by
  have e (w) := (m.green (f w)).read_shift hc N
  simp only [fun w => m.green_shift (f w), Int.cast_natCast, ← hP] at e
  exact Complex.ext (e _) (e _)

include m hc hP in
lemma green_decay {q : ℂ} (hq : ‖q‖ < Real.exp (-b.r*P)) {F : Wire}
    (f : ∀ w, FullForce b.r (F w)) :
    Tendsto (fun n : ℕ => q^n * mic b (c.shift (n*P)) (Cx.map b.green F))
      atTop (𝓝 0) := by
  let E := Real.exp (b.r*P)
  have lt : ‖q‖ * E < 1 :=
    (mul_lt_mul_of_pos_right hq (Real.exp_pos _)).trans_eq (by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero])
  rw [tendsto_iff_near]
  intro n hn
  let y : Hy ℂ := mic b (c.shift (n*P)) (Cx.map b.green F)
  have a (w : ℂ) :
      |b.read (b.green (F w)) (c.shift (n*P))| ≲ E^n := by
    have r := Budget.bound_base.mp (m.green_sky (β := .base) (f w).tame
      ((n:ℤ)*N) hc (w := c) tendsto_const_nhds).val
    have eq (n : ℕ) : Real.exp (b.r*(n*P)) = E^n := by
      rw [mul_left_comm, Real.exp_nat_mul]
    simpa only [Real.norm_eq_abs, Int.cast_mul, Int.cast_natCast, mul_assoc, ← hP, eq] using r
  have mcost : ‖y‖ ≲ E^n := by
    refine (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Complex.norm_le_abs_re_add_abs_im y))).trans ?_
    exact (a 1).add (a (-Complex.I))
  have cst : ‖q^n * y‖ ≲ (‖q‖ * E)^n := by
    simp only [norm_mul, norm_pow, mul_pow]
    exact Bound.rfl.mul mcost
  obtain ⟨C, _, h⟩ := cst
  have tn := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (norm_nonneg q) (Real.exp_pos _).le) lt).comp hn
  have v := tn.abs.const_mul C
  rw [abs_zero, mul_zero] at v
  exact squeeze_zero_norm' (h.mono fun e => (le_abs_self _).trans e) v

variable (hr : b.r ≤ 0) (hz : ‖z⁻¹‖ < Real.exp (-b.r*P))
include g m hr hz hc hP

lemma step :
    z⁻¹ * mic b (c.shift P) (Cx.map b.green u.A)
      = mic b c (Cx.map b.green u.J) - z⁻¹ * mic b (c.shift P) (Cx.map b.green u.J) := by
  rw [green_mic m hc hP (fun w => (g.brief w).full _),
    green_mic m hc hP (g.full hr hz.le),
    g.moveJ, map_sub, map_sub, map_smul, map_smul, smul_eq_mul,
    mul_sub, inv_mul_cancel_left₀ g.nz, sub_sub_cancel]

/-- Negative repeats, telescoped. -/
lemma repeats (env : b.Window b.recv) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (z⁻¹)^(k+1) *
      mic b (c.shift ((k+1)*P)) (Cx.map b.green u.A))
      atTop (𝓝 (mic b c (Cx.map b.green u.J))) := by
  let f (n : ℕ) := (z⁻¹)^n * mic b (c.shift (n*P)) (Cx.map b.green u.J)
  have t := (green_decay m hc hP hz (g.full hr hz.le)).const_sub (mic b c (Cx.map b.green u.J))
  rw [sub_zero] at t
  have start : f 0 = mic b c (Cx.map b.green u.J) := by simp [f, Sky.shift]
  refine t.congr fun n => ?_
  change _ - f n = _
  rw [← start, ← Finset.sum_range_sub' f]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc' : c.shift (k*P) ∈ b.recv := by
    simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc, ← hP] using env.shift hc ((k:ℤ)*N)
  have e : c.shift ((k+1)*P) = (c.shift (k*P)).shift P := by
    simp [Sky.shift, add_mul, add_assoc, ← tx_add]
  dsimp only [f]
  rw [pow_succ, Nat.cast_add, Nat.cast_one, e, mul_assoc, mul_assoc,
    g.step m hc' hP hr hz, mul_sub]

omit hP hr hz in
lemma ret_current {s : ℝ} (hs : Late s u.H) (le : c.t ≤ s+P) :
    mic b c (Cx.map b.ret u.H) = mic b c (Cx.map b.ret u.A) := by
  have step (w) : b.read (b.ret (u.A w)) c = b.read (b.ret (u.H w)) c := by
    have zero := m.ret_read_zero ((g.ret (w*z)).shift (-P)) ((hs (w*z)).shift (-P)) hc
      (by rwa [sub_neg_eq_add])
    rw [g.knot, Cx.sub_apply, Cx.smul_apply, move_apply, map_sub, map_sub, Pi.sub_apply, zero, sub_zero]
  exact Complex.ext (step _).symm (step _).symm

end Loom.Laws

end Transport
end

namespace Salon
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

/-!
## Repeating passive forces

Identify pulse loom totals with the twisted accumulation used by
the emitter. This also propagates the cost bounds.
-/

section Repeat

open Filter SmoothBranching.Ultra Transport Branching.EAlg SmoothBranching.EAlg Branching.Stab.Pole SmoothBranching.Stab.Pole
open scoped Topology ContDiff SmoothBranching.FastInstances

open scoped SmoothBranching.Cx

variable {d : ℕ} {P : ℝ}

private lemma split_sum {E : Type*} [AddCommGroup E] (f : ℤ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-n:ℤ) n, f k =
      ∑ k ∈ Finset.range (n+1), f k + (∑ k ∈ Finset.range (n+1), f (-k) - f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc (-(n+1:ℕ):ℤ) (n+1:ℕ) =
           insert (-(n+1:ℕ):ℤ) (insert ((n+1:ℕ) : ℤ) (Finset.Icc (-n:ℤ) n)) from ?_,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_range_succ, Finset.sum_range_succ _ (n+1), ih]
    · abel
    · simp
    · simp; omega
    · ext; simp; omega

lemma pulse_eq (s : Finset ℤ) {F : Wire} (t : ℝ)
    (vanish : ∀ k ∉ s, ∀ w, F w (t - k*P) = 0) (z w : ℂ) :
    (pulse P z F).total w t = ∑ k ∈ s, F (w*z^k) (t - k*P) := by
  let n := s.sup Int.natAbs
  have b (k) (hk : k ∈ s) : k.natAbs ≤ n := Finset.le_sup hk
  have sub : s ⊆ Finset.Icc (-n:ℤ) n :=
    fun k hk => Finset.mem_Icc.mpr (by have := b k hk; omega)
  rw [Finset.sum_subset sub (fun k _ no => vanish k no _), split_sum]
  change roll (-P) z F w t + (roll P z⁻¹ F w t - F w t) = _
  rw [roll_rest _ (n := n+1), roll_rest _ (n := n+1)]
  · simp [turns, Cx.sum_apply, Finset.sum_apply, move_apply, shiftForce, sub_eq_add_neg]
  · intro k hk v
    simpa using vanish (-k) (fun h => by have := b _ h; omega) v
  · intro k hk v
    simpa [sub_eq_add_neg] using vanish k (fun h => by have := b _ h; omega) v

lemma repeat_zero (P : ℝ) (z : ℂ) : (pulse P z 0).total = 0 := by
  refine Cx.ext fun w => funext fun t => ?_
  rw [pulse_eq ∅ t (by intros; rfl), Finset.sum_empty]; rfl

/-- A real template with complex amplitude. -/
def atom (F : Force) (b : Cx ℝ) : Wire :=
  Cx.map (LinearMap.toSpanSingleton ℝ Force F) b

lemma atom_apply (F : Force) (b : Cx ℝ) (w) : atom F b w = b w • F := rfl

lemma send_eq {a : Emitter d} (hp : 0 < P) (g : a.Good) (z : ℂ) (b : Cx (V d)) :
    a.send P z b = ∑ i, (pulse P z (atom (a.emit i) (b.at i))).total := by
  refine Cx.ext fun w => funext fun t => ?_
  rw [Emitter.send_apply, Finset.sum_comm, Cx.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pulse_eq (a.times P t)]
  · rfl
  intro k hk w
  have lt : a.width < |t - k*P| := by
    refine lt_of_not_ge fun le => hk (Finset.mem_Icc.mpr ?_)
    obtain ⟨lo,hi⟩ := abs_le.mp le
    rw [Int.ceil_le, Int.le_floor, div_le_iff₀ hp, le_div_iff₀ hp]
    constructor <;> linarith
  rw [atom_apply, Pi.smul_apply, g.duration i _ lt, smul_zero]

structure Briefly (W : ℝ) (F : Force) : Prop where
  smooth : Ha.Profile ⊤ F
  past : Past 0 F
  future : Future W F

namespace Briefly

variable {W : ℝ} {F : Force} (q : Briefly W F)
include q

lemma now (b) : Now (atom F b) := fun _ => profile_smul q.smooth _

lemma late (b) : Late 0 (atom F b) := by
  intro w t ht
  rw [atom_apply, Pi.smul_apply, q.past _ ht, smul_zero]

lemma early (b) : Early W (atom F b) := by
  intro w t ht
  rw [atom_apply, Pi.smul_apply, q.future _ ht, smul_zero]

lemma duration (t : ℝ) (ht : W < |t|) : F t = 0 := by
  rcases le_total t 0 with le|le
  · exact q.past _ le
  · exact q.future _ (ht.trans_eq (abs_of_nonneg le)).le

end Briefly

variable {W : ℝ} {β : Budget}

lemma probe_bound {v : Hy ℂ} (hv : ‖v‖ ≲[β] 1) : ‖Cx.probeReal v‖ ≲[β] 1 := by
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hv
  refine .of_forall (Cx.norm_le fun w le => ?_)
  rw [Cx.probeReal_apply]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_mul ..).trans_le (mul_le_of_le_one_left (norm_nonneg _) le))

structure Wick (β : Budget) (W : ℝ) (F : Hy Force) : Prop where
  time : Ev (Briefly W F)
  tame : Tame β F.uncurry

namespace Wick

variable {F : Hy Force} (q : Wick β W F) (hp : 0 < P)
include q hp

lemma late (z : Hy ℂ) (b : Hy (Cx ℝ)) :
    Ev (Late 0 (pulse P z (atom F b)).H) :=
  q.time.mono fun e => pulse_late hp (e.late _) _

lemma card {z : Hy ℂ} (hz : ‖z‖ ≲ 1) (zi : ‖z⁻¹‖ ≲ 1) (nz : Ev (z ≠ 0))
    {b : Hy (Cx ℝ)} (hb : ‖b‖ ≲[β] 1) :
    Loom.Card β P z (pulse P z (atom F b)) := by
  refine pulseCard hp ⟨q.time.mono fun e => e.now _, ?_⟩ (q.time.mono fun e => e.late _)
    (q.time.mono fun e => e.early _) hz zi nz
  intro w x hw _
  have cheap : b w ≲[β] 1 := by
    have prod := hb.mul (β.of_bound hw)
    simp only [mul_one] at prod
    exact (Budget.Bound.of_abs_le (.of_forall
      ((Cx.norm_probe_le b w).trans (le_abs_self _)))).trans prod
  simpa only [mul_one] using! (q.tame.jets x).const_smul cheap

end Wick

def batch (ε W : ℝ) (F : Fin d → Force) : Emitter d := ⟨ε, F, W⟩

lemma charged (hp : 0 < P) {σ : Laser.Scale} {ε : ℝ} (pos : 0 < ε)
    (le : ε < 1 / (10000 * ((d:ℝ) + 1))) {F : Hy (Fin d → Force)}
    (q : ∀ i, Wick σ.sub W (F i)) : Emitter.Charged σ P (batch ε W F) := by
  have bs : Ev (∀ i, Briefly W (F i)) := eventually_all.mpr fun i => (q i).time
  have good : Ev ((batch ε W F).Good) :=
    bs.mono fun b => ⟨fun i => (b i).smooth, fun i => (b i).duration, pos, le⟩
  exact Emitter.charged hp (.const _) good (fun i => (q i).tame.jets)

end Repeat

/-!
## Clearance to send and receive

Before laser deformation, passive rays avoid the diamonds; this
lets them receive signals from the active lasers. Also, twisting
packets along these rays gives good lamp forces.
-/

section Fuel

open Filter SmoothBranching.Ultra Set SmoothBranching.Stab.Pigment Branching.Stab.Pole SmoothBranching.Stab.Pole Branching.Stab.Laser SmoothBranching.Stab.Laser Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff SmoothBranching.FastInstances

variable {d : ℕ}

lemma wick {g : Bichar.Met} {σ : Scale} {z : Sky} {T : ℝ}
    {F : Hy Transport.Force} (h : Fresh σ (track g z T) F)
    {P W : ℝ} (win : z.t ∈ Ioo 0 P) (le : P + T ≤ W) :
    Wick σ.sub W F := by
  have times {x} (hx : x ∈ track g z T) : x 0 ∈ Ioo 0 W := by
    obtain ⟨_, hy, rfl⟩ := hx
    exact ⟨add_pos_of_pos_of_nonneg win.1 hy.1, (add_lt_add_of_lt_of_le win.2 hy.2).trans_le le⟩
  refine ⟨?_, h.tame⟩
  filter_upwards [h.profile, h.past _ (fun _ e => (times e).1),
    h.future _ (fun _ e => (times e).2)] with _ p l r using ⟨p,l,r⟩

open SmoothBranching.Stab.Laser.Ray.Layout Branching.Stab.Laser.Ray.Layout
variable [Base] [Layout] [Laser.Plan] [Laser.Fill.Rim] {e : Cal.Env}

local notation "s" => Base.show0 e

def red (e : Cal.Env) (t : ℝ) := ((Base.show0 e).site.shell.red t).1

structure Almanac (e : Cal.Env) : Prop where
  geo : (fleet e).Geometry
  clear (i) : Clearance e i (duration e i)
  time (i) : (spot e i).t ∈ Ioo 0 (Base.show0 e).P
  shift : Bichar.shift (fleet e).P (fleet e).g = (fleet e).g
  cont : Continuous (red e)
  periodic : Function.Periodic (red e) (fleet e).P
  small (t) : ‖red e t‖ ≤ 0.2

open Cal SmoothBranching.Geometry in
lemma almanac [SiteCore] [SiteData] [Stage] [Requested] [HeaderFace] [StoryAPI]
    [RenderBaseAPI] [Layout.Basic] [Layout.ClearanceAPI] [PoolAPI]
    (he : Requested.valid e) : Almanac e := by
  have tuple := (PoolAPI.good he).tuple (Layout.Basic.nodes he)
  let S := (s).site.shell
  have h := (RenderBaseAPI.rendered he).bare.story
  have p : (fleet e).P = S.P := h.period
  have H := h.posture.header
  refine ⟨Layout.Basic.geometry he, ClearanceAPI.clearance he, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show (spot e i).t = (extra e i).time from Node.stamp_zero _ _]
    exact tuple.time (.inr i)
  · rw [p]; exact H.setting.periodic.metric
  · rw [show red e = fun t => (Bichar.ray S.i 0 (S.red 0) t).1 from
      funext fun t => (congrArg Prod.fst (H.pRay_red 0 t)).symm]
    exact continuous_iff_continuousAt.mpr fun t => (H.lives_red 0 t).deriv.continuousAt.fst
  · rw [p]
    intro t
    change ((S.sheet.shift S.P).phase t (S.src (t+S.P))).1 = _
    have sh : S.sheet.shift S.P = S.sheet := H.setting.periodic.sheet
    have src : S.src (t+S.P) = S.src t := H.periodic_src t
    rw [sh, src]; rfl
  · intro t
    exact (norm_le_rad _).trans ((H.setting.valid.rad_phase ..).trans_le
      ((H.front.band _ _).2.le.trans (by norm_num)))

/-- Receiver avoids all holes, even when reading echoes. -/
def Secure (f : Fleet d) (z : Sky) : Prop :=
  ∀ k : ℕ, ∀ t ≤ (z.shift (k*f.P)).t, ∀ i, ((z.shift (k*f.P)).atTime f.g t).1 ∉ f.hole i

namespace Almanac

variable (a : Almanac e)
include a

local notation "f" => fleet e

lemma secure (i) : ∀ᶠ z in 𝓝 (spot e i), Secure f z := by
  filter_upwards [(a.clear i).no_hit] with z h
  intro k t l j
  have sh : Bichar.shift (k*(f).P) (f).g = (f).g := by
    clear t l
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Bichar.shift_shift, a.shift, ih]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + k*(f).P := ⟨_, (sub_add_cancel ..).symm⟩
  rw [Sky.t_shift, add_le_add_iff_right] at l
  rw [Sky.atTime_shift, sh]
  have good : (z.atTime (f).g u).1 ∈ (f).exterior :=
    a.geo.exterior_of (fun e => h u l (subset_closure e))
  have ne := (f).add_mem_exterior good k j 0
  rw [Fleet.step_zero, sub_zero, Fleet.step, Int.cast_natCast] at ne
  exact ne

end Almanac

def path (e : Cal.Env) (i : Passive e.n) :=
  track (Base.show0 e).site.i (spot e i) (duration e i)

def distRed (e : Cal.Env) (x : V 4) := ‖sp x - red e (x 0)‖

namespace Almanac

variable (a : Almanac e)
include a

lemma compact (i) : IsCompact (path e i) := by
  refine isCompact_Icc.image_of_continuousOn fun t ht => ?_
  have h : (spot e i).LivesTo (s).site.i ((spot e i).t + t) :=
    (a.clear i).lives _ (by gcongr; exact ht.2)
  exact (h.deriv.continuousAt.fst.comp
    (continuousAt_const.add continuousAt_id)).continuousWithinAt

lemma region : ∃ U, IsOpen U ∧ (∀ i, path e i ⊆ U) ∧ Disjoint U (fleet e).collision ∧
    ∃ δ, 0 < δ ∧ ∀ x ∈ U, δ < distRed e x := by
  have cp := isCompact_iUnion a.compact
  have c : Continuous (distRed e) := (continuous_sp.sub (a.cont.comp (continuous_apply _))).norm
  obtain ⟨δ, pos, limit⟩ := cp.exists_forall_le' c.continuousOn (a := 0) (by
    intro x hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ((a.clear i).on_track hx).self_of_nhds.red))
  refine ⟨(closure (fleet e).collision)ᶜ ∩ _, isClosed_closure.isOpen_compl.inter
    (isOpen_lt continuous_const c), ?_, ?_, _, half_pos pos, fun _ hx => hx.2⟩
  · exact fun i _ hx => ⟨((a.clear i).on_track hx).self_of_nhds.collision,
      (half_lt_self pos).trans_le (limit _ (mem_iUnion.mpr ⟨i,hx⟩))⟩
  · exact disjoint_left.mpr fun _ hx bad => hx.1 (subset_closure bad)

lemma dist_step (k : ℤ) (x : V 4) : distRed e (x - (fleet e).step k) = distRed e x := by
  rw [distRed, sub_eq_add_neg x, ← Fleet.step_neg, sp_add, Fleet.sp_step, add_zero,
    Pi.add_apply, Fleet.step_time, a.periodic.int_mul, distRed]

omit a [Laser.Plan] [Laser.Fill.Rim] in
private lemma off {b : Pole.Emitter d} {U} (h : ∀ i, Ha.footprint (b.emit i) ⊆ U)
    {x} (scale : ‖sp x‖ ≤ 1/2) (skip : ∀ k, x - (fleet e).step k ∉ U) (z c w) :
    (b.send (fleet e).P z c w).uncurry x = 0 := by
  rw [Ground.uncurry_apply, Emitter.send_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have unit : sp (x - (fleet e).step k) = sp x := by
    rw [sub_eq_add_neg, ← Fleet.step_neg, sp_add, Fleet.sp_step, add_zero]
  have zero : (b.emit i).uncurry (x - (fleet e).step k) = 0 := by
    refine by_contra fun ne => skip k (h i ⟨subset_closure ne, ?_⟩)
    change sp _ ∈ Ha.cube
    rwa [unit, Ha.cube, Metric.mem_closedBall, dist_zero_right]
  rw [Ground.uncurry_apply, unit, Pi.sub_apply, Fleet.step_time] at zero
  rw [Pi.smul_apply, zero, smul_zero]

lemma fueled_of_charged (slot : Fin d → Passive e.n) {b : Hy (Emitter d)}
    (charge : Emitter.Charged pulse (s).P b)
    (foot : ∀ i U, IsOpen U → path e (slot i) ⊆ U → Ev (Ha.footprint (b.emit i) ⊆ U)) :
    Emitter.Fueled e b := by
  obtain ⟨U, op, sub, disj, δ, posδ, gap⟩ := a.region
  have supports : Ev (∀ i, Ha.footprint (b.emit i) ⊆ U) :=
    eventually_all.mpr fun i => foot i U op (sub _)
  refine ⟨charge, ?_, min δ 0.2, lt_min posδ (by norm_num), ?_⟩
  · filter_upwards [supports] with _ fd z c w i x hx
    have mem : x ∈ (fleet e).diamond i (fleet e).maxT :=
      (fleet e).diamond_mono _ (mul_le_mul_of_nonneg_right (by norm_num) a.geo.L_pos.le) hx
    have r : rad (sp x) < 0.134 := a.geo.diamond_subset i mem
    exact off fd ((norm_le_rad _).trans (r.le.trans (by norm_num)))
      (fun k bad => disjoint_left.mp disj bad
        ⟨i, -k, by rwa [Fleet.step_neg, sub_neg_eq_add, sub_add_cancel]⟩) z c w
  · filter_upwards [supports] with _ fd z c w x hx
    change distRed e x < min δ 0.2 at hx
    refine off fd ?_ (fun k bad => ?_) z c w
    · have r := (lt_min_iff.mp hx).2
      unfold distRed at r
      linarith [norm_sub_norm_le (sp x) (red e (x 0)), a.small (x 0)]
    · have gt := gap _ bad
      rw [a.dist_step] at gt
      exact gt.not_gt (lt_min_iff.mp hx).1

lemma fueled (slot : Fin d → Passive e.n)
    {F : Hy (Fin d → Transport.Force)} (h : ∀ i, Fresh pulse (path e (slot i)) (F i))
    {ε W : ℝ} (pos : 0 < ε) (le : ε < 1 / (10000 * ((d:ℝ)+1)))
    (long : ∀ i, (s).P + duration e (slot i) ≤ W) :
    Emitter.Fueled e (batch ε W F) := by
  exact a.fueled_of_charged slot
    (charged a.geo.P_pos pos le (fun i => wick (h i) (a.time _) (long i)))
    (fun i => (h i).support)

end Almanac

end Fuel

end Salon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
