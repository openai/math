module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Angle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.Fresnel

/-!
# The clean day

Common setup for the clean reel at a crossing.
A `Day` has all data for a clean prediction given number of slots
and reader. The leading-order calculation here uses clean propagation,
in particular its exact cocycle.

* `Day.Success`: hypotheses, leading to `Day.Scene` at every z
  in an aperture of positive radius.
* `Day.Scene.stocked`: the clean roll has all its data in good
  shape, given any reader.
* Scalar price computation `Day.Scene.aura`: duration and
  voltage cancel against tariff; Fresnel modulus cancels
  against voltage and product of Jacobians.
* `Day.Path`: exact calculations on the ray for the scene.
  Using the **leading** slot evaluations, called seeds, the
  propagation through a substring is a scalar times the
  compensated transport matrix `blink`. This implies
  `Day.Scene.held` by the sharp bounds for the transport
  and control of residual factors (in particular the endpoint
  speed ratio has at most subpower cost).
  The full-length identification up to a nondegenerate scalar
  is `Day.Scene.primary`.

Defs `Day.roll`, `Day.white`: for reader m, respectively
for zero reader. When comparing expressions across readers,
avoid implicit definitional equality (expensive); can factor
out the reader dependence (`tinted`, `roll_eq`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY

open Cal Stab Code Geo

/-- Holds on a positive pose patch for all positive q ≍ 1. -/
def Aperture (P : Hy W → Prop) : Prop :=
  ∃ η : Hy ℝ, Std YY η ∧ Ev (0 < η) ∧ ∀ z : Hy W, Negative.Here η z → P z

namespace Aperture

variable {P Q : Hy W → Prop}

lemma mono (h : Aperture P) (p : ∀ z : Hy W, P z → Q z) : Aperture Q :=
  let ⟨a,s,t,h⟩ := h
  ⟨a,s,t,fun z m => p z (h z m)⟩

lemma and (h : Aperture P) (g : Aperture Q) : Aperture (fun z => P z ∧ Q z) :=
  let ⟨a,s,t,h⟩ := h
  let ⟨b,r,u,g⟩ := g
  ⟨min a b,s.map₂ r min,filter_all _ => lt_min ¡t ¡u,fun z m =>
    ⟨h z {m with pose := m.pose.mono fun a => le_of_le_min_left a},
      g z {m with pose := m.pose.mono fun a => le_of_le_min_right a}⟩⟩

lemma of_patch {p : Hy Aim → Prop} (h : OnPatch YY 0 p) : Aperture (fun z => p (pose z)) :=
  let ⟨a,s,t,h⟩ := h.radius_zero.out
  ⟨a,s,t,fun _ m => h _ m.pose⟩

variable [Scale] {z : Hy W} {η : Hy ℝ}

lemma near {w : Hy W} (s : Std YY η) (p : Ev (0 < η))
    (m : Negative.Here (η/2) z) (e : Mic 0 z w) : Negative.Here η w := by
  have q : w .q - z .q ≺[yc] 1 := by
    have g : Mic 0 (z .q) (w .q) := e.map (.proj .q)
    ugrow [g.tiny]
  refine ⟨?_,by ugrow [m.q,m.pos,q],by ugrow [m.q,q]⟩
  have b : Mic 0 (pose z) (pose w) := e.map poseL
  filter_upwards [m.pose,OnPatch.small_lt b.tiny (s.map (·/2)) (p.mono fun h => half_pos h)]
    with _ a t
  linarith only [norm_le_norm_sub_add (pose w) (pose z),a,t]

lemma loupe (h : Aperture P) : Aperture (fun z => ∀ w : Hy W, Mic 0 z w → P w) :=
  let ⟨a,s,t,h⟩ := h
  ⟨a/2,s.map (· /2), t.mono (fun t => half_pos t), fun _ m w e => h w (near s t m e)⟩

lemma marked (s : Std YY η) (p : Ev (0 < η))
    (h : ‖z - mark‖ ≺[yc] 1) : Negative.Here η z := by
  refine near s p ⟨?_,.of_forall one_pos, ⟨.refl _,.refl _⟩⟩ (Mic.of_zero h)
  have m : pose mark = 0 := by simp [mark]
  simpa [m] using p.mono (fun a => (half_pos a).le)

lemma mark (h : Aperture P) (e : ‖z - mark‖ ≺[yc] 1) : P z :=
  let ⟨_,s,t,h⟩ := h
  h z (marked s t e)

end Aperture

/-- z in range without specifying a radius. -/
structure Sight (z : Hy W) : Prop where
  limPose : Lim ‖Pass.pose z‖
  pos : Ev (0 < z .q)
  q : z .q ≐[yc] 1

lemma sight : Aperture Sight :=
  ⟨1,.const _,.of_forall one_pos,fun _ m =>
    ⟨.of_le (.of_forall (norm_nonneg _)) m.pose, m.pos,m.q⟩⟩

lemma Sight.cost [Scale] {z : Hy W} (h : Sight z) : Cost 0 z :=
  (cost_map (cost_prod (.of_real_one (h.q.1.mono level_le_sub)) (.of_one
    (h.limPose.mono level_le_sub))) repackCLE.toContinuousLinearMap).congr
    (.of_forall (repack_pose _))

@[ext]
structure Day where
  τ : Trial
  node : Node
  bow : Bow
  δ : ℝ
  K : ℝ
  h : ℝ
  imp : Bool
  tick : ℕ → ℝ
  deriving Inhabited

namespace Day

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]

section
variable [UIdx] (D : Day) (n : ℕ)

def film : Negative n := ⟨front (clean D.τ),D.bow.src,D.bow.dst,D.tick⟩
def main : Cast := lead (clean D.τ)
def sw (m : Fld) : Cast := swatch D.τ D.h m
def ask := tariff D.h (charge D.node)
def center (z : W) := (D.film n).center z D.bow
def roll (m : Fld) : Roll n where
  N := D.film n
  center := D.center n
  K := D.K
  ask := D.ask
  δ := D.δ
  imp := D.imp
  cut := fun _ => 1
  mask := fun _ _ => 1
  cast := D.sw 0
  flash := D.sw m - D.sw 0

def plate (m : Fld) : Spool := (D.roll n m).reel.plate

abbrev white := D.roll n 0

def primary (z : W) := (D.white n).primary z D.main

def seeds (z : W) := (D.white n).leading z D.main

def voltage [Scale] := hh ^ (t * bridgeRate D.node)

end

variable [Scale]

structure Success (o : Hy ℝ) (D : Hy Day) (n : Hy ℕ) : Prop where
  story : Story D.τ
  bright : Bright D.node (metric (clean D.τ)) D.δ D.bow
  pos : Ev (0 < D.h)
  h : D.h ≐[yc] hh
  K : ∃ e : Hy ℝ, Std YY e ∧ ExactCost (-e) D.K ∧ Ev (b/10 ≤ e) ∧ Ev (e ≤ 1)
  cuts (z : Hy W) : ‖pose z‖ ≺[yc] 1 → Negative.Cuts (D.film n) o z

/-- Enlarge the aperture data beyond the focus certificate.
The radius for that certificate may differ. -/
structure Foundation (D : Hy Day) (z : Hy W) : Prop extends Sight z where
  faces : PairFaces (FaceGear.Ticket False D.bow.src)
    (FaceGear.Ticket False D.bow.dst) (pose z)
  inner : Ev (∀ t ∈ D.bow.times (pose z), rad (D.bow.path (pose z) t).1 ≤ 0.1289)
  ratio (s t : Hy ℝ) : Ev (s ∈ D.bow.times (pose z)) → Ev (t ∈ D.bow.times (pose z)) →
    ‖(D.bow.path (pose z) t).2‖ ≲[yc] ‖(D.bow.path (pose z) s).2‖ * Real.exp |t-s|

abbrev Focus (o : Hy ℝ) (D : Hy Day) (n : Hy ℕ) (η : Hy ℝ) (z : Hy W) :=
  Negative.Focus (D.film n) o D.bow D.δ D.voltage η z

structure Scene (o : Hy ℝ) (D : Hy Day) (n : Hy ℕ) (z : Hy W) : Prop
    extends Success o D n where
  foundation : Foundation D z
  focus : Focus o D n 0 z

variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W}

namespace Success
variable (h : Success o D n)
include h

lemma base : Negative.Base (D.film n) o (clean D.τ) D.bow D.δ D.voltage where
  art := h.story.art o
  front := .of_forall rfl
  src := h.bright.src
  dst := h.bright.dst
  cuts := h.cuts
  bow_src := .of_forall rfl
  bow_dst := .of_forall rfl
  metric := h.bright.metric
  full := h.bright.full
  inner := h.bright.inner
  delta := h.bright.delta

variable [Fact Scale.Ok]

lemma foundation : Aperture (Foundation D) := by
  obtain ⟨a,s,p⟩ := h.bright.inner
  obtain ⟨b,r,q,m⟩ := h.bright.ratio
  have ra : Aperture (fun z => Ev (‖pose z‖ ≤ a)) := ⟨a,s,p.mono And.left,fun _ h => h.pose⟩
  have rb : Aperture (fun z => Ev (‖pose z‖ ≤ b)) := ⟨b,r,q,fun _ h => h.pose⟩
  exact ((sight.and (.of_patch (pair_faces (FaceGear.ticket h.bright.src False.elim)
    (FaceGear.ticket h.bright.dst False.elim)))).and (ra.and rb)).mono
    fun _ ⟨⟨t,f⟩,a,b⟩ => ⟨t,f,filter_all _ => (¡p).2 _ ¡a,m _ b⟩

omit [Fact Scale.Ok] in
lemma scene_of {η : Hy ℝ} (f : Foundation D z) (g : Focus o D n η z) (p : Ev (0 < η)) :
    Scene o D n z :=
  ⟨h,f,{g with stable := fun r => g.stable {
    r with
    label := filter_all _ => le_trans ¡r.label (¡p).le
    enter := filter_all _ => le_trans ¡r.enter (¡p).le
    leave := filter_all _ => le_trans ¡r.leave (¡p).le
  }}⟩

lemma scene [NegAPI] : Aperture (Scene o D n) := by
  obtain ⟨a,s,p,t⟩ := NegAPI.clean h.base
  have f : Aperture (Focus o D n a) := ⟨a,s,p,t⟩
  exact (h.foundation.and f).mono fun _ ⟨f,g⟩ => h.scene_of f g p

end Success

end Day

lemma exp_limited {x : Hy ℝ} (h : x ≲[yc] 1) : Real.exp x ≐[yc] 1 := by
  have b (y : Hy ℝ) (a : y ≲[yc] 1) : |Real.exp y| ≲[yc] 1 :=
    (Warm.of_lim (x := y) a.abs).limited (.const _) (.of_forall
      (fun _ _ => Real.continuous_exp.continuousAt))
  have e : Ev (Real.exp x * Real.exp (-x) = 1) :=
    .of_forall (by intro; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])
  ugrow [b x h,b (-x) h.neg,e]

lemma log_limited {x : Hy ℝ} (h : x ≐[yc] 1) : Real.log x ≲[yc] 1 := by
  have a : |Real.log x| ≲[yc] 1 := (Side.warm h).limited (.const _)
    (.of_forall fun _ => Real.continuousAt_log)
  ugrow [a]

variable [Scale]

omit [Scale] in
lemma charge_lim [Built] [BuiltOK] (x : Hy Node) : charge x ≲[yc] 1 := by
  have h : Ev (|charge x| ≤ 2) := by
    have p := gain_bounds.all x
    unfold charge
    simp only [abs_le]; upar [p]
  ugrow [h]

variable [Fact Scale.Ok]

lemma tariff_balance [Built] [BuiltOK] {h : Hy ℝ} (pos : Ev (0 < h)) (hi : h ≐[yc] hh) (x : Hy Node) :
    tariff h (charge x) + (charge x - 1) * L ≲[yc] 1 := by
  have a := log_limited (x := h * hh⁻¹) (by ugrow [hi,scaleOk.pos])
  have e : Ev (tariff h (charge x) + (charge x - 1) * L =
      (charge x-1) * Real.log (h * hh⁻¹) - Real.log (2*Real.pi)) := by
    filter_upwards [pos,scaleOk.pos] with _ p r
    rw [Real.log_mul p.ne' (inv_ne_zero r.ne'),mul_add]
    exact sub_add_eq_add_sub ..
  ugrow [e,a,charge_lim x]

lemma tariff_lim [Built] [BuiltOK] {h : Hy ℝ} (pos : Ev (0 < h)) (hi : h ≐[yc] hh) (x : Hy Node) :
    tariff h (charge x) ≲[sub] 1 := by
  ugrow [(tariff_balance pos hi x).mono level_le_sub, (charge_lim x).mono level_le_sub,
    scaleOk.L_sub]

lemma tariff_gain [Built] [BuiltOK] {h : Hy ℝ} (pos : Ev (0 < h)) (hi : h ≐[yc] hh)
    (x : Hy Node) {v : Hy ℝ} (w : v - t*L ≲[yc] 1) :
    Real.exp (tariff h (charge x) + v) * hh ^ (t * bridgeRate x) ≐[yc] 1 := by
  have e : Ev (Real.exp (tariff h (charge x) + v) * hh ^ (t * bridgeRate x) =
      Real.exp ((tariff h (charge x) + (charge x - 1) * L) + (v - t*L))) := by
    filter_upwards [bridgeRate_bounds.all x, scaleOk.pos] with _ b p
    rw [Real.rpow_def_of_pos p, ← Real.exp_add]
    have r : t * bridgeRate x = t - (charge x - 1) := by
      unfold charge
      linarith only [b.2.2.2.2]
    rw [r,show Real.log hh = -L from by rw [L,Real.log_inv, neg_neg]]
    congr 1
    ring
  ugrow [e,exp_limited ((tariff_balance pos hi x).add w)]

omit [Fact Scale.Ok] in
lemma length_follows {r : Hy Bow} (dur : r.r 0 - r.l 0 - t * L ≲[yc] 1)
    {w : Hy Aim} (h : Lim ‖w‖) : r.r w - r.l w - t * L ≲[yc] 1 := by
  let F : Aim →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 4)).comp (.snd ℝ (V 3) (V 4)) -
    (ContinuousLinearMap.proj (0 : Fin 3)).comp (.fst ℝ (V 3) (V 4))
  have a : |F w| ≲[yc] 1 := (Warm.of_lim h).limited (.const _)
    (.of_forall (fun _ _ => F.continuous.continuousAt))
  have e : Ev (r.r w - r.l w - t * L = (r.r 0 - r.l 0 - t * L) + F w) :=
    .of_forall (by intro; simp [Bow.l,Bow.r,F]; abel)
  ugrow [a,e,dur]

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : Hy (X → Y)} {x : Hy X}

omit [Fact Scale.Ok] in
lemma Thread.pen {a : Hy ℝ} (h : Jet penOrd 0 a f x) : Thread fine 0 a f x :=
  fun _ s => h.of_le ((s.lt_giant (by decide)).mono le_of_lt)

lemma Silk.pen (h : Jet penOrd 0 0 f x) : Silk False f x :=
  .of_raw (h.of_le (by upar)) False.elim

end

namespace ReadyArgs

variable [Gait] [Master] {o : Hy ℝ} {x : Hy Args} {c : Hy Coeff}

lemma lead (a : ReadyArgs o x) (h : Art o c) (imp : Hy Bool) :
    Silk False (lead c imp) x :=
  .pen (h.lead_jet a.near a.asking imp)

omit [Fact Scale.Ok] in
lemma side (a : ReadyArgs o x) (h : Art o c) : sideJ (front c) x ≐[yc] 1 :=
  h.jac a.near a.asking.span a.nz

end ReadyArgs
namespace Day

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}

namespace Success

omit [Fact Scale.Ok] in
lemma pigment (h : Success o D n) {y : Hy Args} (a : ReadyArgs o y) (imp : Hy Bool) :
    PigmentTest D.τ D.h imp y.1 y.2.1 y.2.2.1 y.2.2.2 :=
  h.story.test a.asking h.pos ⟨h.h.1.mono level_le_sub,h.h.2.mono level_le_sub⟩ imp

lemma main (h : Success o D n) {y : Hy Args} (a : ReadyArgs o y) (imp : Hy Bool) :
    Silk False (D.main imp) y := a.lead (h.story.art o) imp

lemma sw (h : Success o D n) {y : Hy Args} (a : ReadyArgs o y)
    (r : ReadCost 0 m) (imp : Hy Bool) :
    Silk False (D.sw m imp) y := .pen ((h.pigment a imp).jet r)

end Success

namespace Scene

variable [Tempo] [BuiltOK] (h : Scene o D n z)
include h

lemma rig (m : Hy Fld) : Roll.Rig False o (D.roll n m) z where
  pace := step_le_one
  ask := tariff_lim h.pos h.h D.node
  freq := h.K
  delta := h.bright.delta
  here := h.foundation.cost
  cuts := h.focus.cuts
  faces := h.foundation.faces
  contact := h.focus.contact
  sharp := h.focus.jet
  raised := False.elim
  S a := .pen ((h.story.art o).phase_jet a.near a.asking)
  side a := a.side (h.story.art o)

lemma stocked (r : ReadCost 0 m) : Roll.Stocked False o (D.roll n m) z where
  toRig := h.rig m
  cut _ := ⟨.const (.const 1),.of_forall (abs_one (α := ℝ)).le⟩
  mask _ := ⟨.const (.const 1),.of_forall (abs_one (α := ℝ)).le⟩
  cast a := h.sw a.ready .zero _
  flash a := (h.sw a.ready r _).sub (h.sw a.ready .zero _)

lemma white : Roll.Stocked False o (D.white n) z := h.stocked .zero

lemma frame (e : Ev (i ≤ n)) : Roll.Frame o (D.white n) z i ((D.white n).p z i) :=
  h.white.atP e

lemma ready (e : Ev (i ≤ n)) : ReadyArgs o ((D.white n).atMix z i) :=
  h.white.ready e

end Scene
end Day

/-! ## The price scalar -/

open Finset in
omit [Scale] [Fact Scale.Ok] in
lemma Roll.aura_size {n : ℕ} (D : Roll n) (z : W)
    (g : SP.Good (D.reel.H z)) (p : ∀ i ≤ n, 0 < D.j z i) :
    ‖D.reel.aura z‖ * √|(D.reel.H z).det| =
      Real.exp (D.ask + (D.N.time z (n+1) - D.N.time z 0)) *
      ∏ i ∈ range (n+1), D.N.jac z (D.center z) i := by
  rw [Reel.aura, Reel.total, Complex.exp_add, ← SP.fre, norm_mul, g.norm_fre,
      mul_comm _ ‖_‖, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos_of_pos (abs_pos.mpr g.2)).ne',
      mul_one, Complex.norm_exp, Complex.ofReal_re]
  have e : ∑ i ∈ range (n+1), D.reel.light z i =
      (∑ i ∈ range (n+1), Real.log (D.j z i)) + (D.N.time z (n+1) - D.N.time z 0) := by
    rw [← sum_range_sub, ← sum_add_distrib]; rfl
  rw [e, add_left_comm, Real.exp_add, mul_comm, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Real.exp_log (p i h), Roll.j, Roll.atMix, Roll.p, Negative.mix_focus _ _ _ h]
  rfl

lemma Roll.Rig.j_pos [Gait] {n : Hy ℕ} {o : Hy ℝ} {D : Family (Roll n)} {z : Hy W}
    {deep : Prop} (h : Roll.Rig deep o D z) :
    Ev (∀ i ≤ n, 0 < D.j z i) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun e =>
    ((h.j e).2.nz (.of_forall one_ne_zero)).mono fun m => lt_of_le_of_ne (Real.sqrt_nonneg _) m.symm
namespace Day

variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}

namespace Scene

variable (h : Scene o D n z)
include h

lemma aura [Tempo] [BuiltOK] : ‖(D.white n).reel.aura z‖ ≐[yc] 1 := by
  let x : Hy ℝ := √|((D.film n).H z (D.center n z)).det|
  let y : Hy ℝ := ∏ i ∈ Finset.range (n+1), (D.film n).jac z (D.center n z) i
  let v : Hy ℝ := Real.exp (D.ask + (D.bow.r (pose z) - D.bow.l (pose z)))
  have p : Ev (0 < x) :=
    h.focus.contact.det.mono fun d => Real.sqrt_pos_of_pos (abs_pos.mpr d)
  have b : v * D.voltage ≐[yc] 1 := tariff_gain h.pos h.h D.node
    (length_follows h.bright.duration h.foundation.limPose)
  have a : x * D.voltage ≐[yc] y := h.focus.gain
  have e : Ev (‖(D.white n).reel.aura z‖ * x = v * y) := by
    filter_upwards [h.focus.contact.symm,h.focus.contact.det,h.white.j_pos] with _ s d j
    have g := (D.white n).aura_size z ⟨s,d⟩ j
    rw [Negative.time_zero, Negative.time_last] at g
    exact g
  ugrow [a,p,b,e]

end Scene
end Day

/-! ## Leading passage product on a ray -/
namespace Day
open Bichar WJ.LC

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)

def atTime := (D.film n).time z

def line := D.bow.path (pose z)

def point (i : ℕ) := D.line z (D.atTime n z i)

def atRate (i : ℕ) := speed (clip (clean D.τ)) (D.atTime n z i) (D.point n z i)

def ratio (i j : ℕ) := √(D.atRate n z i / D.atRate n z j)

def pull := (D.white n).pull 0 (z,(D.white n).p z 0)

def toll := D.pull n z • (if D.imp then coin (clip (clean D.τ)) (D.atTime n z 0)
  (rescale (z .q) (D.point n z 0)) else 1)

def feeOn (i j : ℕ) := if i = 0 ∧ 0 < j then D.toll n z else 1

def trip (i j : ℕ) :=
  Real.exp (D.atTime n z i - D.atTime n z j) •
    castM (transport0 (clip (clean D.τ)) (D.atTime n z i) (D.point n z i) (D.atTime n z j))

def blink (i j : ℕ) :=
  spark (clean D.τ) (D.atTime n z i) (D.point n z i) (D.atTime n z j)

/-- The launch datum in the leading symbol. -/
def launch (i : ℕ) :=
  let y := (D.white n).atMix z i
  ((front (clean D.τ)).y y.1 y.2.1 y.2.2.1 y.2.2.2,y.2.2.2)

omit [Built] [Scale] [Fact Scale.Ok] in
lemma left : D.atTime n z 0 = D.bow.l (pose z) := (D.film n).time_zero z
omit [Built] [Scale] [Fact Scale.Ok] in
lemma right : D.atTime n z (n+1) = D.bow.r (pose z) := (D.film n).time_last z

omit [Scale] [Fact Scale.Ok] in
lemma launch_eq {i : ℕ} (e : i ≤ n) :
    D.launch n z i = ((D.film n).pred z (D.center n z) i,(D.center n z).k i) := by
  simp only [launch,Roll.atMix,Roll.p,Negative.mix_focus _ _ _ e]; rfl

structure Path : Prop where
  metric : D.bow.g = metric (clean D.τ)
  carrier : Carrier (Ch.metric (clean D.τ)) (blank D.τ)
  diff (i : ℕ) : i ≤ n → 0 < D.atTime n z (i+1) - D.atTime n z i
  q : 0 < z .q
  nz : (D.bow.start (pose z)).2 ≠ 0
  along : ∀ s e t, e.2 ≠ 0 → Along (clip (clean D.τ)) s e t
  inner (s : ℝ) : s ∈ D.bow.times (pose z) → rad (D.line z s).1 ≤ 0.1289
  launch (i : ℕ) : i ≤ n → D.launch n z i = rescale (z .q) (D.point n z i)
  j (i : ℕ) : i ≤ n → 0 < (D.white n).j z i

namespace Path

omit [Scale] [Fact Scale.Ok]
variable {D n z} {i j k : ℕ} (h : Path D n z)
include h

lemma met : D.bow.g = WJ.LC.met (clip (clean D.τ)) :=
  h.metric.trans (by rw [Ch.metric])

lemma mono (e : i ≤ j) (a : j ≤ n+1) : D.atTime n z i ≤ D.atTime n z j := by
  induction j, e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (Nat.le_of_succ_le a)).trans
      (sub_pos.mp (h.diff j (Nat.le_of_succ_le_succ a))).le

lemma time (a : i ≤ n+1) : D.atTime n z i ∈ D.bow.times (pose z) := by
  rw [Bow.times, ← D.left n z, ← D.right n z]
  exact ⟨h.mono (Nat.zero_le _) a,h.mono a le_rfl⟩

lemma between (a : i ≤ n+1) (b : j ≤ n+1) :
    Set.uIcc (D.atTime n z i) (D.atTime n z j) ⊆ D.bow.times (pose z) :=
  Set.OrdConnected.uIcc_subset Set.ordConnected_Icc (h.time a) (h.time b)

lemma lives (t : ℝ) : Lives D.bow.g (D.bow.l (pose z)) (D.bow.start (pose z)) t := by
  rw [h.met]; exact (h.along _ _ _ h.nz).lives

lemma ne (i : ℕ) : (D.point n z i).2 ≠ 0 := (h.lives _).finish.2

lemma ride (i : ℕ) (s : ℝ) :
    Bichar.ray (WJ.LC.met (clip (clean D.τ))) (D.atTime n z i) (D.point n z i) s =
      D.line z s := by
  rw [← h.met]; exact (h.lives _).comp (h.lives _)

lemma ray (i : ℕ) (s : ℝ) :
    Bichar.ray (Ch.metric (clean D.τ)) (D.atTime n z i) (D.point n z i) s =
      D.line z s := by rw [Ch.metric,h.ride]

lemma route (i : ℕ) (s : ℝ) :
    Along (clip (clean D.τ)) (D.atTime n z i) (D.point n z i) s :=
  h.along _ _ _ (h.ne i)

lemma through (a : i ≤ n+1) (b : j ≤ n+1) :
    Bichar.Through (Ch.metric (clean D.τ)) strip (D.atTime n z i)
      (D.point n z i) (D.atTime n z j) := by
  rw [Ch.metric]
  refine ⟨(h.route ..).lives,fun s e => ?_⟩
  change rad (sp _) < _
  rw [h.ride, sp_tx]
  exact lt_of_le_of_lt (h.inner _ (h.between a b e)) (by norm_num)

lemma rate_pos (i : ℕ) : 0 < D.atRate n z i :=
  speed_pos (h.route i 0).lives.start

lemma trip_self (i : ℕ) : D.trip n z i i = 1 := by
  rw [trip,sub_self,Real.exp_zero,one_smul,transport0_self (h.route i 0).lives.start,map_one]

lemma trip_mul (i j k : ℕ) :
    D.trip n z j k * D.trip n z i j = D.trip n z i k := by
  have e := (h.route i (D.atTime n z j)).cocycle0 (h.route i (D.atTime n z k))
  rw [h.ride, ← point] at e
  rw [trip,trip,trip,smul_mul_assoc,mul_smul_comm,← map_mul,e,smul_smul,← Real.exp_add,
    add_comm, sub_add_sub_cancel]

lemma trip_eq (i j : ℕ) :
    D.trip n z i j = D.ratio n z i j • castM (D.blink n z i j) := by
  rw [trip,blink,spark,transport0,h.ride,map_smul,map_smul,neg_sub,smul_comm]
  rfl

end Path

omit [Scale] [Fact Scale.Ok]
lemma frost (m : Fld) (i : ℕ) (x : Patch) : (D.roll n m).frost z i x = 1 := by
  change 1 * 1 * 1 = (1:ℝ); simp

lemma leading (A : Cast) (i : ℕ) :
    (D.white n).leading z A i =
      Real.exp (-(D.white n).light z i) •
        (D.white n).N.pull z i ((D.white n).p z i) •
          A ((D.white n).pulse i) ((D.white n).atMix z i) := by
  rw [Roll.leading, Roll.slot, D.frost, one_smul]; rfl

lemma main_eq (i : ℕ) (p : Bool) :
    D.main p ((D.white n).atMix z i) =
      (if p then coin (clip (clean D.τ)) (D.atTime n z i) (D.launch n z i) else 1) •
        (D.white n).j z i • castM (transport0 (clip (clean D.τ))
          (D.atTime n z i) (D.launch n z i) (D.atTime n z (i+1))) := by
  simp only [main, lead, Roll.j, sideJ, launch]
  rfl

end
end Day

namespace Roll

section
omit [Scale] [Fact Scale.Ok]
variable {n : ℕ} (R : Roll n) (a : Cast)

def tinted := {R with flash := a}

lemma tinted_leading (z : W) : (R.tinted a).leading z = R.leading z := rfl
lemma tinted_cast : (R.tinted a).cast = R.cast := rfl

lemma tinted_aura : (R.tinted a).reel.aura = R.reel.aura := rfl
lemma tinted_reel : (R.tinted a).reel =
    R.reel.tint (fun z => R.slot z a) := rfl

end
end Roll
namespace Day
open Bichar WJ.LC

section
variable [Built] [Bench] [Stock] [Scope] [Master] [UIdx] (D : Day) (n : ℕ) (z : W)
omit [Scale] [Fact Scale.Ok]

lemma roll_eq (m : Fld) : D.roll n m = (D.white n).tinted (D.sw m - D.sw 0) := rfl

lemma roll_cast (m : Fld) : (D.roll n m).cast = D.sw 0 := rfl
lemma roll_flash (m : Fld) : (D.roll n m).flash = D.sw m - D.sw 0 := rfl

lemma roll_leading (m : Fld) : (D.roll n m).leading z = (D.white n).leading z := by
  rw [D.roll_eq,Roll.tinted_leading]

lemma roll_aura (m : Fld) : (D.roll n m).reel.aura = (D.white n).reel.aura := by
  rw [D.roll_eq,Roll.tinted_aura]

lemma fee (i : ℕ) :
    D.feeOn n z i (i+1) =
      (D.white n).N.pull z i ((D.white n).p z i) •
        (if (D.white n).pulse i then
          coin (clip (clean D.τ)) (D.atTime n z i)
            (rescale (z .q) (D.point n z i)) else 1) := by
  by_cases e : i = 0
  · rw [e,feeOn,ite_eq_left (by decide)]; unfold toll
    have g : (D.white n).pulse 0 = D.imp := by simp [Roll.pulse]; rfl
    rw [g]; rfl
  simp [feeOn,e,Negative.pull,Roll.pulse]

namespace Path
variable {D n z} {i j : ℕ} (h : Path D n z)
include h
lemma dim (a : i ≤ n) :
    Real.exp (-(D.white n).light z i) * (D.white n).j z i =
      Real.exp (D.atTime n z i - D.atTime n z (i+1)) := by
  rw [Roll.light,neg_add_rev,Real.exp_add,Real.exp_neg (Real.log _),
      Real.exp_log (h.j i a), mul_assoc,inv_mul_cancel₀ (h.j i a).ne',mul_one,
      Negative.timer,neg_sub]
  rfl

lemma seed (a : i ≤ n) :
    D.seeds n z i = D.feeOn n z i (i+1) • D.trip n z i (i+1) := by
  rw [seeds,D.leading,D.main_eq,h.launch i a,transport0_rescale h.q,
      D.fee,smul_assoc,trip,← h.dim a]
  rw [smul_comm (Real.exp _), smul_comm (Real.exp _),smul_smul (Real.exp _)]

lemma product (e : i ≤ j) (a : j ≤ n+1) :
    strand i j (D.seeds n z) = D.feeOn n z i j • D.trip n z i j := by
  induction j, e using Nat.le_induction with
  | base =>
    rw [strand_self,h.trip_self,feeOn,ite_eq_right (by omega),one_smul]
  | succ j e ih =>
    have b : D.feeOn n z j (j+1) * D.feeOn n z i j = D.feeOn n z i (j+1) := by
      by_cases m : j = 0
      · simp [feeOn,m,show i = 0 by omega]
      · simp [feeOn,m,show 0 < j by omega]
    rw [strand_succ _ e,h.seed (Nat.le_of_succ_le_succ a),ih (Nat.le_of_succ_le a),
        smul_mul_assoc,mul_smul_comm,h.trip_mul,smul_smul,b]

end Path
end
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master]
variable {o : Hy ℝ} {D : Hy Day} {n : Hy ℕ} {z : Hy W} {m : Hy Fld} {i : Hy ℕ} {x : Hy Patch}

namespace Scene

variable [Tempo] [BuiltOK] (h : Scene o D n z)
include h

lemma path : Ev (D.Path n z) := by
  filter_upwards [h.bright.metric,h.story.carrier,h.focus.cuts.short,
    h.foundation.pos,h.focus.target.lives,h.story.along,h.foundation.inner,
    h.focus.contact.pred,h.focus.x,h.focus.k,h.white.j_pos]
    with _ m c t q l a b p x k j
  refine ⟨m,c,fun i e => (t i e).1,q,l.start.2,a,b,fun i e => ?_, j⟩
  rw [D.launch_eq n z e,center,p i e,x _ (Nat.le_succ_of_le e),k i e]; rfl

variable {j : Hy ℕ}

lemma ratio (a : Ev (i ≤ n+1)) (b : Ev (j ≤ n+1)) :
    Ratio (metric (clean D.τ)) (D.atTime n z i) (D.point n z i) (D.atTime n z j) := by
  intro s t u v
  have r := h.foundation.ratio s t (filter_all _ => (¡h.path).between ¡a ¡b ¡u)
    (filter_all _ => (¡h.path).between ¡a ¡b ¡v)
  have e (s : Hy ℝ) : Ev (‖(Bichar.ray (metric (clean D.τ)) (D.atTime n z i)
      (D.point n z i) s).2‖ = ‖(D.bow.path (pose z) s).2‖) :=
    h.path.mono fun p => by rw [p.ray]; rfl
  ugrow [r,e s,e t]

lemma blink [AngleAPI] (e : Ev (i ≤ j)) (b : Ev (j ≤ n+1)) : Lim ‖D.blink n z i j‖ :=
  let a := filter_all _ => le_trans ¡e ¡b
  h.story.lim_spark (filter_all _ => (¡h.path).through ¡a ¡b)
    (h.ratio a b) (filter_all _ => (¡h.path).mono ¡e ¡b)

omit [Fact Scale.Ok] [Tempo] [BuiltOK] in
lemma near (a : Ev (i ≤ n+1)) : NearTime o (D.atTime n z i) :=
  h.focus.cuts.near a

lemma rate (a : Ev (i ≤ n+1)) : D.atRate n z i ≐[yc] ‖(D.point n z i).2‖ :=
  (h.story.art o).speed (h.near a) (h.path.mono fun p => p.ne i)

lemma rate_sub (a : Ev (i ≤ n+1)) : D.atRate n z i ≐[sub] 1 :=
  let r : ‖(D.point n z i).2‖ ≐[sub] 1 := h.focus.target.freq (D.atTime n z i)
    (filter_all _ => (¡h.path).time ¡a)
  ⟨((h.rate a).1.mono level_le_sub).trans r.1, r.2.trans ((h.rate a).2.mono level_le_sub)⟩

omit [Fact Scale.Ok] [Tempo] [BuiltOK] in
lemma first : ‖(D.point n z 0).2‖ ≐[yc] 1 := by
  have e : Ev (‖((D.film n).center z D.bow).k 0‖ = ‖z .q‖ * ‖(D.point n z 0).2‖) :=
    h.focus.k.mono fun k => by rw [k 0 (Nat.zero_le _),norm_smul]; rfl
  ugrow [e,h.foundation.q,h.focus.contact.first]

omit [Fact Scale.Ok] [Tempo] [BuiltOK] in
lemma last : ‖(D.point n z (n+1)).2‖ ≐[yc] 1 := by
  have e : Ev (‖(D.film n).p z ((D.film n).center z D.bow) n‖ =
      ‖z .q‖ * ‖(D.point n z (n+1)).2‖) :=
    h.focus.p.mono fun k => by rw [k n le_rfl,norm_smul]; rfl
  ugrow [e,h.foundation.q,h.focus.contact.last]

lemma rate_pos (i : Hy ℕ) : Ev (0 < D.atRate n z i) := h.path.mono fun p => p.rate_pos i

lemma sq (i j : Hy ℕ) :
    Ev (D.ratio n z i j * D.ratio n z i j = D.atRate n z i / D.atRate n z j) :=
  h.path.mono fun p => Real.mul_self_sqrt (div_pos (p.rate_pos _) (p.rate_pos _)).le

lemma ratio_sub (a : Ev (i ≤ n+1)) (b : Ev (j ≤ n+1)) :
    D.ratio n z i j ≲[sub] 1 := by
  ugrow [h.sq i j,h.rate_sub a,h.rate_sub b]

lemma ratio_all : D.ratio n z 0 (n+1) ≐[yc] 1 := by
  ugrow [h.sq 0 (n+1),h.rate (.of_forall (Nat.zero_le _)),h.rate (.of_forall le_rfl),h.first,h.last]

lemma ratio_one (e : Ev (i ≤ n)) : D.ratio n z i (i+1) ≲[yc] 1 := by
  have a := e.mono Nat.le_succ_of_le
  have b := e.mono Nat.succ_le_succ
  have w : |D.atTime n z i - D.atTime n z (i+1)| ≲[yc] 1 := by
    exact (Budget.Bound.of_ev_eq (.of_forall (abs_sub_comm ..))).trans (h.white.timer_lim e).abs
  have r : ‖(D.point n z i).2‖ ≲[yc] ‖(D.point n z (i+1)).2‖ *
      Real.exp |D.atTime n z i - D.atTime n z (i+1)| :=
    h.foundation.ratio _ _ (filter_all _ => (¡h.path).time ¡b)
      (filter_all _ => (¡h.path).time ¡a)
  ugrow [h.sq i (i+1),r,h.rate a,h.rate b,h.rate_pos (i+1),exp_limited w]

omit [Fact Scale.Ok] [Tempo] [BuiltOK] in
lemma launch_coin :
    ‖coin (clip (clean D.τ)) (D.atTime n z 0)
      (rescale (z .q) (D.point n z 0))‖ ≐[yc] 1 := by
  let e : Hy Phase := rescale (z .q) (D.point n z 0)
  have b : ‖e.2‖ ≐[yc] 1 := by
    have v : Ev (‖e.2‖ = ‖z .q‖ * ‖(D.point n z 0).2‖) := .of_forall (norm_smul ..)
    ugrow [v,h.first,h.foundation.q]
  have nz := b.2.nz (.of_forall one_ne_zero)
  have w := (h.story.art o).speed (e := e) (h.near (.of_forall (Nat.zero_le _)))
    (by simpa using nz)
  change ‖coin _ _ e‖ ≐[yc] 1
  simp only [coin,norm_inv,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  ugrow [w,b]

omit h [Scale] [Fact Scale.Ok] [Tempo] [BuiltOK] [Gait] [Built] [Bench] [Stock] [Scope]
  [Device] [Cal.Program] [Master] in
private lemma cond {x : Hy ℂ} (p : Hy Prop) [∀ [UIdx], Decidable p]
    (a : ‖x‖ ≐[yc] 1) : ‖if p then x else 1‖ ≐[yc] 1 := by
  by_cases b : Ev p
  · have v : Ev (‖if p then x else 1‖ = ‖x‖) := b.mono fun t => by simp [t]
    ugrow [v,a]
  · have v : Ev (‖if p then x else 1‖ = 1) := (ev_not.mpr b).mono fun t => by simp [t]
    ugrow [v]

lemma toll : ‖D.toll n z‖ ≐[yc] 1 := by
  have p : D.pull n z ≐[yc] 1 := h.white.pull_unit (.refl _)
  simp only [Day.toll,norm_smul,Real.norm_eq_abs]
  ugrow [p,cond D.imp h.launch_coin]

lemma fee (i j : Hy ℕ) : ‖D.feeOn n z i j‖ ≐[yc] 1 := cond _ h.toll

variable [AngleAPI]

lemma product (e : Ev (i ≤ j)) (b : Ev (j ≤ n+1)) :
    ‖strand i j (D.seeds n z)‖ ≲[yc] D.ratio n z i j := by
  have c : ‖castM (D.blink n z i j)‖ ≲[yc] 1 :=
    (Warm.of_lim (h.blink e b)).limited (.const _)
      (.of_forall fun _ _ => castM.toLinearMap.continuous_of_finiteDimensional.continuousAt)
  have v : Ev (‖strand i j (D.seeds n z)‖ = ‖D.feeOn n z i j‖ *
      (|D.ratio n z i j| * ‖castM (D.blink n z i j)‖)) := by
    filter_upwards [h.path,e,b] with _ p a u
    rw [p.product a u,p.trip_eq,norm_smul,norm_smul,Real.norm_eq_abs]
  ugrow [v,h.fee i j,c]

lemma held : Held n (D.seeds n z) :=
  fun _ _ m =>
    let e := m.mono And.left
    let b := m.mono And.right
    ((h.product e b).mono level_le_sub).trans
      (h.ratio_sub (m.mono fun t => le_trans t.1 t.2) b)

lemma seed_lim (e : Ev (i ≤ n)) : Lim ‖D.seeds n z i‖ := by
  simpa only [strand_succ _ le_rfl,strand_self,mul_one] using
    (h.product (.of_forall (Nat.le_succ _)) (e.mono Nat.succ_le_succ)).trans (h.ratio_one e)

omit [AngleAPI] in
lemma primary :
    ∃ k : Hy ℂ, ‖k‖ ≐[yc] 1 ∧ Ev (D.primary n z =
      k • Real.exp (D.bow.l (pose z) - D.bow.r (pose z)) •
        (transportHalf (clip (clean D.τ)) (D.bow.l (pose z))
          (D.bow.start (pose z)) (D.bow.r (pose z))).map Complex.ofReal) := by
  refine ⟨(D.white n).reel.aura z *
    (D.feeOn n z 0 (n+1) * ↑(D.ratio n z 0 (n+1))), ?_, ?_⟩
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    ugrow [h.aura,h.fee 0 (n+1),h.ratio_all]
  · filter_upwards [h.path] with _ p
    have w : D.point n z 0 = D.bow.start (pose z) := by
      rw [point,line,Bow.path,D.left,Bichar.ray_self]
    rw [Day.primary,Roll.primary,← seeds,p.product (Nat.zero_le _) le_rfl,
      p.trip_eq,Day.blink,spark,w,D.left,D.right,neg_sub,map_smul]
    simp only [mul_smul,Complex.coe_smul]
    rfl

end Scene
end Day

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
