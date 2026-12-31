module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Clean Ribbon binding

See Hb6 (socket readings), Ci (propagation), Ck–Cn and Ve2.
`ColorsOK` is a contract for the marks, gate and socket charts.
Use at each ticket:

* At every tiny request, sharply regular clean faces cut the rays;
  arms meet at each gate; link junctions pair common-center faces.
  The echoes are literal shifts. Time and position are always close to
  the generic marks. Link times are even fixed exactly (so a fixed
  grid can contain them).
* On a live trial, logic resonance holds through `J` modulo powered
  errors, and link mismatch equals prescribed lens through `J`.
* Motion estimates also work under programmed tilt.

See `Actual` for marks and charts on the resulting calendar.
`Binding` predicates apply also there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Hb (Socket Arm)
open Code Stab Ultra Param
open Ultra.Budget (level)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

set_option genSizeOf false
set_option genInjectivity false

/-- Defeq `Cal.gateJump` (output wavelength ratio, see `Cal.BootPlan`). -/
def hingeRatio : Hy (Gate → ℝ) :=
  fun g => if g.kind = .transfer then ((2 : ℝ) ^ (bY * 256))⁻¹ else 1

/-- Normal covector (also `Face.stamp` momentum). -/
def Face.normal (f : Face) : V 4 := fun i => pd i f.phase f.center

/-- Exact normal relation at logic. -/
def Hinge.Resonant (h : Hinge) (r : ℝ) : Prop :=
  (h.arm none).normal = r • ∑ i, Hb.sign i • (h.arm (some i)).normal

/-- Through-order-`J` resonance at logic, modulo powered errors. -/
def Hinge.ResonantJet [Scale] (h : Hy Hinge) (r : Hy ℝ) : Prop :=
  jnorm J (fun x => (h.arm none).phase x - r * h.signed x) h.mark
    ≲[level YY] hh ^ ((300:ℝ) * A)

namespace Binding

variable [Built] [Cal.Device]

/-- Timing/location: near fixed centers at every cycle. -/
structure Timing [Bench] [Stock] [Colors]
    (face : Hy (Socket → ℤ → Face)) (mark : Hy (Gate → ℤ → V 4)) : Prop where
  center_arm : Ev (∀ a ∈ circuit.arms, ∀ i,
    (face (.arm a) i).center = mark a.gate i)
  center_link : Ev (∀ e ∈ circuit.links, ∀ i,
    (face (.link e .unstable) i).center = (face (.link e .stable) i).center)
  rad_face : Ev (∀ x ∈ circuit.sockets, ∀ i, rad (sp (face x i).center) < 0.130)
  time_face : Ev (∀ x ∈ circuit.sockets, ∀ i,
    (face x i).center 0 ∈ Set.Ioo (cal.time i) (cal.time (i+1)))
  rad_mark : Ev (∀ g ∈ circuit.gates, ∀ i, rad (sp (mark g i)) < 0.130)
  time_mark : Ev (∀ g ∈ circuit.gates, ∀ i,
    mark g i 0 ∈ Set.Ioo (cal.time i) (cal.time (i+1)))
  near_face {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    ‖(face x i).center - ((Colors.face generic x 0).center + tx (cal.time i) 0)‖ ≺[level YY] 1
  near_mark {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) (i : Hy ℤ) :
    ‖mark g i - (Colors.mark generic g 0 + tx (cal.time i) 0)‖ ≺[level YY] 1
  time_link : Ev (∀ e ∈ circuit.links, ∀ d i,
    (face (.link e d) i).center 0 =
    (Colors.face generic (.link e .stable) 0).center 0 + cal.time i)

/-- Sharply regular kinematics at one cycle; used with
`hinge` definitionally the faces hinged at `mark`. -/
structure Sharp (face : Hy (Socket → ℤ → Face)) (hinge : Hy (Gate → ℤ → Hinge))
    (red : Hy (Gate → ℤ → RedFuse)) (i : Hy ℤ) : Prop where
  sharp {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) : SharpFace (face x i)
  phase_arm : Ev (∀ a ∈ circuit.arms, (face (.arm a) i).phase (face (.arm a) i).center = 0)
  phase_stable : Ev (∀ e ∈ circuit.links, (face (.link e .stable) i).phase
    (face (.link e .stable) i).center = 0)
  side_link : Ev (∀ e ∈ circuit.links, (face (.link e .unstable) i).side =
    (face (.link e .stable) i).side)
  ingress {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) : Hinge.Ingress (hinge g i)
  logic {g : Hy Gate} (hg : Ev (g ∈ circuit.emitters)) : Hinge.Logic (hinge g i)
  writes {g : Hy Gate} (hg : Ev (g ∈ circuit.writes)) : Hinge.Writes (hinge g i) (red g i)
  resonant : Ev (∀ g ∈ circuit.emitters, (hinge g i).Resonant (hingeRatio g))

/-- Higher phase-jet facts at one cycle. -/
structure Focused [Scale] (t : Hy Trial)
    (face : Hy (Socket → ℤ → Face)) (hinge : Hy (Gate → ℤ → Hinge)) (i : Hy ℤ) :
    Prop where
  lens {e : Hy Link} (he : Ev (e ∈ circuit.links)) :
    LensLike (t.focus e) ((face (.link e .stable) i).diff (face (.link e .unstable) i))
  resonance {g : Hy Gate} (hg : Ev (g ∈ circuit.emitters)) :
    Hinge.ResonantJet (hinge g i) (hingeRatio g)

end Binding

section
variable [Built] [Cal.Device] [Cal.Program] [Bench] [Stock] [Colors]

namespace Colors

/-- Pre-annual clean kinematics at a station, including comparison
to generic. -/
structure Good (s : Hy Station) : Prop where
  timing : Binding.Timing (face s) (mark s)
  at_cycle (i : Hy ℤ) : Binding.Sharp (face s) (hinge s) (red s) i
  match_T : Ev (∀ g ∈ circuit.writes, ∀ i x,
    (red s g i).T x = (hinge s g i).U x 0 + (red s g i).V x * (red s g i).B x)
  near_phase {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    jnorm J ((face s x i).phase - (face generic x i).phase) (face generic x i).center
      ≺[level YY] 1
  near_side {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    jnorm J ((face s x i).side - (face generic x i).side) (sp (face generic x i).center)
      ≺[level YY] 1
  near_frame {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    ‖frame s g - frame generic g‖ ≺[level YY] 1
  near_scale {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    scale s g - scale generic g ≺[level YY] 1

structure Motion [Scale] (s s' : Hy Station) (a : Hy ℝ) : Prop where
  near {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    NearFace (face s x i) (face s' x i) a
  mark {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) (i : Hy ℤ) :
    ‖mark s g i - mark s' g i‖ ≲[sub] hh ^ a
  frame {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    ‖frame s g - frame s' g‖ ≲[sub] hh ^ a
  scale {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    scale s g - scale s' g ≲[sub] hh ^ a

end Colors

open Colors

class ColorsOK : Prop where
  std_face : Std YY face
  std_mark : Std YY mark
  std_frame : Std YY frame
  std_scale : Std YY scale
  std_red : Std YY red
  face_add : Ev (∀ s x i j, face s x (i+j) = (face s x i).echo (cal.time j))
  mark_add : Ev (∀ s g i j, mark s g (i+j) = mark s g i + tx (cal.time j) 0)
  hinge_add : Ev (∀ s g i j, hinge s g (i+j) = (hinge s g i).echo (cal.time j))
  red_add : Ev (∀ s g i j, red s g (i+j) = (red s g i).echo (cal.time j))
  axes : ∃ o : Hy (Arm → Fin 2 → Fin 3), Ev (∀ s a i x,
    (face s (.arm a) i).side (sp (face s (.arm a) i).center + x) = fun j => x (o a j))

  gate_inj : Ev (Set.InjOn (fun g => mark generic g 0 0) circuit.gates)
  link_inj : Ev (Set.InjOn (fun e => (face generic (.link e .stable) 0).center 0) circuit.links)
  apart : Ev (∀ g ∈ circuit.gates, ∀ e ∈ circuit.links,
    mark generic g 0 0 ≠ (face generic (.link e .stable) 0).center 0)
  good_generic : Colors.Good generic
  good {q : Hy Req} (hq : IsTiny q) : Colors.Good (factory q)
  focused [Scale] {t : Hy Trial} (ht : Trial.Live t) (i : Hy ℤ) :
    Binding.Focused t (face (factory t.req)) (hinge (factory t.req)) i
  close [Scale] {t u : Hy Trial} (ht : Trial.Live t) (hu : Trial.Live u)
    (e : Trial.Close t u) : Motion (factory t.req) (factory u.req) (400 * A)
  twist [Scale] {t u : Hy Trial} (ht : Trial.Live t) (hu : Trial.Live u)
    (e : Ev (t.Twist u (hh ^ (0.98:ℝ)))) : Motion (factory t.req) (factory u.req) 0.8

namespace ColorsOK

variable [ColorsOK]

lemma face_echo (s : Hy Station) (x : Hy Socket) (i : Hy ℤ) :
    Ev (face s x i = (face s x 0).echo (cal.time i)) := by
  filter_upwards [face_add] with _ h
  simpa only [zero_add] using h s x 0 i

lemma mark_echo (s : Hy Station) (g : Hy Gate) (i : Hy ℤ) :
    Ev (mark s g i = mark s g 0 + tx (cal.time i) 0) := by
  filter_upwards [mark_add] with _ h
  simpa only [zero_add] using h s g 0 i

lemma hinge_echo (s : Hy Station) (g : Hy Gate) (i : Hy ℤ) :
    Ev (hinge s g i = (hinge s g 0).echo (cal.time i)) := by
  filter_upwards [hinge_add] with _ h
  simpa only [zero_add] using h s g 0 i

lemma red_echo (s : Hy Station) (g : Hy Gate) (i : Hy ℤ) :
    Ev (red s g i = (red s g 0).echo (cal.time i)) := by
  filter_upwards [red_add] with _ h
  simpa only [zero_add] using h s g 0 i

lemma std_hinge : Std YY hinge := by
  unfold hinge
  ustd [std_face, std_mark]

end ColorsOK

end

/-! ## Using the timing facts -/

namespace Binding

open scoped Topology
open Filter Colors

variable [Cal.Device]

/-- Timestamp with cycle and shadow. This packages separation from
the cycle endpoints. If timestamps are very close, cycles and shadows
agree (`Moment.eq_of_close`). -/
structure Moment (t : Hy ℝ) (i : Hy ℤ) (τ : Hy ℝ) : Prop where
  std : Std YY τ
  span : Ev (τ ∈ Set.Ioo 0 cal.P)
  near : t - cal.time i - τ ≺[level YY] 1

namespace Moment
open scoped Ultra.Grow

variable {i j : Hy ℤ} {t t' τ τ' : Hy ℝ} (h : Moment t i τ)
include h

lemma close (e : t' - t ≺[level YY] 1) : Moment t' i τ where
  std := h.std
  span := h.span
  near := by
    have : t' - t + (t - cal.time i - τ) ≺[level YY] 1 := by ugrow [h.near, e]
    simpa only [← add_sub_assoc, sub_add_cancel] using this

lemma nearAt : NearAt YY (𝓝 τ) (t - cal.time i) :=
  (nearAt_real_iff h.std).mpr h.near

variable [Cal.DeviceOK]

lemma interior : Ev (t ∈ Set.Ioo (cal.time i) (cal.time (i+1))) := by
  have w : Ev (t - cal.time i ∈ Set.Ioo 0 cal.P) :=
    h.nearAt (fun x => x ∈ Set.Ioo 0 cal.P) (by ustd [std_cal_P]) <|
      h.span.mono fun he => Ioo_mem_nhds he.1 he.2
  filter_upwards [w] with _ e
  exact ⟨sub_pos.mp e.1, by rw [Calendar.time_add_one]; exact sub_lt_iff_lt_add'.mp e.2⟩

lemma cycle : Ev (cal.cycle t = i) :=
  h.interior.mono fun e => cal.cycle_eq_iff.mpr ⟨e.1.le, e.2⟩

lemma eq_of_close (h' : Moment t' j τ') (e : t - t' ≺[level YY] 1) :
    Ev (i = j) ∧ Ev (τ = τ') := by
  have h'' := h'.close e
  have w : Ev (i = j) := by
    filter_upwards [h.cycle, h''.cycle] with _ a b using a.symm.trans b
  exact ⟨w, nearAt_unique h.std h''.std h.nearAt fun s hs he => by
    filter_upwards [w, h''.nearAt s hs he] with _ hij e
    rwa [hij]⟩

lemma margin :
    ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧
      Ev (t ∈ Set.Ioo (cal.time i + r) (cal.time (i+1) - r)) := by
  have : Ev (∃ r : ℝ, 0 < r ∧ τ ∈ Set.Ioo r (cal.P - r)) := by
    filter_upwards [h.span] with _ e
    obtain ⟨r, hr, bound⟩ := exists_between (lt_min e.1 (sub_pos.mpr e.2))
    exact ⟨r, hr, (lt_min_iff.mp bound).1, lt_sub_comm.mp (lt_min_iff.mp bound).2⟩
  obtain ⟨r, hr, he⟩ := (show Std YY (fun r : ℝ => 0 < r ∧ τ ∈ Set.Ioo r (cal.P - r))
    by ustd [std_cal_P, h.std]).ev_exists.mp this
  refine ⟨r, hr, he.mono And.left, ?_⟩
  have w : Ev (t - cal.time i ∈ Set.Ioo r (cal.P - r)) :=
    h.nearAt (fun x => x ∈ Set.Ioo r (cal.P - r)) (by ustd [std_cal_P, hr]) <|
      he.mono fun he => Ioo_mem_nhds he.2.1 he.2.2
  filter_upwards [w] with _ e
  rw [Calendar.time_add_one, add_sub_assoc]
  exact ⟨lt_sub_iff_add_lt'.mp e.1, sub_lt_iff_lt_add'.mp e.2⟩

end Moment

private lemma moment_helper {x y : Hy (V 4)} (i : Hy ℤ)
    (hx : ‖x - (y + tx (cal.time i) 0)‖ ≺[level YY] 1) (s : Std YY y)
    (hy : Ev (y 0 ∈ Set.Ioo (cal.time 0) (cal.time (0+1)))) : Moment (x 0) i (y 0) where
  std := s.map (fun v => v 0)
  span := by
    simp only [Calendar.time_add_one, Calendar.time_zero] at hy
    simpa only [zero_add] using hy
  near := fun b => hx (b.trans (.of_abs_le <| .of_forall <| by
    intro
    rw [← sub_add_eq_sub_sub_swap, abs_norm]
    exact norm_le_pi_norm (x - (y + tx (cal.time i) 0)) 0))

namespace Timing

variable [Built] [Cal.Program] [Bench] [Stock] [Colors] [BuiltOK] [StockOK] [ColorsOK]
variable {f : Hy (Socket → ℤ → Face)} {m : Hy (Gate → ℤ → V 4)}
    (h : Timing f m)
include h

lemma face_moment {x : Hy Socket} (hx : Ev (x ∈ circuit.sockets)) (i : Hy ℤ) :
    Moment ((f x i).center 0) i ((face generic x 0).center 0) := by
  have sx : Std YY x :=
    (BuiltOK.std_layout.map (fun c => (c.sockets : Set Socket))).of_mem_finite
      (.of_forall (Finset.finite_toSet _)) hx
  apply moment_helper i (h.near_face hx i)
    (by ustd [ColorsOK.std_face, StockOK.std_generic, sx])
  filter_upwards [ColorsOK.good_generic.timing.time_face, hx] with _ w z using w _ z _

lemma mark_moment {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) (i : Hy ℤ) :
    Moment (m g i 0) i (mark generic g 0 0) := by
  have sg : Std YY g :=
    (BuiltOK.std_layout.map (fun c => (c.gates : Set Gate))).of_mem_finite
      (.of_forall (Finset.finite_toSet _)) hg
  apply moment_helper i (h.near_mark hg i)
    (by ustd [ColorsOK.std_mark, StockOK.std_generic, sg])
  filter_upwards [ColorsOK.good_generic.timing.time_mark, hg] with _ w z using w _ z _

lemma mark_inj [Cal.DeviceOK] {g g' : Hy Gate} {i j : Hy ℤ}
    (hg : Ev (g ∈ circuit.gates)) (hg' : Ev (g' ∈ circuit.gates))
    (e : m g i 0 - m g' j 0 ≺[level YY] 1) :
    Ev (g = g' ∧ i = j) := by
  obtain ⟨a, b⟩ := (h.mark_moment hg i).eq_of_close (h.mark_moment hg' j) e
  filter_upwards [a, b, ColorsOK.gate_inj, hg, hg'] with _ a b hinj c d using ⟨hinj c d b, a⟩

end Timing

end Binding

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
