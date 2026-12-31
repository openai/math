module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.Lineup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriDisk
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Basics
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

-- Calibrate lemmas under common hypotheses throughout each stage.

variable [Scale]

open Trip Beam GramTriple Loom

open Terminal (units)

/-!
## Mounted plots
Tests for Gram/shape analyticity on a panel, and analyticity of the
whole matrix through a hit.
-/

lemma disc_rotate {P : 𝓡 → GramTriple} (d : Disc P) {f} (df : Disc f) :
    Disc (fun z => (P z).rotate (f z)) :=
  let v {q} (h : Disc q) : Disc (fun z => (P z).leg (q z)) :=
    (h.fst.smul d.fst.fst).add (h.snd.smul d.fst.snd)
  ((v df.fst).prodMk (v df.snd)).prodMk d.snd

lemma disc_ky {P : 𝓡 → GramTriple} (d : Disc P) : Disc (fun z => (P z).ky) :=
  (d.fst.fst.dot (d.fst.snd.cross d.snd)).smul (d.snd.cross d.fst.fst)

/-- Getting shape panes given uniform sizes in the two channels. -/
lemma pane_of_tri {P : 𝓡 → GramTriple} (d : Disc P) (valid : (P 0).Valid)
    {q a} (uq : ∀ z ∈ units, ‖(P z).shape.Q‖ = q)
    (ud : ∀ z ∈ units, ‖(P z).D‖ = a) :
    Pane (fun z => (P z).shape) := by
  refine .auto (GramTriple.disc_shape d valid ?_ ?_) uq ud
  · exact fun _ hz => (ud _ (unit_mem hz)).trans (ud _ unit₀).symm
  · exact fun _ hz => (uq _ (unit_mem hz)).trans (uq _ unit₀).symm

/-- The two channel sizes can be tracked using only polynomial vectors. -/
lemma pane_ky {P : 𝓡 → GramTriple} (d : Disc P) (valid : ∀ z ∈ units, (P z).Valid)
    {q a} (uq : ∀ z ∈ units, ‖(P z).ky‖ = q)
    (ud : ∀ z ∈ units, ‖(P z).d‖ = a) :
    Pane (fun z => (P z).shape) :=
  pane_of_tri d (valid _ unit₀) (q := (a / q) ^ 2)
    (fun _ hz => by rw [Ellipse.norm_Q (valid _ hz), uq _ hz, ud _ hz])
    (fun _ hz => (GramTriple.norm_D _).trans (ud _ hz))

variable [p : Params] [HarmonicTransfer.FarApart]

section
variable [Trip]

abbrev RoadPane (g : 𝓡 → Test) :=
  ∀ t ∈ road, Pane (fun z => g z t)

section

omit [HarmonicTransfer.FarApart]

lemma RoadPane.clock {g} (p : RoadPane g)
    (m : ∀ z ∈ units, Moves (g z)) {t} (ht : t ∈ road) :
    Disc (fun z => pathT (g z) t) :=
  Disc.ci (fun _ hs => (p _ (subroad launch_mem ht hs)).Q)
    (fun _ hz => (m _ (unit_mem hz)).Q_reg.ni.mono (subroad launch_mem ht))

lemma RoadPane.lit {g} (p : RoadPane g) : LitPane g := fun _ ht => p _ (route ht)

/-- Forward-analytic one shot. Open-panel analyticity suffices
(the larger units hypothesis for trajectories is just convenience). -/
lemma disc_hit {P} (d : Disc P) {F G : 𝓡 → Sharp.Path} {a}
    (s : ∀ z ∈ units, Steady (F z))
    (f : ∀ t ∈ road, Disc (fun z => F z t))
    (p : RoadPane (fun z => shapeOf (F z) (P z)))
    (da : Disc a)
    (hit : ∀ z ∈ units, Hit (P z) (F z) (G z) (a z))
    {t} (ht : t ∈ road) :
    Disc (fun z => G z t) := by
  have tri := fun t ht => disc_push d (f t ht)
  have valid := fun z hz => (hit z hz).valid
  have T := p.clock (fun _ hz => (s _ hz).moves (valid _ hz)) ht
  have cost (t) (ht : t ∈ road) :
      Disc (fun z => axialCost ((P z).push (F z t))) :=
    (disc_axial (tri t ht) (p t ht).invD (tri t ht).fst.fst).neg.mul (p t ht).Q
  have i := subroad launch_mem ht
  have A : Disc (fun z => axle (F z) (P z) t) :=
    Disc.ci (fun _ hs => cost _ (i hs))
      (fun _ hz => ((s _ (unit_mem hz)).axial_reg (valid _ (unit_mem hz))).ni.mono i)
  have v : Disc (fun z => a z • offset (F z) (P z) t) :=
    da.smul ((T.smul (tri t ht).fst.fst).add (A.smul (tri t ht).snd))
  have update : Disc (fun z => Matrix.vecMulVec (a z • offset (F z) (P z) t) (P z).ky) :=
    Disc.of_entry fun i j => (v.apply i).mul ((disc_ky d).apply j)
  exact ((f t ht).add update).congr (fun _ hz => ((hit _ (unit_mem hz)).matrix ht).symm)

end

end

/-!
## Spatial panel widths

We use repeated tightening of the entrance widths to get the next
rotation inversion. Disc Gauss bounds are obtained from through-patch
estimates on values, including when we need a division by another
scale.
-/

section

/-- Horizontal cost exponent (base κ), vertical scale. Widths are reciprocals. -/
structure Width where
  horiz : ℝ
  vert : ℚ

namespace Width

abbrev lamp : Width := ⟨0.002, 800.1⟩
abbrev raw : Width := ⟨0.005, 800.15⟩
abbrev turn : Width := ⟨0.01, 800.24⟩
abbrev target : Width := ⟨0.013, 800.28⟩
abbrev gear : Width := ⟨0.016, 800.32⟩
abbrev pivot : Width := ⟨0.022, 800.36⟩
abbrev frame : Width := ⟨0.03, 800.5⟩
abbrev watch : Width := ⟨0.90, 800.7⟩
abbrev voice : Width := ⟨0.976, 800.8⟩

abbrev h (w : Width) := (high w.horiz)⁻¹
abbrev v (w : Width) := (cost w.vert)⁻¹

abbrev box (w : Width) := steps w.horiz w.vert

def Stable (w : Width) (U : Set AsymptoticVector3) := ∀ x ∈ U, ∀ v ∈ w.box, x + v ∈ U

structure Room (w u : Width) (q : ℝ) : Prop where
  tiny : kp (-q) < 1
  horiz : u.h ≤ kp (-q) * w.h
  vert : u.v ≤ kp (-q) * w.v

lemma raw_room : lamp.Room raw 0.002 := by constructor <;> tfast
lemma turn_room : raw.Room turn 0.004 := by constructor <;> tfast
lemma target_room : turn.Room target 0.002 := by constructor <;> tfast
lemma gear_room : target.Room gear 0.002 := by constructor <;> tfast
lemma pivot_room : gear.Room pivot 0.005 := by constructor <;> tfast
lemma frame_room : pivot.Room frame 0.007 := by constructor <;> tfast
lemma watch_room : frame.Room watch 0.869 := by constructor <;> tfast
lemma voice_room : watch.Room voice 0.075 := by constructor <;> tfast
lemma voice_raw : raw.Room voice 0.97 := by constructor <;> tfast

omit [HarmonicTransfer.FarApart] in
lemma Room.subset {w u q} (r : Room w u q) : u.box ⊆ w.box :=
  steps_subset (by trop [r.horiz, r.tiny]) (by trop [r.vert, r.tiny])

end Width

/-- Line carrier; always price through the unit panel. -/
structure Slit where
  x : AsymptoticVector3
  v : AsymptoticVector3

def Slit.atZ (s : Slit) (z : 𝓡) := s.x + z • s.v

omit p [HarmonicTransfer.FarApart] in
lemma Slit.zero (s : Slit) : s.atZ 0 = s.x := by simp [Slit.atZ]

structure Sweep (U : Set AsymptoticVector3) (w : Width) (s : Slit) : Prop where
  shift : s.v ∈ w.box
  through : MapsTo s.atZ units U

variable {U : Set AsymptoticVector3} {w u : Width} {s : Slit} {q : ℝ}

omit [HarmonicTransfer.FarApart] in
lemma Width.Stable.mono (h : w.Stable U) (le : u.box ⊆ w.box) :
    u.Stable U := fun _ hx _ hv => h _ hx _ (le hv)

omit [HarmonicTransfer.FarApart] in
lemma Width.Stable.sweep (h : w.Stable U) (hx : s.x ∈ U) (hv : s.v ∈ w.box) :
    Sweep U w s :=
  ⟨hv, fun _ hz => h _ hx _ (steps_smul (unit_cost hz) hv)⟩

namespace Sweep

omit [HarmonicTransfer.FarApart] in
lemma center (a : Sweep U u s) : s.x ∈ U := s.zero ▸ a.through unit₀

omit [HarmonicTransfer.FarApart] in
lemma mono (a : Sweep U u s) (room : w.Room u q) : Sweep U w s :=
  ⟨room.subset a.shift, a.through⟩

lemma raw (a : Sweep U .raw s) : Sweep U .lamp s := a.mono Width.raw_room
lemma turn (a : Sweep U .turn s) : Sweep U .raw s := a.mono Width.turn_room
lemma target (a : Sweep U .target s) : Sweep U .turn s := a.mono Width.target_room
lemma gear (a : Sweep U .gear s) : Sweep U .target s := a.mono Width.gear_room
lemma pivot (a : Sweep U .pivot s) : Sweep U .gear s := a.mono Width.pivot_room
lemma frame (a : Sweep U .frame s) : Sweep U .pivot s := a.mono Width.frame_room
lemma watch (a : Sweep U .watch s) : Sweep U .frame s := a.mono Width.watch_room
lemma voice (a : Sweep U .voice s) : Sweep U .watch s := a.mono Width.voice_room

variable (a : Sweep U u s) (room : w.Room u q) (stable : w.Stable U)
include a room stable

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [IsUltrametricDist E] [CompleteSpace E]

section

omit [HarmonicTransfer.FarApart]

/-- Get the Gauss gain on passing from `w` to `u`. -/
lemma shift_price (F : AsymptoticVector3 → E)
    (all : ∀ l, Sweep U w l → Disc (fun z => F (l.atZ z)))
    {A} (b : ∀ x ∈ U, ‖F x‖ ≤ A) {z} (hz : z ∈ units) :
    ‖F (s.atZ z) - F (s.atZ 0)‖ ≤ kp (-q) * A := by
  have g : DiscMap 𝓡 U w.box F A := by
    intro x hx v hv
    have e : Sweep U w ⟨x, v⟩ := stable.sweep hx hv
    exact (all _ e).bdisc (fun _ hu => b _ (e.through (unit_mem hu)))
  obtain ⟨m, hm⟩ := NormSurj.exists_eq (K := 𝓡) (by trop [] : 0 < kp (-q))
  have nz : m ≠ 0 := norm_pos_iff.mp (by trop [hm])
  rw [s.zero, ← hm]
  refine g.displacement a.center m nz (hm.trans_lt room.tiny) ?_
  have t := steps_smul (unit_cost hz) a.shift
  exact ⟨show ‖m⁻¹ • z • s.v‖ ≤ w.h by trop [hm, t.1, room.horiz],
    show ‖m⁻¹ • (z • s.v) 2‖ ≤ w.v by trop [hm, t.2, room.vert]⟩

lemma flat (F : AsymptoticVector3 → E)
    (all : ∀ l, Sweep U w l → Disc (fun z => F (l.atZ z)))
    (r : ℝ) (cheap : kp (-q) * r < 1) (uniform : ∀ x ∈ U, ∀ y ∈ U, ‖F x‖ ≤ ‖F y‖ * r) :
    ∀ z ∈ units, ‖F (s.atZ z)‖ = ‖F (s.atZ 0)‖ := by
  intro z hz
  have stay := a.shift_price room stable F all
    (fun _ hx => uniform _ hx _ (a.through unit₀)) hz
  rcases le_or_gt r 0 with h | h
  · trop [stay.trans (mul_nonpos_of_nonneg_of_nonpos (by trop [])
      (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h))]
  · trop [cheap, stay, h]

/-- One narrowing suffices for both the root and Gram reciprocal. -/
lemma pane (F : AsymptoticVector3 → GramTriple)
    (all : ∀ l, Sweep U w l → Disc (fun z => F (l.atZ z)))
    (valid : ∀ x ∈ U, (F x).Valid)
    (r : ℝ) (cheap : kp (-q) * r < 1)
    (axis : ∀ x ∈ U, ∀ y ∈ U, ‖(F x).d‖ ≤ ‖(F y).d‖ * r)
    (span : ∀ x ∈ U, ∀ y ∈ U, ‖(F x).ky‖ ≤ ‖(F y).ky‖ * r) :
    Pane (fun z => (F (s.atZ z)).shape) :=
  pane_ky (all _ (a.mono room)) (fun _ hz => valid _ (a.through hz))
    (a.flat room stable (fun x => (F x).ky)
      (fun _ h => disc_ky (all _ h)) r cheap span)
    (a.flat room stable (fun x => (F x).d)
      (fun _ h => (all _ h).snd) r cheap axis)

lemma inv (F : AsymptoticVector3 → 𝓡)
    (all : ∀ l, Sweep U w l → Disc (fun z => F (l.atZ z)))
    (r : ℝ) (cheap : kp (-q) * r < 1) (uniform : ∀ x ∈ U, ∀ y ∈ U, ‖F x‖ ≤ ‖F y‖ * r) :
    Disc (fun z => (F (s.atZ z))⁻¹) :=
  disc_inv_uniform (all _ (a.mono room)) (a.flat room stable F all r cheap uniform)

end

end Sweep
end

omit [HarmonicTransfer.FarApart] in
lemma Width.Stable.lines {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {w U} (h : Width.Stable w U)
    (f : AsymptoticVector3 → Y) (p : ∀ s, Sweep U w s → Disc (fun z => f (s.atZ z))) :
    ∀ x ∈ U, ∀ v ∈ w.box, Disc (fun z => f (x + z • v)) :=
  fun x hx v hv => p ⟨x, v⟩ (h.sweep hx hv)

/-!
## Studio

This is still on a single short trajectory interval; joint dependence
of all the beams on labels. We state the raw time analyticity input on
slim panels, with a price for the gradient there.
-/

variable [Trip]

/-- Through-time width, raw patch geometry. -/
structure Lamp (o : Beam) (t : 𝓡) (r : ℝ) : Prop where
  grad : ∃ m : ℝ, 0 < m ∧ m * r < 1 ∧
    ∀ s, ‖s - t‖ ≤ r → s ∈ road ∧ ‖o.A s‖ ≤ m
  F : ∀ v : 𝓡, ‖v‖ ≤ r → Disc fun z => o.F (t + z * v)
  A : ∀ v : 𝓡, ‖v‖ ≤ r → Disc fun z => o.A (t + z * v)

namespace Lamp

variable {o t r} (l : Lamp o t r) {v : 𝓡} (hv : ‖v‖ ≤ r)
include l hv

omit [HarmonicTransfer.FarApart] in
lemma axes (a) : Disc (fun z => o.tri a (t + z * v)) :=
  disc_push (.const _) (l.F v hv)

omit [HarmonicTransfer.FarApart] in
lemma shape (h : o.TruePath) (a) : Pane (fun z => o.g a (t + z * v)) := by
  obtain ⟨m, p, pos, b⟩ := l.grad
  have ini := (b t (by simpa using (norm_nonneg _).trans hv)).1
  have heat {s} (hs : ‖s - t‖ ≤ r) :
      ‖(o.g a s).Q‖ = ‖(o.g a t).Q‖ ∧ ‖(o.g a s).D‖ = ‖(o.g a t).D‖ := by
    have range := fun u (hu : u ∈ uIcc t s) =>
      b u ((col_step hu).trans hs)
    have small : m * ‖s - t‖ < 1 := by trop [hs, pos, p]
    refine ⟨h.Q_dial.flat ini (b _ hs).1 p small (fun u hu => ?_),
      h.D_dial.flat ini (b _ hs).1 p small (fun u hu => ?_)⟩
    all_goals trop [h.rates a (range u hu).1, (range u hu).2]
  have stay {z} (hz : z ∈ units) : ‖(t + z * v) - t‖ ≤ r := by
    rw [add_sub_cancel_left]; trop [hv, unit_cost hz]
  exact pane_of_tri (l.axes hv a) (h.valid a (by simpa using ini))
    (fun _ hz => (heat (stay hz)).1) (fun _ hz => (heat (stay hz)).2)

end Lamp

/-- One patch of beams: labels `U`, common direction `e`, through-time
matrices `F` and velocity gradients `A`. `collar` is carried along into
the chart, not used here. -/
structure Studio where
  U : Set AsymptoticVector3
  collar : AsymptoticVector3 → 𝓡
  e : AsymptoticVector2
  F : Event → AsymptoticMatrix3
  A : Event → AsymptoticMatrix3

namespace Studio

variable (j : Studio)

def o (x : AsymptoticVector3) : Beam := ⟨j.e, fun t => j.F (t, x), fun t => j.A (t, x)⟩
def axes (a) (p : Event) := (j.o p.2).tri a p.1
def forms (a) (p : Event) := (j.o p.2).g a p.1
def chart : Chart := ⟨j.U, j.collar, launch, j.axes α, j.A⟩

section

omit [HarmonicTransfer.FarApart]

lemma g (k x) : j.chart.g k x = (j.o x).g (slant k) :=
  funext fun _ => congrArg GramTriple.shape ((j.o x).slanted k _).symm

lemma clock (k x) : j.chart.clock k x = (j.o x).T (slant k) := by
  rw [Chart.clock, j.g]; rfl

lemma light (k) : j.chart.lit k =
    fun p =>
      let n := j.forms (slant k) p
      ((j.axes α p, j.A p), n, n.Q⁻¹, n.D⁻¹) := by
  funext p; rw [Chart.lit, j.g]; rfl

end

abbrev script := road ×ˢ j.U

/-- Through-patch geometry and raw spatial and (two rates of) temporal analyticity. -/
structure Ready : Prop where
  width : Width.lamp.Stable j.U
  frames : RegularOn j.F j.script
  strain : RegularOn j.A j.script
  ray : ∀ x ∈ j.U, (j.o x).TruePath
  F : ∀ t ∈ road, ∀ s, Sweep j.U .lamp s → Disc fun z => j.F (t, s.atZ z)
  A : ∀ t ∈ road, ∀ s, Sweep j.U .lamp s → Disc fun z => j.A (t, s.atZ z)
  low : ∀ x ∈ j.U, ∀ t ∈ Icc (launch + PressureLaw.margin) (hand 12),
    Lamp (j.o x) t (slow 207.98)⁻¹
  late : ∀ x ∈ j.U, ∀ t ∈ Icc (hand (-12)) (finish - PressureLaw.gap 680.97),
    Lamp (j.o x) t (cost 698)⁻¹

namespace Ready

variable {j} (H : j.Ready) {t : 𝓡} {s : Slit} {a : 𝓡}
include H

section

omit [HarmonicTransfer.FarApart]

lemma axes (a) : RegularOn (j.axes a) j.script :=
  reg_push (.const (GramTriple.mount j.e a)) H.frames

lemma valid (a) (p) (hp : p ∈ j.script) : (j.axes a p).Valid :=
  (H.ray _ hp.2).valid a hp.1

lemma forms (a) : RegularOn (j.forms a) j.script :=
  GramTriple.reg_shape.comp (H.axes a) (fun _ hp => H.valid _ _ hp)

lemma positive (a p) (hp : p ∈ j.script) : (j.forms a p).Pos :=
  (H.valid a _ hp).shape_pos

lemma lit_reg (k) : RegularOn (j.chart.lit k) j.script := by
  rw [j.light]
  have g := H.forms (slant k)
  have p := H.positive (slant k)
  exact ((H.axes α).prod H.strain).prod (g.prod
    ((g.fst.fst.inv (fun _ hp => (p _ hp).1.ne')).prod
      (g.snd.inv (fun _ hp => (p _ hp).2.ne'))))

lemma paint (ht : t ∈ road) (w : Sweep j.U .lamp s) (a) :
    Disc (fun z => (j.o (s.atZ z)).tri a t) :=
  disc_push (.const (mount j.e a)) (H.F _ ht _ w)

end

/-- First narrowing, to extract the mounted shape. -/
lemma pane (w : Sweep j.U .raw s) (ha : Sight a) :
    RoadPane (fun z => (j.o (s.atZ z)).g a) := by
  intro t ht
  have d := fun x hx => (H.ray x hx).d_bound ha ht
  have u := fun x hx => ((H.ray x hx).all ha ht).X
  have val := fun x hx => (H.ray x hx).valid a ht
  refine w.pane Width.raw_room H.width (fun x => (j.o x).tri a t)
    (fun _ k => H.paint ht k a) val (cap 352) (by tfast)
    (fun x hx y hy => by trop [d x hx, d y hy]) ?_
  intro x hx y hy
  rw [(val x hx).norm_ky, (val y hy).norm_ky]
  trop [d x hx, d y hy, u x hx, u y hy]

lemma clock (w : Sweep j.U .raw s) (ha : Sight a) (ht : t ∈ road) :
    Disc (fun z => (j.o (s.atZ z)).T a t) :=
  (H.pane w ha).clock (fun _ hz => (H.ray _ (w.through hz)).moves a) ht

lemma width_raw : Width.raw.Stable j.U := H.width.mono Width.raw_room.subset
lemma width_turn : Width.turn.Stable j.U := H.width_raw.mono Width.turn_room.subset
lemma width_target : Width.target.Stable j.U := H.width_turn.mono Width.target_room.subset
lemma width_gear : Width.gear.Stable j.U := H.width_target.mono Width.gear_room.subset
lemma width_pivot : Width.pivot.Stable j.U := H.width_gear.mono Width.pivot_room.subset
lemma width_frame : Width.frame.Stable j.U := H.width_pivot.mono Width.frame_room.subset
lemma width_watch : Width.watch.Stable j.U := H.width_frame.mono Width.watch_room.subset
lemma width_voice : Width.voice.Stable j.U := H.width_watch.mono Width.voice_room.subset

lemma stem (w : Sweep j.U .turn s) :
    Disc (fun z => ((j.o (s.atZ z)).T α turn)⁻¹) :=
  w.inv Width.turn_room H.width_raw (fun x => (j.o x).T α turn)
    (fun _ p => H.clock p .base turn_mem) (cap 353) (by tfast)
    (fun _ hx _ hy => by trop [(H.ray _ hx).turn_size .base, (H.ray _ hy).turn_size .base])

lemma lens (w : Sweep j.U .raw s) (ha : Sight a) {L} (d : Disc L) (ht : t ∈ road) :
    Disc (fun z => (j.o (s.atZ z)).lens a (L z) t) :=
  disc_hit (.const (mount j.e a)) (F := fun z => (j.o (s.atZ z)).F)
    (fun _ hz => (H.ray _ (w.through hz)).steady) (fun _ hu => H.F _ hu _ w.raw)
    (H.pane w ha) d (fun _ hz => (H.ray _ (w.through hz)).lens_hit ha _) ht

lemma lit_sweep (k) (ht : t ∈ road) (w : Sweep j.U .raw s) :
    Disc (fun z => j.chart.lit k (t, s.atZ z)) := by
  rw [j.light]
  have p := H.pane w (view k) _ ht
  exact ((H.paint ht w.raw α).prodMk (H.A _ ht _ w.raw)).prodMk
    (p.disc.prodMk (p.invQ.prodMk p.invD))

variable {x : AsymptoticVector3}

omit [HarmonicTransfer.FarApart] in
lemma lit_time (k) (hx : x ∈ j.U) {r : ℝ} (l : Lamp (j.o x) t r) {v} (hv : ‖v‖ ≤ r) :
    Disc (fun z => j.chart.lit k (t + z * v, x)) := by
  rw [j.light]
  have p := l.shape hv (H.ray _ hx) (slant k)
  exact ((l.axes hv α).prodMk (l.A _ hv)).prodMk
    (p.disc.prodMk (p.invQ.prodMk p.invD))

omit H in
lemma raw_price {b : Beam} (h : b.TruePath) (ht : t ∈ road) (ha : Sight a) :
    ‖((b.tri α t, b.A t), b.g a t, (b.g a t).Q⁻¹, (b.g a t).D⁻¹)‖ ≤ cost 800.1 := by
  have c := h.day t ht
  have f := h.all ha ht
  change max
    (max (max (max ‖(b.tri α t).x‖ ‖(b.tri α t).y‖) ‖(b.tri α t).d‖) ‖b.A t‖)
    (max (max (max ‖(b.g a t).Q‖ ‖(b.g a t).η‖) ‖(b.g a t).D‖)
      (max ‖(b.g a t).Q⁻¹‖ ‖(b.g a t).D⁻¹‖)) ≤ _
  rw [b.y_eq, b.d_eq]
  trop [(h.all .base ht).x, c.y, c.d, c.strain, f.Q, f.η, f.D]

lemma lit (k) : j.chart.Lit k where
  run := ⟨road, open_road, ord, route, H.lit_reg k⟩
  bound := by
    intro p hp
    rw [j.light]
    exact raw_price (H.ray _ hp.2) (route hp.1) (view k)
  spatial p hp := H.width_turn.lines (fun x => j.chart.lit k (p.1, x))
    (fun _ w => H.lit_sweep k (route hp.1) w.turn) _ hp.2
  temporal _ hx _ ht _ hv := H.lit_time k hx (H.low _ hx _ ht) hv
  late _ hx _ ht _ hv := H.lit_time k hx (H.late _ hx _ ht) hv

lemma window (k) (hx : x ∈ j.U) : j.chart.Window k x where
  cap t ht := by
    rw [j.g]
    trop [(H.ray _ hx).speed (view k) (route ht)]
  later _ w := by
    rw [Chart.y, Chart.z, j.g, j.clock]
    exact (H.ray _ hx).later (view k) w
  earlier _ ht := by
    rw [Chart.y, Chart.z, j.g, j.clock]
    exact (H.ray _ hx).earlier (view k) (route ⟨ht.1, ht.2.trans off⟩) ht.2
  dwell _ w := by
    rw [j.g]
    exact (H.ray _ hx).dwell_price (view k) w

lemma motion : j.chart.Motion where
  lead := lead
  unit := Trip.unit _ launch_mem
  valid _ hp := H.valid _ _ ⟨route hp.1, hp.2⟩
  track _ hx _ ht := (H.ray _ hx).tri_dot _ (route (wide_tape ht))
  trace _ hp := (H.ray _ hp.2).trace (route (wide_tape hp.1))
  lit := H.lit
  window k _ := H.window k

end Ready
end Studio
end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
