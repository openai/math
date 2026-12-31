module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.ResetSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CC.PacketSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE
open Two Final Metric

variable {D : Dim} {T : Type}

/-! ## Nominal comparison tick -/

/-- Comparison error representative after removing four-π turns and the
command. Independent of the private record except for its scalar radix
value `M`, which here is an independent real argument. -/
structure Comparison (D : Dim) where
  map : ℝ → Arr D.d
  response : Response D
  laps : ℤ

namespace Comparison

/-- Chart for comparison-error estimates. Parameter radii and offset
radius are scaled independently. -/
def chart {d : ℕ} (k : Knobs) (L : ℝ) (a : Param) (q : ℝ)
    (p : Loc d) : Loc d :=
  (a + (L ^ (-k.A)) • p.1, (L ^ (q * k.A)) • p.2)

/-- Predicted translation term. -/
def transl (c : Comparison D) (a : Param) (h : ℝ) (p : Param) : PC D.d :=
  h⁻¹ • c.response.V (p - a)

/-- Center propagation time in triple units. -/
def time (c : Comparison D) (a : Param) (g : Prim D.d) : ℝ :=
  (c.map 0).clock g (a, 0)

/-- Bounds in the chart at offset exponent `q`. -/
structure Bounds (c : Comparison D) (k : Knobs) (L : ℝ) (a : Param) (h : ℝ)
    (g : Prim D.d) (q : ℝ) : Prop where
  regular : ∀ p : ℝ × Loc D.d, ‖p‖ < 2 → (c.map p.1).Reg g g (chart k L a q p.2)
  reduced : ABound 2
    (fun p : ℝ × Loc D.d =>
      let x := chart k L a q p.2
      (c.map p.1).f x - x.2 - c.transl a h x.1)
    0 (L ^ (-0.5 * k.A))
  angle : ABound 2
    (fun p : ℝ × Loc D.d =>
      (c.map p.1).yaw g (chart k L a q p.2) - L ^ (-0.99 * k.A))
    0 (L ^ (k.tiny + (q - 1) * k.A))
  clock : ABound 2
    (fun p : ℝ × Loc D.d =>
      (c.map p.1).clock g (chart k L a q p.2) - c.time a g)
    0 (L ^ (k.tiny + (q - 1) * k.A))

/-- The CF.2 comparison estimates, including on a large offset ball.
Gauge here should be `symmetric` in h-units. For normalized domains
in the sense of CF, one restricts α to more precise scales. -/
structure Good (c : Comparison D) (k : Knobs) (L : ℝ) (a : Param) (h : ℝ)
    (g : Prim D.d) : Prop where
  response_good : c.response.Good (L ^ k.tiny)
  time_lower : L ^ k.ρ ≤ c.time a g
  time_upper : c.time a g ≤ L ^ k.tiny
  laps_small : |totalYaw c.laps| ≤ L ^ k.tiny
  bounds : ∀ q ∈ Set.Icc 0 0.04325, c.Bounds k L a h g q

end Comparison

namespace Tick

/-- Shared between ticks, including different pointers, at a fixed setting. -/
structure Book (D : Dim) where
  cmp : Comparison D
  len : ℕ
  long : ℕ
  longRead : PC D.d × ℝ × ℝ

def gauge (S : Track D.d T) (h : ℝ) : Prim D.d :=
  symmetric D.d (hScale S.gauge.scale h)

def changeUnits (S : Track D.d T) (h : ℝ) : Arr D.d :=
  unit D.d S.gauge.scale h

/-- Tick-book properties; `longDom` denotes matched inputs for the long slot,
where a nonzero leading extreme term is sought in CF. -/
structure Book.Good (b : Book D) (k : Knobs) (L : ℝ) (S : Track D.d T)
    (a : Param) (h : ℝ) (longDom : Set (Loc D.d)) : Prop where
  short : b.len ≤ L ^ k.lo 31400
  long_lt : b.long < b.len
  long_mem : (a, b.longRead.1) ∈ longDom
  cmp_good : b.cmp.Good k L a h (gauge S h)

/-- Tick specification for a given digital state. `para` is the tag of the
unique long (parabolic) slot. `cmd` is the lifted command in symmetric h-units;
`i` and `o` are placements in level units. -/
structure One (b : Book D) (k : Knobs) (L : ℝ) (S : Track D.d T) (a : Param)
    (h : ℝ) (para : T) (p : Trail D.d T) (M : ℝ) (cmd i o : Arr D.d) : Prop where
  length : p.len = b.len
  on : p.On S id (a, 0) (L ^ (-0.9565 * k.A)) (L ^ k.tiny) (L ^ (-k.hi 28000))
  start : p.start = i
  stop :
    p.stop * changeUnits S h =
      o * changeUnits S h * cmd * whole b.cmp.laps * b.cmp.map M
  long_tag : ∀ j < p.len, p.tag j = para ↔ j = b.long
  long_close :
    dist (readout S.gauge (p.loc b.long) (a, 0)) b.longRead ≤ L ^ (-0.0005 * k.A)

/-- Window on the initial offsets and parameters used in the locality test.
The inverse radii are a little larger than for `One.on`. -/
def box (k : Knobs) (L : ℝ) (a : Param) (x : Loc D.d) : Loc D.d :=
  (a, 0) + (L ^ (-0.95675 * k.A)) • x

/--
Interpolation over segment deletions at a single slot and a fixed memory.
`I` indexes segments. We have fixed a small subset `u` that this slot is
allowed to read with no continuity requirement. Real parameters near 0
independently interpolate the deletion (replacing by cleared bits)
of each of the remaining segments. Complete deletions have the
small parameter `δ` in deleted segments and 0 elsewhere.

This is how we use the distinction in CF between
discrete reads and reads through small contributions to radix sums.
-/
def Interpolates (b : Book D) (k : Knobs) (L : ℝ) (S : Track D.d T) (a : Param)
    (j : ℕ) {I : Type} [Fintype I] (u : Finset I) (δ : ℝ)
    (p : Finset I → Trail D.d T) : Prop :=
  (∀ s, Disjoint u s → (p s).tag j = (p ∅).tag j) ∧
  ∃ F : (I → ℝ) × Loc D.d → PC D.d × ℝ × ℝ,
    ABound 1 F 0 (L ^ k.tiny) ∧
    ABound 1 (fun x => F x - F 0) 0 (L ^ (-(if j = b.long then k.lo 30200 else k.lo 39500))) ∧
    ∀ s, Disjoint u s → ∀ x, ‖x‖ < 1 →
      readout S.gauge ((p s).loc j) (box k L a x) = F (Mask.mute δ s, x)

end Tick

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

/-! ## The tick contract -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick
open Filter NC Mask Two Final

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}

/-- Nominal bottom ticks indexed by state at one setting.

`start x` for beginning a tick at state x;
`arrival x` when reached after previous tick. In level units. -/
structure Data (E : CB.Engine A) where
  book : Book D
  trail : State → Trail D.d (Lab.Tag E)
  value : State → ℝ
  start : State → Arr D.d
  arrival : State → Arr D.d

variable (l : Lab E) (k : Knobs)

/-- The prescribed motion of a command, in h-units. -/
def command (n : ℕ) (c : Cmd D.d) : Arr D.d :=
  (c.elem (k.eta n : ℂ)).lift.arrSym (hScale (l.s n) (k.h n))

def radius (n : ℕ) : ℝ :=
  scaleL n ^ (-0.9565 * k.A)

def Frame (n : ℕ) (a : Param) (fwd : Bool) (m : Arr D.d) : Prop :=
  Controlled (l.g n) m id (a, 0) (radius k n) (scaleL n ^ k.tiny) ∧
    ∃ t, ∀ x ∈ Metric.ball (a, 0) (radius k n), m.eval x ∈ l.domain fwd n t

abbrev Machine (D : Dim) (k : Knobs) := Mealy k.segments (Cmd D.d)

/-- At this setting. -/
structure Sound (n : ℕ) (a : Param) (M : Machine D k) (T : Data E) : Prop where
  book : T.book.Good k (scaleL n) (l.track true n) a (k.h n) (l.longDom n)
  tick : ∀ x, M.Valid x →
    One T.book k (scaleL n) (l.track true n) a (k.h n) (Lab.special E)
      (T.trail x) (T.value x) (command l k n (M.emit x)) (T.start x) (T.arrival (M.step x))
  start : ∀ x, M.Valid x → Frame l k n a true (T.start x)
  arrival : ∀ x, M.Valid x → Frame l k n a false (T.arrival x)
  join : ∀ x, M.Valid x → M.emit x ≠ Cmd.hatch → T.start x = T.arrival x
  localizes : ∀ ptr j, j < T.book.len →
    ∃ u : Finset (CC.Seg k), u.card ≤ 6 * k.K ∧
      ∀ x, M.Valid x → x.1 = ptr →
        Interpolates T.book k (scaleL n) (l.track true n) a j u (CC.δ k n)
          (fun s => T.trail (CC.deletion k n s x))
  value_le : ∀ x, |T.value x| ≤ 1
  erasable : ∀ x, ∃ g : (CC.Seg k → ℝ) → ℝ, ABound 1 g 0 1 ∧
    ∀ s, T.value (CC.deletion k n s x) = g (Mask.mute (CC.δ k n ^ 2) s)

abbrev Row (D : Dim) := ℕ × Setting D

def ref (i : Row D) : Param := (l.j, i.2.mass k i.1)

variable (S : Setup D)

def Valid (M : Row D → Machine D k) (n : ℕ) (w : Setting D × State) : Prop :=
  w.1.Good S k n ∧ (M (n, w.1)).Valid w.2

def domain (n : ℕ) (w : Setting D × State) : Set (Loc D.d) :=
  Metric.closedBall (ref l k (n, w.1), 0) (radius k n)

def cmpDom (n : ℕ) (a : Param) : Set (Loc D.d) :=
  (Metric.closedBall a (scaleL n ^ (-k.A))) ×ˢ
    (Metric.closedBall 0 (scaleL n ^ (0.04325 * k.A)))

/-- Comparison error at the state in question. -/
def Data.cmp (T : Data E) (x : State) : Arr D.d :=
  T.book.cmp.map (T.value x)

structure Predicts (M : Row D → Machine D k) (T : Row D → Data E) (r Pwr : ℝ) : Prop where
  trail : PredictTrail r Pwr (Valid k S M) (domain l k) l.g
    (fun n w => (T (n, w.1)).trail w.2)
  cmp : Predict r Pwr 100 fun n w x y =>
    Valid k S M n w ∧ x ∈ cmpDom k n (ref l k (n, w.1)) ∧
    y = readout (gauge (l.track true n) (k.h n)) ((T (n, w.1)).cmp w.2) x

/-- Nominal bottom tick result, abstracting from instructions/ROM.
The compiler gives also concrete placements at any hatch. -/
structure Family (M : Row D → Machine D k) (T : Row D → Data E) : Prop where
  sound : ∀ᶠ i in (Setting.ctx S k).l, Sound l k i.1 (ref l k i) (M i) (T i)
  predict : Predicts l k S M T (k.lo 28000) (k.hi 28000)

/-- Seat with packet at a hatch, with lane false at start, true at arrival. -/
def hatch (P : CC.Packet) (p : Priv D) (lane : Bool) (x : State) : Arr D.d :=
  (P.place E k p lane 0 1 x).arr (l.s p.n)

def Hatches (P : CC.Packet) (rom : ℕ) (M : Row D → Machine D k) (T : Row D → Data E) : Prop :=
  ∀ᶠ i in (Setting.ctx S k).l, ∀ x, (M i).Valid x → (M i).emit x = Cmd.hatch →
    (T i).start x = hatch l k P ⟨i.1, rom, i.2⟩ false x ∧
    (T i).arrival x = hatch l k P ⟨i.1, rom, i.2⟩ true x

abbrev machine (c : Row D → Controller (Cmd D.d)) (i : Row D) : Machine D k :=
  (c i).machine k i.1 Cmd.blank

def Compiles (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (l : Lab E), l.Good k → l.ref.2 = S.w.1 →
  ∀ P : CC.Packet, P.Good k → P.Compiles E k →
  ∀ c, Output (Setting.ctx S k) k Cmd.blank Cmd.hatch c →
    ∃ ops : Job D → List (CB.Op A), Index .nc (Job.ctx D) ops ∧
      ∀ rom, Macro.Loads E k false ops rom →
        ∃ T, Family l k S (machine k c) T ∧ Hatches l k S P rom (machine k c) T

def Contract : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
  A.bands = CD.alphabet → E.Spec → ∀ᶠ k in hierarchy, Compiles E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick
