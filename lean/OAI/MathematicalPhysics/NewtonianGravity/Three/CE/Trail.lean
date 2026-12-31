module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Lift
public import OAI.MathematicalPhysics.NewtonianGravity.Complex

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Two Final Metric

variable {d : ℕ} {T : Type} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reduced location and scalar quantities to predict and bound.
`yaw` takes the target gauge only. -/
def readout (g : Prim d) (a : Arr d) (x : Loc d) : PC d × ℝ × ℝ :=
  (a.f x, a.K x, a.yaw g x)

/-- Regularity and bounds for a single arrow, tested against a chart. -/
structure Controlled (g : Prim d) (a : Arr d)
    (c : E → Loc d) (x : E) (r B : ℝ) : Prop where
  regular : ∀ y ∈ ball x r, a.Reg g g (c y)
  bound : ABound r (readout g a ∘ c) x B

/-- Isolated comparison-slot data with which to test a trail.
`T` indexes the slots (in the direction of calculation); domains are in
the reduced section, including parameter dependence. -/
structure Track (d : ℕ) (T : Type) where
  gauge : Prim d
  act : T → Arr d
  dom : T → Set (Loc d)

/-- Comparison step from nominal prefix `a` to prefix `b`. -/
structure Track.Step (S : Track d T) (c : E → Loc d) (x : E) (r ε : ℝ)
    (t : T) (a b : Arr d) : Prop where
  reaches : ∀ y ∈ ball x r, a.eval (c y) ∈ S.dom t
  regular : ∀ y ∈ ball x r, (S.act t).Reg S.gauge S.gauge (a.eval (c y))
  error : ABound r
    (fun y => readout S.gauge b (c y) - readout S.gauge (S.act t * a) (c y)) x ε

/-- A nominal comparison path.
`loc` maps from the common initial frame (usually offsets), not necessarily
beginning with the identity. Slots `tag` occupy indices `0` through `len - 1`;
locations `loc` at boundaries occupy indices `0` through `len` inclusive.
Orientation (tracing forwards or backwards) is kept outside these data;
`tag` and all maps are already in the direction of calculation. -/
structure Trail (d : ℕ) (T : Type) where
  len : ℕ
  tag : ℕ → T
  loc : ℕ → Arr d

instance [Inhabited T] : Inhabited (Trail d T) :=
  ⟨⟨0, default, fun _ => 1⟩⟩

namespace Trail

variable (p : Trail d T)

def start : Arr d := p.loc 0
def stop : Arr d := p.loc p.len

/-- Concatenate two nominal paths (intended when `p.stop = q.start`). -/
def append (q : Trail d T) : Trail d T where
  len := p.len + q.len
  tag i := if i < p.len then p.tag i else q.tag (i - p.len)
  loc i := if i < p.len then p.loc i else q.loc (i - p.len)

/-- Change initial frame. -/
def right (a : Arr d) : Trail d T where
  len := p.len
  tag := p.tag
  loc i := p.loc i * a

/-- Bounds for a trail. Usually `c = id` and we are testing all inputs in a
ball about `x`; in general we pull back by a chart first. `B` bounds the values
and `ε` bounds individual defects, both on the complex ball in chart variables.
Cauchy then provides derivative and variation bounds on any smaller scale. -/
structure On (p : Trail d T) (S : Track d T)
    (c : E → Loc d) (x : E) (r B ε : ℝ) : Prop where
  control : ∀ i ≤ p.len, Controlled S.gauge (p.loc i) c x r B
  step : ∀ i < p.len, S.Step c x r ε (p.tag i) (p.loc i) (p.loc (i + 1))

end Trail
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
