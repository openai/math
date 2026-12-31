module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.ArchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria

/-!
# Green: illuminating an arch

Given the launch geometry, how to produce the staves that will be
used on the arch? The remaining challenge here is the tiling,
kitting out a strip-pencil for the Ward tests, with margins.

For each arch copy there are two colors (shades). A stave of either
shade covers an array of narrow bands across the beam. The other
one fills in the gaps. Within one stave, each wing goes to its own
side (northern or southern trajectory). The apertures in this
construction must do several jobs; for instance, through a slot
they should work together to cover the beam; and for the weak
clearance condition they must permit riding even with the two
staves coming from different eras. Also both wings will be built
in tandem, including period and echo behavior.

Here are the specifications. They can be given independently of
the particular calendar and cap widths. See ADS relay geometry,
and the `Stagecast` vocabulary about the staves and the pair
geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc Geod DSL Stave
open ZoomCalc.Cart (size)
open scoped Matrix

namespace Green

/-! ## The recipe -/

/-- Inputs in either raw or zoom form. -/
structure Pigment (A : Type) where
  tau : A
  mesh : A
  ratio : A
  /-- Edge width for this year. -/
  deep : A

/-- Full raw input besides metric. -/
structure Stock where
  pigment : Pigment ℝ
  d : ℝ
  m : ℝ
  dial : Dial ℝ
  pendant : Pendant ℝ

/-- A zoomed design for one stave, to be applied at either side
and with any suitable metric.
* `pace` converts the optical coordinates to those of the Canvas.
* `theta` rolls the tile across wings of another stave. -/
structure Paint [Zoom] where
  half : Bool → Background K → Half K
  pace : K → K
  theta : Launch K → K

structure Recipe where
  raw : Copy → Bool → Stock → Bool → Background ℝ → Half ℝ
  paint [Zoom] : Forge K → Copy → Bool → Pigment K → Hy Stock → Paint
  gate [Zoom] : Forge K → Bool → K → K

/-! ## Market -/

variable [Request] [Design] [Block]

structure Label [Zoom] (f : Forge K) (i : Copy) (p : Pigment K) (s : Hy Stock) : Prop where
  tau : Reads p.tau s.pigment.tau
  mesh : Reads p.mesh s.pigment.mesh
  ratio : Reads p.ratio s.pigment.ratio
  deep : Reads p.deep s.pigment.deep
  d : Reads f.d s.d
  m : Reads f.m s.m
  dial : Reads f.dial s.dial
  pendant : f.ReadsPendant i s.pendant

/-- Conditions for making one stave.
`dw` is the arch scale valuation, `u` the metric fee, `r` the
gear to be used. -/
structure Bids [Zoom] (f : Forge K) (p : Pigment K) (dw u : ℝ) (r : Gear) : Prop where
  metric : 0 ≤ u
  tau : 0 < p.tau ∧ ExactPrice r.pitch p.tau
  mesh : 0 < p.mesh ∧ ExactPrice r.stitch p.mesh
  ratio : 0 < p.ratio ∧ High r.stitch p.ratio⁻¹
  deep : 0 < p.deep ∧ High (Forge.fee dw 639) p.deep
  depth : Low (r.b / 10^99) p.deep
  tiled : r.tiled = true
  ratio_eq : r.ratio = p.ratio
  port : r.port = f.port
  charge : 10^100 * (u + Forge.fee dw 650) < r.b
  η : Forge.fee dw 650 < r.η
  cost : r.cost = r.η
  offset : r.offset = r.η
  cap : r.cap ≤ r.b
  pitch : 10^90 * r.b < r.pitch
  stitch : 10^90 * r.pitch < r.stitch

/-- One stave, ready for service at a given gear
and through a given family of metrics. -/
structure Ordered [Zoom] (f : Forge K) (i : Copy) (p : Pigment K) (s : Hy Stock)
    (dw u : ℝ) (C E : K) (G : K → Background K) (r : Gear) : Prop where
  label : Label f i p s
  bids : Bids f p dw u r
  cycle : f.Cycle C E G
  drifts : Forge.Drifts G
  width : UniformZ u (Function.uncurry G)

/-! ## Through the apertures -/

section
variable [Zoom]

def Paint.align (P : Paint) (i : Copy) (a : Coord K) : Coord K :=
  (a.1, i.hinge + P.pace (a.1 2) * a.2)

def card (f : Forge K) (b : K) : Set K :=
  Icc (f.dial.1.1 - b*f.toe) (f.dial.1.2 + b*f.toe)

/-- What we see at visible points, including extension of positional
agreement all the way through the requisite affine window. -/
structure Glimpse (f : Forge K) (i : Beam) (p : Pigment K) (g : Background K)
    (F : Half K) (P : Paint) (a : Coord K) : Prop where
  depth : 43 * p.deep ≤ f.border i (a.1 2)
  time : (P.align i.copy a).2 ∈ card f 1.2
  pos (t) :
    let b := P.align i.copy (a.1,t)
    b.2 ∈ card f 1.3 →
    F.win.pos (a.1,t) = f.lineAt i g b ∧ F.guide.Z (a.1,t) = f.lineAt i g b
  heading : F.guide.heading a = P.pace (a.1 2) • f.lineVelAt i g (P.align i.copy a)
  head : F.shot.head 0 a = F.guide.heading a
  gradient : F.shot.gradient a = F.grad a
  close :
    ∃ c ∈ Icc (0.99 : K) 1.01,
      size (c • F.grad a + g (F.win.pos a) *ᵥ F.guide.heading a) ≤ f.d^s 624
  snag : 0 < F.shine a.1 → F.canvas a < 1 → (P.align i.copy a).2 ∉ card f 1

structure Display (f : Forge K) (i : Copy) (p : Pigment K)
    (g : Background K) (P : Paint) (gate : K → K) : Prop where
  pace (x) : P.pace x ∈ Icc (0.5 : K) 0.7
  switch (e a) :
    let F := P.half e g
    ((0 < F.minus a ∨ 0 < F.hinge a) → -0.001 ≤ a.2) ∧
    ((0 < F.plus a ∨ F.hinge a < 1) → a.2 ≤ 0.001)
  glimpse {e a} :
    let F := P.half e g
    F.Visible a → Glimpse f ⟨i,e⟩ p g F P a
  open_gate {e a} : 50 * p.deep ≤ f.border ⟨i,e⟩ (a.1 2) →
    (P.align i a).2 ∈ card f 1 → 0 < gate (a.1 2) →
    let F := P.half e g
    F.shine a.1 = 1 ∧ F.canvas a = 1

end

/-! ## Copies in motion -/

section
variable [Zoom]

structure Return (ratio : K) (F F' : Half K) (l k : Launch K) : Prop where
  theta : IntK (F'.shot.theta k - F.shot.theta l)
  knit (j) : IntK (F'.knit k j - F.knit l j)
  mask : IntK ((ratio*F'.fringe.base k + F'.fine k) - (ratio*F.fringe.base l + F.fine l))

/-- A launch echo with label shift `h`. Motion on physical space, no change of the affine
time parameter. -/
structure Replay (m : Geod.Motion) (F F' : Half K) (l h : Launch K) : Prop where
  pos : ∀ᶠ b in nhdsZ l, F'.guide.q (b+h) = m.pos (F.guide.q b)
  lead : ∀ᶠ b in nhdsZ l, F'.guide.lead (b+h) = m.A *ᵥ F.guide.lead b
  j : ∀ᶠ b in nhdsZ l, F'.guide.j (b+h) = F.guide.j b
  q : F'.q (l+h) = F.q l
  p : F'.p (l+h) = F.p l
  fringe : F.fringe.Match F'.fringe l h
  knit : ∀ᶠ d in nhdsZ 0, F'.knit (l+h+d) - F'.knit (l+h) = F.knit (l+d) - F.knit l
  fine : ∀ᶠ d in nhdsZ 0, F'.fine (l+h+d) - F'.fine (l+h) = F.fine (l+d) - F.fine l

structure Dye (F F' : Half K) (a b : Coord K) : Prop where
  ink : F.ink a = F'.ink b
  light : F.light a = F'.light b
  shine : F.shine a.1 = F'.shine b.1
  canvas : F.canvas a = F'.canvas b
  flag : F.flag a = F'.flag b
  haze (s) : F.haze s a = F'.haze s b
  mark (s) : F.mark s a = F'.mark s b
  plus : F.plus a = F'.plus b
  minus : F.minus a = F'.minus b
  hinge : F.hinge a = F'.hinge b

structure Echo (p : Pigment K) (g g' : Background K) (P : Paint) : Prop where
  dye (e e' a b) : a.1 2 = b.1 2 → a.2 = b.2 →
    Dye (P.half e g) (P.half e' g') a b
  shift {e e' l r t z} :
    let F := P.half e g
    let F' := P.half e' g'
    let m := Turnover.motion e e' t z
    let h := Turnover.jump t z
    F.Visible (l,r) → Turnover.Echo m g g' (F.guide.q l) →
    Replay m F F' l h ∧
      (Forge.loop t → Forge.loop z → Return p.ratio F F' l (l+h))
  twin {e l r} :
    let F := P.half e g
    let F' := P.half e g'
    F.Visible (l,r) → g =ᶠ[nhdsZ (F.guide.Z (l,0))] g' → F.Twin F' l

end

/-! ## Crossings -/

section
variable [Zoom]

def Paint.roll (P : Paint) (e : Bool) := fun l => (Wing.sign e : K) * P.theta l

/-- The weak case at a crossing (same copy). The phase of the current
stave can be rolled in the earlier ruling's labels in a way consistent
with echoes; the other fields are the `Spark` clearance criteria. -/
structure Laced (r : Gear) (g g' : Background K) (P P' : Paint) : Prop where
  weak (e e') : Spark.Weak (cleared r) r.pitch (P.half e g) (P'.half e' g')
  rolled (e e' s t) : Spark.Rolled r.cap s t e (P.half e g) (P'.half e' g') (P.roll e')
  holds (e' s) : Spark.Holds s (fun e => P.half e g) (P'.half e' g')
  concord {e e' a b} :
    let F := P.half e g
    let F' := P'.half e' g'
    F.Visible a → F'.Visible b → F.win.pos a = F'.win.pos b →
    e = e' ∧ ∀ t z, let h := Turnover.jump t z
      (P.theta (a.1+h) - P.theta a.1) = (P.theta (b.1+h) - P.theta b.1)

/-- Changing metrics very little, even relative to the wavelength
having the indicated pitch. -/
def Touch (pitch : ℝ) (g g' : Background K) :=
  ∃ e, High (10^10*pitch) e ∧ Forge.jump g g' e

end

/-! ## Guarantees -/

section
variable [Zoom]

structure Fitted (r : Gear) (G : K → Background K) (P : Paint) : Prop where
  broad (e) : Half.Broad r (fun v => P.half e (G v))
  duo (v) : Half.Duo r (fun e => P.half e (G v))
  sharp (e) : Half.SharpThrough r (fun v => P.half e (G v))
  metric (e v) : (P.half e (G v)).guide.g = G v
  theta (e v) : (P.half e (G v)).shot.theta = P.theta
  roll (e) : UniformZ (cleared r) (P.roll e)

structure Bands (dw : ℝ) (gate : Bool → K → K) : Prop where
  range (c x) : gate c x ∈ Icc (0 : K) 1
  cover (x) : ∃ c, gate c x = 1
  uniform (c) : UniformZ (Forge.fee dw 627) (gate c)

structure Completed (k : Recipe) (f : Forge K) (dw : ℝ) (C E : K)
    (i : Copy) (c : Bool) (p : Pigment K) (s : Hy Stock)
    (G : K → Background K) (r : Gear) (P : Paint) : Prop where
  tau (e v) : (P.half e (G v)).tau = p.tau
  display (v) : Display f i p (G v) P (k.gate f c)
  fit : Fitted r G P
  render {v} {g : Hy (Background ℝ)} : Models (G v) g →
    ∀ e, (P.half e (G v)).Render (k.raw i c s e g)
  echo {v g} : f.Season C E g → Echo p (G v) g P
  laced {p' s' u' G' r'} : Ordered f i p' s' dw u' C E G' r' →
    ∀ {v v'}, Touch r.pitch (G v) (G' v') →
      ∀ c', Laced r (G v) (G' v') P (k.paint f i c' p' s')

structure Assured (k : Recipe) (f : Forge K) (dw : ℝ) (C E : K) : Prop where
  bands : Bands dw (k.gate f)
  port (i c p s e g) : ((k.paint f i c p s).half e g).port = f.port
  deliver {i p s u G r} : Ordered f i p s dw u C E G r → ∀ c,
    Completed k f dw C E i c p s G r (k.paint f i c p s)

end

def Good (k : Recipe) : Prop :=
  ∀ [Zoom] {f : Forge K} {dw C E}, f.Strung dw C E → Assured k f dw C E

private def blank {A : Type} [Zero A] : Half A :=
  ⟨⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0,0⟩,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,0⟩

instance : Nonempty Recipe :=
  ⟨⟨fun _ _ _ _ _ => blank,fun _ _ _ _ _ => ⟨fun _ _ => blank,0,0⟩,fun _ _ => 0⟩⟩

@[no_expose] def recipe : Recipe :=
  Classical.epsilon Good

end Green

class GreenTheory : Prop where
  supply : ∀ [Request] [Design] [Block], ∃ k, Green.Good k

theorem Green.good [Request] [Design] [Block] [GreenTheory] : Good recipe :=
  Classical.epsilon_spec GreenTheory.supply

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
