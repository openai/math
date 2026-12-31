module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Filament
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket

/-!
# The metric in the exceptional channels (F.D7)

The night job is the star computation on a single resonant edge.
In the pen frame on a slot containing the whole edge, all payments are
in the normal slice, except for the two half channels. Give also the
leading missing entries (those charged in the optical calculation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora Microwave
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book}

/-- A coherent transaction, for an optical receipt. -/
structure Moon (o : Office b) where
  e : Age
  F : Batch o.a
  d : Date b.page
  z : Pixel b.page
  c : o.a.Cell
  x : Chit b.page K

namespace Moon
variable {o : Office b} (m : Moon o)
abbrev ask := moon m.d m.z
abbrev key := leg m.c m.ask m.x
abbrev job : Job b.page := .star m.d m.z
abbrev L (i) := m.F i (m.key i)

structure Right : Prop where
  valid : m.e.Valid b
  stage : m.e.stage ≠ .idle
  le : m.e.j ≤ m.d.val
  good : m.F.Good o.toJar m.e
  night : m.F.Night m.d
  bound : ∃ q, Price q m.F
  dated : m.ask.node.Dated m.x
  int : CartInt m.x
  head : m.x (m.d,.head) = 1
  active (i) : m.L i ≠ 0
  white (i u) : m.L i u 1 = 0
  filament : Filament o.a m.c m.d m.z

abbrev sample := (m.F.focus m.c m.ask m.x).moonPack o m.e.j
abbrev label (I) := ∑ i ∈ I, (m.key i).word

structure Exposed (ξ : K) (p : KV 4) : Prop where
  slot : (m.e.program o.a).Slot m.c m.job ξ p
  hit (i) : (m.e.program o.a).Hit m.c m.job p (m.ask.hit i)

/-- Scalar carried by a leaf, with its phase. -/
def glimmer (i : Part) (v ξ : K) (p : K4) : KC :=
  KC.phase (o.a.note m.c (m.ask.hit i) (m.key i).x ξ p) *
    m.L i (mark o.a m.c (m.ask.hit i) ξ p v) 0

/-- Metric payment in the pen. -/
def pen (I : Finset Part) (v ξ : K) (p : KV 4) : KM :=
  let d := o.field ![0,0,v] ξ p
  Form.metric.toGlass o.a m.c p
    (Packet.seats (m.sample.grit o.rig I).y d (m.label I))

structure Gleam (q : Part → ℝ) (v ξ : K) (p : KV 4) : Prop where
  price {I : Finset Part} (hne : I.Nonempty) : Price ((∑ i ∈ I, q i) - b.i 40) (m.pen I v ξ p)
  slice {I : Finset Part} (hne : I.Nonempty) (ordinary : ∀ k, I ≠ side dims k) (r) :
    m.pen I v ξ p r 0 = 0
  half (k) : Price ((∑ i ∈ side dims k, q i) + b.i 11)
    (m.pen (side dims k) v ξ p 0 0 +
      KC.ofK (spark o.a m.c m.d m.z k) * ∏ i ∈ side dims k, m.glimmer i v ξ p)

end Moon

structure Night (o : Office b) : Prop where
  gleam (m : Moon o) (h : m.Right) {q : Part → ℝ} (price : ∀ i, Price (q i) (m.L i))
    (v) {ξ p} (spot : m.Exposed ξ p) : m.Gleam q v ξ p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
