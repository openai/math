module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime

/-!
# Paying in the pen frame (F.D10)

Local receipts at the last stage of evaluating the secular transition.
These measure the outgoing current *before* the full-charge correction,
in the working cell (pen) frame, and still as a function of axial clock.
Subsequent steps include the unboosting and transfer into the physical
tests and accounting for the metric correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora G.Head G.Lyre Band Band.Pre
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b}

/-! ## Local G quantities -/

namespace Sun
variable (s : Sun o)

abbrev spoke := s.t.spoke s.k s.T s.z
abbrev label : Label b.page := (0,s.spoke)
abbrev n := o.a.freq s.ask.node
abbrev spot (p) := p ∈ o.a.window s.c ∧ p ∈ Spot o.toJar s.t.hue
abbrev seat (_ : Sun o) (v ξ) (p) := o.field (Sky.rest v) ξ p
abbrev pre : Packet b.page := s.chip.F - libra o.rig s.chip.y
abbrev J (p) := o.a.paneJac s.c p

variable (σ : Skin b.page)

def u (p : K4) : K4 :=
  (s.J p)ᵀ *ᵥ σ.kit.du s.t.hue (pin σ s.t.hue (b.ann.pocketChart p))
abbrev eye (p) := (s.u σ p 3)⁻¹ • s.u σ p
abbrev scale (p) := σ.b.reed s.spoke * s.u σ p 3

/-- Pre-normalized payment in the working pen frame. -/
def ink (v ξ p) :=
  let f := Form.toGlass .density o.a s.c p (s.pre.seats (s.seat v ξ p) s.label)
  (KC.ofK (s.scale σ p / s.n ^ 3) * o.dyeG (s.seat v ξ p) s.spoke) • f

def pair : Fin 2 → K := o.a.badge s.c s.ask.node none s.ask.edge 0

abbrev diff (f : KM) : Fin 2 → KC := ![f 1 1 - f 2 2, 2 * f 1 2]

end Sun

abbrev cane (b : Book) :=
  Roll.cane b.page b.f - (b.d + 2*b.f*pitchFee b.page)

/-- G orientation for a payee at one point, and calibration of the G carrier. -/
structure Calibration (s : Sun o) (σ : Skin b.page) (p : K4) : Prop where
  scale : ExactPrice (-cane b) (s.scale σ p)
  eye : Price (0.6*b.d) (s.eye σ p - Pi.single 3 1)
  loan (spr : Sprite b o.g)
    (h : spr.Tone (o.a.y s.c) s.t.hue)
    (q) (patch : q ∈ Glass.patch) (hq : (o.a.lensAt s.c).port q = p) :
    let l : K4 → K := spr.speaks s.t.hue s.t.pool (s.spoke s.t.hue)
    let g := o.dyeG (s.seat 0 0 p) s.spoke
    g * KC.phase (l p) = KC.phase (-2*K.pi * o.g.pool s.t.pool * s.z) ∧
    Price (b.d * c 9.8)
      ((s.scale σ p)⁻¹ •
        (fun i => difZ (l ∘ (o.a.lensAt s.c).port) q (Pi.single i 1)) - s.eye σ p)

/-- Pre-correction receipt. -/
structure Bill (s : Sun o) (σ : Skin b.page) (q : Part → ℝ) (v ξ : K) (p : K4) : Prop where
  symm : (s.ink σ v ξ p).IsSymm
  ink : Price ((∑ i, q i)-b.i 11) (s.ink σ v ξ p)
  trans : Price ((∑ i, q i) + b.d * c 9.7)
    (s.ink σ v ξ p *ᵥ (KC.ofK ∘ s.eye σ p))
  pair : Price ((∑ i, q i) + 100*b.i 11)
    ((2 : KC) • Sun.diff (s.ink σ v ξ p) + (s.drop v ξ p) • (KC.ofK ∘ s.pair))

structure Mint (o : Office b) (valid : Show o.toJar → Prop) (σ : Skin b.page) : Prop where
  lifts (s : Sun o) (h : s.Right) (v) {p} (spot : s.spot p) :
    LiftsOn (s.drop v · p) (Set.Icc 0 1)
  bill (s : Sun o) (h : s.Right) {q} (price : ∀ i, Price (q i) (s.L i))
    (cal : ∀ p, s.spot p → Calibration s σ p)
    (v) {ξ} (dial : ξ ∈ Set.Icc 0 1) {p} (spot : s.spot p) :
    Bill s σ q v ξ p

  reach (s : Sun o) (h : s.Right) {v θ X}
      (wave : Packet.seats s.chip.y (Sky.rest v,θ,X) s.label ≠ 0) :
    Fuzzy b.stepup (b.ann.level X) ∧ o.hard .cut X s.t.hue ∧
    ∃ p, s.spot p ∧ b.ann.pocketChart p = X
  «meta» (s : Sun o) (h : s.Right) :
    CartInt s.spoke ∧ o.a.works s.c (.cut s.t) ∧ o.g.Range b.f s.spoke

  ticket (s : Sun o) (h : s.Right) :
    (∃ sh : Show o.toJar, valid sh ∧ sh.program.stage = .cut ∧
      (o.house sh .warm).Feedback (o.rig.furnace .wall) 0 s.chip.y s.chip.F) ∧
      ∃ q, Price q s.chip.y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
