module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Pair

/-!
# Tailoring for annulus crossings

Extra criteria so we can meet the pen layers for short chords.
We only need pay these when we might reach the annular zone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo Spark Stave DSL
open scoped Matrix

variable [Zoom]

/-- Yaw margin; unscaled covector. -/
structure Attire (σ : ℝ) (g : KMat 4 4) (x Q : K4) : Prop where
  low : Low (σ/100) (Q 0)
  price : Price (-σ/100) (Q 0)
  direction : Price 0 (D.Geo.Pair.normed Q)
  axial : Low (σ/100) (D.Geo.Pair.normed Q ⬝ᵥ AxK.axis x)
  null : High (4*σ) (quadForm g (D.Geo.Pair.normed Q))

section
variable [Request] [Design] [Forecast] [Block] [PiecerAll]

/-- Paying it where the geometry is in use. -/
def Take.Clad (a : Take) (t : Toll) (v : K) : Prop :=
  ∀ e u, let f := a.half e v; let x := f.win.pos u; let g := a.b.nom v x
    |a.b.hall.level x| ≤ a.b.hall.d ^ s 630 / 100 →
    (Bright (f.light u) → Attire t.η g x (g *ᵥ f.shot.head 0 u)) ∧
    (Bright (f.mark a.short u) → Attire t.η g x (f.shot.gradient u))

/-- If the zone is vacant. -/
def Take.Dummy (a : Take) : Prop :=
  ∀ e v u, let f := a.half e v; let x := f.win.pos u
    |a.b.hall.level x| ≤ a.b.hall.d ^ s 630 / 100 →
    ¬ Bright (f.light u) ∧ ¬ Bright (f.mark a.short u)

end

/-- Extra precision at a pose for this interaction. -/
def Lined (c : Costume K) (x : K → K4) (σ : Stamps) : Prop :=
  ∀ e ⦃a⦄, Place c.gear c.short (c.half e) x (σ e) a →
    Moves c.gear.cap x ∧
    (Lit (c.half e) a → Moves c.gear.cap (fun t => (c.shot e t).head 0 (a t))) ∧
    (Marked c.short (c.half e) a → Moves c.gear.cap (fun t => (c.shot e t).gradient (a t)))

/-- Paying for an annular probe. -/
def Jacket (w : ℝ) (c : Costume K) (x : K → K4) : Prop :=
  ((∃ y, x = fun _ => y) ∧ ∃ σ, Echo.Repeats c σ) ∨
  ∃ σ, Charged w false c x σ ∧ Lined c x σ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
