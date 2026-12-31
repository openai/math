module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLinkCompilerPipes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Core

/-!
# The tile oscillator

For an ordinary pen we have the tile-axis calibration and both
sets of operator formulas (vacuum and optical). For grammar
compatibility we will use the frame description of the thermal
grammar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open ZoomCalc DSL Score

section

variable [Zoom] {s : Staff} {t : Tune} {σ β ρ : Type}

/-- Tile weapons. -/
def hornet (a : Key) (p : Snap s K) : Hornet (Fin 1) where
  plan := plan a p
  μ e k _ := mu e k
  horn := horn p

theorem hornet_free (a : Key) (p : Snap s K) :
    hornet a p.free = hornet a p := rfl

/-- Footprint inclusion (no calibration required). -/
theorem flag_face {a : Key} {p : Snap s K} {k x}
    (h : x ∈ (hornet a p).plan.face k) : p.stave.sail.flag x = 1 := by
  rcases h with ⟨_, h⟩
  exact h.flag _ mem_disc_self

/-- Data for grammar compatibility: family of snapshots, stocked
ground class, tile thermalization frame. -/
structure Batch (s : Staff) (t : Tune) (σ β ρ : Type) where
  key : Key
  seat : t.Seat .pen
  snap : Cases β ρ → Snap s K
  gear : Stave.Gear
  mill : Mill s K
  mast : Cases β ρ → Mast
  A : Ground β ρ → Prop
  D : Set (MI σ)
  G : Gr t σ β ρ
  J : Gr t σ β ρ

namespace Batch

variable (B : Batch s t σ β ρ)

def scene : Tile.Scene β ρ where
  gear := B.gear
  stave b v := (B.snap (b,v)).stave
  mast b v := B.mast (b,v)

def family : Hornet.Family B.seat.tile β ρ := fun b _ => hornet B.key (B.snap b)

structure Frame (d : MI σ) (entry L : ℝ) : Prop where
  cost : entry ≤ B.key.w 0
  band : L ≤ B.key.w 0
  frame : B.scene.Frame B.seat entry L (B.J d)
  thermal (Y) : B.scene.thermal B.seat L (B.J d) Y ↔ B.G d Y ∧
    ∀ b, Clocks.Free (Set.Iio B.seat.tile) (Y b)

structure Full : Prop where
  prepared (b) : Prepared B.key B.gear B.mill (fun v => B.snap (b,v)) (fun v => B.mast (b,v))
  stock : Stave.Stocked B.A B.gear (fun b v => (B.snap (b,v)).nom)
    B.scene.stave B.scene.mast
  alg : Alg B.D B.J
  base {f} : B.A f → B.J 0 f.inert
  frame {d} : d ∈ B.D → ∃ entry L, B.Frame d entry L

end Batch

end

class Theory : Prop where
  primed : ∀ [Zoom] {s : Staff} {a : Key} {p : Snap s K},
    p.Ready a → (hornet a p).Primed a p .tile 0
  works : ∀ [Zoom] {s : Staff} {t : Tune} {σ β ρ : Type} [Finite ρ]
    (B : Batch s t σ β ρ),
    B.Full → Hornet.Open B.seat.tile B.family B.D B.G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Kiln
