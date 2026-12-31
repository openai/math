module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WardFoundationPostLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Ash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch

/-!
# Worksite of a balance

ADS `demit`. Low data and conventions: fields in pocket coordinates
for an emission slate. We will check the accuracy conditions from the
house ledger at this level, ready to do the actual current calculations
under additional hypotheses (launch, support etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pict Fan Ultra

variable [Request] [Design] [Forecast] [Zoom]

abbrev Pack := Key (Fin 2)

def pack (ctrl θ : K) (a : Sky) : Pack := key ![θ, ctrl] a
def here (ctrl : K) (z : Spot) : Pack := pack ctrl z.1 z.2.1

variable (f : Gateway) (b : House) (u : Ash b.active)

/-- Cartesian ancestry set. -/
def range : Set K4 := f.c.b.level ⁻¹' f.anc

/-- Common width (looser than the studio's). -/
abbrev width := f.c.f * Design.c 196

structure Site : Prop where
  lawful : b.Lawful
  chance : f.c = b.c
  ash : u.Good b.c b.ga

variable {σ : Type} [Finite σ]
variable (q : b.ListSlate .emit σ (Fin 2)) (y : Panel b.blank σ (Fin 2))

/-- Minimal conditions: slate entered with prior from the fan,
and we made an admissible increment. -/
structure Base : Prop extends Site f b u where
  plan : b.Plan .emit (fun k => u.wind.metric (sky k)) q
  inc : q.Increment y

/-- Anchor in pocket coordinates. -/
def ga : MF := Pouch.pull f.c.b b.ga

/-- Entering a metric line in pocket coordinates. -/
def field (h : Line (Fin 2)) (ctrl : K) (z : Spot) : KM :=
  Pouch.pull f.c.b (h (here ctrl z)) z.2.2

/-- Entering a density line in pocket coordinates. -/
def bill (h : Line (Fin 2)) (ctrl : K) (z : Spot) : KM :=
  Pouch.pullDen f.c.b (h (here ctrl z)) z.2.2

/-- Metric in pocket coordinates. -/
def g := field f (q.g y)

/-- Residual in pocket coordinates. -/
def r := bill f (q.R y)

/-- Asking for residual price on the range. -/
def Earn (t : ℝ) : Prop :=
  ∀ k, Raw.PriceOn (range f) t (q.R y k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake
