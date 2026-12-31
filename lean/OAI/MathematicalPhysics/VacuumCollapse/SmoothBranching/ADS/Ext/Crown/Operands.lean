module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Single
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Calendar

/-!
# Operands for staged solves

* `Tape`: the annual stages (per leaf, though in a stand
  they are meant to come from a common lobby), the guest's
  immutable recipe, and fixed operators for the tones.
* `Play`: a bed and a collection of programs, for leaves and
  tones.
* `Card`: a simpler format used for calls without tones. For
  these we also pursue **real rendering**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Counter Pen Ultra

variable [Request] [Design] [Forecast]

variable [Zoom]

abbrev Visitor (p : Plan) := p.visits → Single p.cameo.keys p.cameo.colors

structure Tape (p : Plan) where
  Λ : KC
  stage : p.Leaf → Stage K
  guest : Visitor p
  tone (h : p.rings) (j : Fin p.tone.notes) :
    Clocks p.tune.key → Score.Pipe (p.tune.key (p.toneNote h j))

structure Play (p : Plan) (σ : Type) where
  bed : Series σ MF
  pen : p.Leaf → Clocks p.tune.key → Ink K KC
  tone : p.rings → Fin p.tone.notes → Logic.Meter σ p.tune.key

abbrev Veil (p : Plan) (menus : p.Leaf → Menu) :=
  (i : p.Leaf) → Clocks p.tune.key → Fog (Print.staff (menus i))

structure Card (p : Plan) (A C : Type) where
  Λ : C
  stage : p.Leaf → Stage A
  pen : p.Leaf → Ink A C

namespace Card

variable {p : Plan} (c : Card p K KC)

def tape (h : ¬p.rings) (guest : Visitor p) : Tape p where
  Λ := c.Λ
  stage := c.stage
  guest := guest
  tone e := (h e).elim

def play (g : MF) {σ : Type} : Play p σ where
  bed := Series.single 0 g
  pen i _ := c.pen i
  tone _ _ := 0

structure Link (r : Hy (Card p ℝ ℂ)) : Prop where
  lambda : Reads c.Λ r.Λ
  stage (i) : (c.stage i).Link {i.cell} (r.stage i)
  pen (i) : (c.pen i).Renders (r.pen i)

end Card

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
