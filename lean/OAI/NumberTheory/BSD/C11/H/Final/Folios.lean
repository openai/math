module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Gap
public import OAI.NumberTheory.BSD.C11.C.Inputs.Power
public import OAI.NumberTheory.BSD.C11.C.Lift.Framed
public import OAI.NumberTheory.BSD.C11.F.ColProbe
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import OAI.NumberTheory.BSD.Prob.Degree.Splits

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom MeasureTheory ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Quaternion

namespace TapeFast

-- Share the quadratic-map instances in labels and measures.
section
variable {ι : Type*} [Finite ι]

abbrev mGram : MeasurableSpace (Gram ι) := inferInstance
abbrev topGram : TopologicalSpace (Gram ι) := inferInstance
attribute [scoped instance] mGram topGram

abbrev mScore : MeasurableSpace (Score ι) := inferInstance
abbrev topScore : TopologicalSpace (Score ι) := inferInstance
attribute [scoped instance] mScore topScore

abbrev mTape : MeasurableSpace (Tape ι) := inferInstance
abbrev topTape : TopologicalSpace (Tape ι) := inferInstance
attribute [scoped instance] mTape topTape

end
end TapeFast

open scoped TapeFast

variable {ι : Type}

def front (t : ι → ℤ) (i : ι × Fin 2) : ℤ :=
  if i.2 = 0 then t i.1 else 0

def col1 (z : ι → ℍ) : QCol (ι × Fin 2) :=
  colProbe (Pi.single 0 1) z

def tapeScore (z : ι → ℍ) (t : ι → ℤ) (s : Tape ι) : ℝ :=
  s.1 z (fun i => ↑(t i))

variable [Fintype ι]

def frontLine (t : ι → ℤ) : Line (pow (ι × Fin 2)).sp :=
  θ (Map.row (front t))

variable {C : Stage} [C.Full] {X : C.Obj}

structure TapeLeaf (D : QColumn (ι × Fin 2) X) where
  g : Gauge X (ι × Fin 2)
  rep : g.F.Rep D.domain
  x : Label g.F.base.Cut (Tape ι)

namespace TapeLeaf

variable {D : QColumn (ι × Fin 2) X} (φ : TapeLeaf D)

/-- The label as one on the underlying column. -/
def page : Label X.Cut (Tape ι) :=
  φ.x.iso φ.g.gaugeBase

def Resolved (L : Line (pow (ι × Fin 2)).sp) (z : ι → ℍ) (f : Tape ι → ℝ) : Prop :=
  ((D.win.probe (col1 z)).d (φ.rep.sec L).expr).Resolved
    (φ.g.F.label φ.x (.ofVB L.vb)) f

structure Good (k : C.Scalars Kalg) : Prop where
  good : φ.g.Good k
  framed : φ.g.QFramed φ.rep D.port D.win
  act : φ.g.F.Act φ.x
  splits (z : ι → ℍ) : φ.x.All (((D.win.probe (col1 z)).d φ.rep.base.expr).Splits)
  score : ∀ᵐ s ∂φ.x.mass, IsScore s.1
  pos (t z) : φ.Resolved (frontLine t) z (tapeScore z t)
  neg (t z) : φ.Resolved (-frontLine t) z (fun s => -tapeScore z t s)

end TapeLeaf

variable [C.Tensor]

structure Folios (S : Script X (Fin 2)) where
  g₀ : Gauge X (Fin 2)
  «on» (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    TapeLeaf (S.col (.of _ _ ι))

namespace Folios

variable {S : Script X (Fin 2)} (F : Folios S)

def pages : TapeLabels X :=
  fun ι _ _ _ => (F.on ι).page

structure Good (k : C.Scalars Kalg) : Prop where
  letter : F.g₀.Good k
  good (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (F.on ι).Good k
  power (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Nonempty (F.g₀.Power (F.on ι).g)

structure Bright (a : ℕ) : Prop where
  quality : F.pages.Quality a
  tags : ∃ t, F.pages.HasTags t

end Folios
end OAI.NumberTheory.BSD.C11
