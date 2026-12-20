module

public import OAI.NumberTheory.BSD.C11.E.Grid.PowGrid
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.E.Conv.Power
public import OAI.NumberTheory.BSD.C11.D.Display.Degree
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.PowGrid
open D ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} [C.Tensor] [C.Full] {X : C.Obj} {α P S : Type} [Fintype P] [Fintype S]

/-- Section degree on a word. -/
abbrev wdeg (g : PowGrid X α P S) (L : Lines P S) (w : Word X α) :=
  (g.word w).degree (L.power w.idx)

variable [C.TensorFlat] [C.TensorVol]

structure Conv (g : PowGrid X α P S) (L : Lines P S) : Prop where
  one [Fintype α] [DecidableEq α] (y : Unit × P → ℤ) :
    g.wdeg L (.one ..) y = g.one.degree L (y ∘ Prod.mk ())
  add (w v : Word X α) (z : (w.idx ⊕ v.idx) × P → ℤ) :
    let D := g.wdeg L w (z ∘ Prod.map Sum.inl id)
    let E := g.wdeg L v (z ∘ Prod.map Sum.inr id)
    let F := g.wdeg L (w.add v) z
    let R := w.obj.rect v.obj
    R.Grid D E F ∧ R.CellConv D E F

class ConvAPI : Prop where
  conv {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
    {X : C.Obj} {α P S : Type} [Fintype P] [Fintype S]
    {g : PowGrid X α P S} {L : Lines P S}
    (h : g.Coherent) (hL : L.Good) : g.Conv L

namespace Coherent
variable [ConvAPI] {g : PowGrid X α P S} {L : Lines P S}

lemma wdeg_one [Fintype α] [DecidableEq α] (h : g.Coherent) (hL : L.Good)
    (y : Unit × P → ℤ) :
    g.wdeg L (.one ..) y = g.one.degree L (y ∘ Prod.mk ()) :=
  (ConvAPI.conv h hL).one y

lemma wdeg_add (h : g.Coherent) (hL : L.Good)
    (w v : Word X α) (z : (w.idx ⊕ v.idx) × P → ℤ) :
    let D := g.wdeg L w (z ∘ Prod.map Sum.inl id)
    let E := g.wdeg L v (z ∘ Prod.map Sum.inr id)
    let F := g.wdeg L (w.add v) z
    let R := w.obj.rect v.obj
    R.Grid D E F ∧ R.CellConv D E F :=
  (ConvAPI.conv h hL).add w v z

end Coherent
end OAI.NumberTheory.BSD.C11.PowGrid
