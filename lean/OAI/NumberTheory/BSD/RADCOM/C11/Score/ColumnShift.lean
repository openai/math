module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs

/-!
# Central column degree shift

A column shift relates two lawful scalar charts. It changes neither
regularity nor poles, in particular none of the induced notions of
integrality (also in the free extension).

Its label propagates throughout the free frames via their interval
presentations. Then all rational arrows are equivariant (by considering
their graphs, also for free frames).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]
variable {α : Type} [MeasurableSpace α] [Nonempty α] {X : C.Ob}

structure ColumnShift (L : Label X.End α) (c d : Chart X.columnShell ℝ)
    (g : α → ℝ) : Prop where
  law : c.Law
  law' : d.Law
  columns : c.Columns
  columns' : d.Columns
  integral : L.Integral c X.oneCol
  shifted (A : X.Col) : (L.column A).Shifted (c.D A) (d.D A) g

def free (L : Label X.End α) (A : X.columnShell.Free) : Label A.obj.End α :=
  ((L.column A.base).pull A.slice.i.src A.slice.i).push A.obj A.slice.p

namespace ColumnShift

local macro "params " x:ident l:ident p:ident q:ident g:ident ", " t:term : term =>
  `(∀ {C : Sheet} [C.Ab] [C.Length] [C.Complete]
      {α : Type} [MeasurableSpace α] [Nonempty α] {$x : C.Ob}
      {$l : Label (Ob.End $x) α} {$p $q : Chart (Ob.columnShell $x) ℝ}
      {$g : α → ℝ}, ColumnShift $l $p $q $g → $t)

class API : Prop where
  symm : params X L c d g, L.ColumnShift d c (fun x => -g x)
  row : params X L c d g, L.Shifted c.row d.row g
  inter : params X L c d g, ∀ {A B f},
    c.Rational A B f → (L.column A).Intertwines (L.column B) f

  reg_eq : params X L c d g, c.Reg = d.Reg
  free_ok : params X L c d g,
    (X.columnShell.free c.Reg).Ok = (X.columnShell.free d.Reg).Ok
  free_reg : params X L c d g, c.free.Reg = d.free.Reg
  free_rat : params X L c d g, ∀ {A B f},
    c.free.Rational A B f ↔ d.free.Rational A B f
  free_pole : params X L c d g, ∀ {A B f},
    c.free.Rational A B f → c.free.pole A B f = d.free.pole A B f
  free_int : params X L c d g, ∀ {A B f},
    c.free.Integral A B f ↔ d.free.Integral A B f
  free_tight : params X L c d g, ∀ {A B f},
    c.free.Tight A B f ↔ d.free.Tight A B f
  free_isom : params X L c d g, ∀ {A B f},
    c.free.Isom A B f ↔ d.free.Isom A B f

  embed : params X L c d g, ∀ A,
    L.free (X.columnShell.embed A) = L.column A
  free_integral : params X L c d g, ∀ {A}, (X.columnShell.free c.Reg).Ok A →
    (L.free A).Integral c.free A
  free_shifted : params X L c d g, ∀ {A}, (X.columnShell.free c.Reg).Ok A →
    (L.free A).Shifted (c.free.D A) (d.free.D A) g
  free_inter : params X L c d g, ∀ {A B f},
    c.free.Rational A B f → (L.free A).Intertwines (L.free B) f
  shifted_of_rational : params X L c d g, ∀ {A} {B : X.Col},
    c.free.Rational (X.columnShell.embed B) A B.total.id →
    (L.column B).Shifted (c.free.D A) (d.free.D A) g

export API (symm row inter reg_eq free_ok free_reg free_rat free_pole free_int
  free_tight free_isom embed free_integral free_shifted free_inter shifted_of_rational)

end ColumnShift
end OAI.NumberTheory.BSD.RADCOM.Label
