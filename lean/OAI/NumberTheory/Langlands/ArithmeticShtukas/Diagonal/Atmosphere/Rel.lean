module

public import OAI.NumberTheory.Langlands.Porthole.Core
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Closure properties of graph-specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K]
  [Abel C] [Abel D] [Measured C] [Measured D]
  {F : AF K C} {G : AF K D} {p : Porthole F} {q : Porthole G}
  {X Y : K}

def Rel (s : p.Spec q) (f : Mor (F X) (F Y)) (g : Mor (G X) (G Y)) : Prop :=
  s.sb (F.graphSb f) = G.graphSb g

theorem Rel.unique {s : p.Spec q} {f : Mor (F X) (F Y)} {g h : Mor (G X) (G Y)}
    (hg : Rel s f g) (hh : Rel s f h) : g = h :=
  G.graphSb_inj.mp (hg.symm.trans hh)

structure Closed (s : p.Spec q) : Prop where
  map {X Y : K} (f : Mor X Y) : Rel s (F.map f) (G.map f)
  seq {X Y Z : K} {f : Mor (F X) (F Y)} {g : Mor (F Y) (F Z)} {f' g'} :
    Rel s f f' → Rel s g g' → Rel s (f ≫ₐ g) (f' ≫ₐ g')
  add {X Y : K} {f g : Mor (F X) (F Y)} {f' g'} :
    Rel s f f' → Rel s g g' → Rel s (f + g) (f' + g')
  wr {X Y : K} {f : Mor (F X) (F Y)} {f'} (Z) :
    Rel s f f' → Rel s (p.active.wr f Z) (q.active.wr f' Z)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
