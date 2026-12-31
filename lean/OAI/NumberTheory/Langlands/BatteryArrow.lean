module

import OAI.NumberTheory.Langlands.AF.AFGraph
public import OAI.NumberTheory.Langlands.WireSys.Loader
public import OAI.NumberTheory.Langlands.MapWire
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph

/-!
# Acting with a battery on scope arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Loader

open scoped Ac
open HeckeLFunctions

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {H K X Y Z : C}

abbrev left (T : Scope C) (H) := (tLeft H).seq T.F.toAF

variable (L : S.sys.Loader T.sys H)

abbrev act : S.F.pp.Hom (left T H).pp := L.hom

def arr (f : S.A X Y) : T.A (H ⊗ₒ X) (H ⊗ₒ Y) := L.act.mapWire (S.val f)

theorem push (f : S.A X Y) (p) :
    L.cut (S.push f p) = T.push (L.arr f) (L.cut p) :=
  L.act.wireSb_push (S.val f) p

theorem pull (f : S.A X Y) (p) :
    L.cut (S.pull f p) = T.pull (L.arr f) (L.cut p) :=
  L.act.wireSb_pull (S.val f) p

theorem arr_map (f : Mor X Y) :
    L.arr (S.i.map f) = T.i.map (H ◁ₐ f) := L.act.mapWire_map f

theorem arr_seq (f : S.A X Y) (g : S.A Y Z) :
    L.arr (f ≫ₐ g) = L.arr f ≫ₐ L.arr g := L.act.mapWire_seq (S.val f) (S.val g)

theorem arr_add (f g : S.A X Y) :
    L.arr (f + g) = L.arr f + L.arr g := L.act.mapWire_add (S.val f) (S.val g)

theorem arr_aid (X) : L.arr (aid (S.i X)) = aid (T.i (H ⊗ₒ X)) := L.act.mapWire_aid X

@[implicit_reducible] def functor : AF S.cat T.cat where
  obj X := H ⊗ₒ X
  map := L.arr
  map_seq := L.arr_seq
  map_add := L.arr_add
  map_aid := L.arr_aid

theorem arr_rank (f : S.A X Y) : T.rank (L.arr f) = T.sys.mass H * S.rank f := by
  rw [T.rank_eq, S.rank_eq, ← L.rank, L.push, L.top]

end OAI.NumberTheory.Langlands.WireSys.Loader

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac
open HeckeLFunctions

variable {C : Ac.{0}} [Tensor C] {S T : Scope C} {H K X Y Z : C}

/-- Graph after pre-composing by an additive functor. -/
def gph (S : Scope C) (A : AF C C) (f : S.A (A X) (A Y)) : S.Cut (A (bip X Y)) :=
  (A.seq S.F.toAF).graphSb (S.val f)

theorem _root_.OAI.NumberTheory.Langlands.WireSys.Loader.gph (L : S.sys.Loader T.sys H) (A : AF C C)
    (f : S.A (A X) (A Y)) :
    L.cut (S.gph A f) = T.gph (A.seq (tLeft H)) (L.arr f) :=
  L.act.wireSb_graph_seq A (S.val f)

theorem _root_.OAI.NumberTheory.Langlands.WireSys.Loader.graph (L : S.sys.Loader T.sys H) (f : S.A X Y) :
    L.cut (S.graph f) = T.gph (tLeft H) (L.arr f) :=
  L.act.wireSb_graph (S.val f)

theorem square_of_gph {A B : AF C C} {f : S.A (A X) (A Y)} {g : S.A (B X) (B Y)}
    (e : AT A B) (h : S.sys.map (e.app _) (S.gph A f) ≤ S.gph B g) :
    f ≫ₐ S.i.map (e.app Y) = S.i.map (e.app X) ≫ₐ g := by
  let t : AT (A.seq S.F.toAF) (B.seq S.F.toAF) := {
    app X := S.F.map (e.app X)
    natural {_ _} x := ((S.F.map_seq ..).symm.trans
      (congrArg S.F.map (e.natural x))).trans (S.F.map_seq ..)
  }
  exact t.natural_of_graph (f := S.val f) (g := S.val g) h

theorem gph_shift (D : AF C C) (f : S.A (D X) (D Y)) :
    S.gph D f = S.sys.pre (D.bipIso X Y).hom (S.graph f) := by
  change (D.seq S.F.toAF).graphSb _ = _
  rw [AF.seq_graphSb]
  rfl

theorem gph_inj (D : AF C C) : Function.Injective (S.gph D (X := X) (Y := Y)) :=
  fun {_ _} h => (D.seq S.F.toAF).graphSb_inj.mp h

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
