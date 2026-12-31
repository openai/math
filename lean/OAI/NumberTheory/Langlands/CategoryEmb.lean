module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ResolutionModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.WireSys.PullStrict
public import OAI.NumberTheory.Langlands.WireSys.Over

/-!
# Generic systems of arithmetic models

A based map of arithmetic models induces a square on generic categories
over wires. For the strict version of this square, pull back the system
of the target category to the source category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith WireSys
open scoped Ac

namespace ArithmeticIntersections.Arith

variable {R R' : Arith} (m : Map R R')

def Map.categoryEmb : R.wireSys.EmbOver m.gT R'.wireSys where
  app := m.g.sub
  app_top := m.g.sub_top
  app_bot := m.g.sub_bot
  app_sup := m.exactG.sub_sup
  app_inf := m.exactG.sub_inf
  app_map := m.exactG.sub_push
  app_pre := m.exactG.sub_pull
  app_cyl Y X p := by
    have h := m.gT.sub_tensor m.exactG.rightExact p (⊤ : Sb Y)
    rw [AF.sub_top, Sb.tensor_top, Sb.tensor_top] at h
    exact h
  rk_app p := ((len R'.G).rk_monic (m.exactG.map_monic p.incl_monic)).trans (m.rank_eq _)

theorem Map.categoryEmb_app {X} (p : R.wireSys.pred X) :
    m.categoryEmb p = m.g.sub p := rfl

end ArithmeticIntersections.Arith

namespace WireSys.ArithModel

variable {C : Ac.{0}} [Tensor C] {S S' : WireSys C}
  (M : S.ArithModel) (M' : S'.ArithModel)

abbrev genericWire : TFun C M.R.G := M.F.seq M.R.genT

/-- Wire embedding into the category system, over the generic wire functor. -/
def catSide : S.EmbOver M.genericWire M.R.wireSys :=
  M.emb.asOver

theorem catSide_app {X} (p : S.pred X) :
    M.catSide p = M.cut p := rfl

variable (m : BasedMap M.F M'.F)

/-- Version of the category side for the target model, also regarded over
the *source* generic wire functor (with codomain consequently pulled
back over the map functor on the generic category). -/
def rightSide : S'.EmbOver M.genericWire m.gT.wireSys :=
  (((castEmb (pull_seq ..)).comp (WireSquare.byIso m.gTI.symm).cut).comp M'.emb).asOver

theorem rightSide_app {X} (p : S'.pred X) :
    M.rightSide M' m p = (m.giso X).inv.push (M'.cut p) :=
  WireSquare.byIso_cut_apply m.gTI.symm _

theorem category_square {X} (p : S.pred X) (p' : S'.pred X)
    (h : m.cut (M.cut p) = M'.cut p') :
    M'.R.wireSys.map (m.gTI.app X).hom (m.categoryEmb (M.catSide p)) = M'.catSide p' :=
  h

theorem category_square_strict {X} (p : S.pred X) (p' : S'.pred X)
    (h : m.cut (M.cut p) = M'.cut p') :
    m.categoryEmb.toEmb (M.catSide p) = M.rightSide M' m p' := by
  rw [rightSide_app, ← h]
  let x := m.g.sub (M.cut p)
  change x = (m.giso X).inv.push ((m.giso X).hom.push x)
  rw [← Mor.seq_push]
  simp

end WireSys.ArithModel

end OAI.NumberTheory.Langlands
