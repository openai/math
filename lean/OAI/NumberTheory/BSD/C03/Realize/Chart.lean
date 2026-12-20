module

public import OAI.NumberTheory.BSD.C03.Realize.Laws
public import OAI.NumberTheory.BSD.C03.Realize.Bill
public import OAI.NumberTheory.BSD.C03.Realize.Transversal
public import OAI.NumberTheory.BSD.C09.Chart.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open Classical OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize.Raw

variable {V : Type} {ν : V → ℝ} (R : Raw ν)

structure Expr : Type 2 where
  root : R.P.Obj
  refs : R.Ref root

instance : Small.{1} R.Expr where
  equiv_small := ⟨(x : R.P.Obj) × R.Ref x,
    ⟨{ toFun := fun e => ⟨e.root, e.refs⟩
       invFun := fun p => ⟨p.1, p.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }⟩⟩

def plain (x : R.P.Obj) : R.Expr := ⟨x,0⟩

instance : Nonempty R.Expr := ⟨R.plain R.P.unit⟩

variable [hR : R.Laws]

@[implicit_reducible] def palette : Palette R.G where
  Expr := R.Expr
  obj x := R.F.obj x.root
  pair x y := ⟨_, R.refProd x.refs y.refs⟩
  pairIso _ _ := R.F.prodIso _ _

instance : Small.{1} R.palette.Expr :=
  inferInstanceAs (Small.{1} R.Expr)

instance : Nonempty R.palette.Expr :=
  inferInstanceAs (Nonempty R.Expr)

variable {x y : R.P.Obj}

theorem iso_of_carries {Z : R.Ref x} {W : R.Ref y}
    (e : x ≅ₚ y) (h : ∀ v, R.Carries e (Z v) (W v)) (X) :
    (R.deg y W).extd ((R.F.mapIso e).cut X) = (R.deg x Z).extd X := by
  obtain ⟨g,t⟩ := R.graph_of_carries (hR.h_graph _) h
  exact ((R.deg _ (R.refProd Z W)).pull (R.F.prodIso x y).symm).extd_iso_of_graph
    _ _ (R.extd_prod Z W) (R.F.mapIso e) g t X

theorem diag_rule (x : R.Expr) :
    (R.deg _ (R.refProd x.refs x.refs)).extd
        (R.palette.graph x x (R.F.obj x.root).id) =
      (R.deg x.root x.refs).extd ⊤ := by
  rw [← R.F.map_id]
  exact R.extd_diag_of_le (hR.h_graph _) (fun _ => le_rfl)

theorem swapIso (a b : R.Expr) :
    R.palette.swapIso a b = R.F.mapIso (R.P.prodComm a.root b.root) := by
  rw [R.F.mapIso_prodComm]
  rfl

theorem assocIso (a b c : R.Expr) :
    R.palette.assocIso a b c = R.F.mapIso (R.P.prodAssoc a.root b.root c.root) := by
  rw [R.F.mapIso_prodAssoc]
  rfl

def chart : Chart R.palette where
  d (x : R.Expr) := R.deg x.root x.refs
  add (x y : R.Expr) := R.extd_prod x.refs y.refs
  diag := R.diag_rule
  swap (a b : R.Expr) U := by
    rw [R.swapIso]
    apply R.iso_of_carries
    intro v
    exact hR.prodComm (a.refs v) (b.refs v)
  assoc (a b c : R.Expr) U := by
    rw [R.assocIso]
    apply R.iso_of_carries
    intro v
    exact hR.prodAssoc (a.refs v) (b.refs v) (c.refs v)

theorem chart_closed : R.chart.Closed :=
  fun (a : R.Expr) => R.closed a.root a.refs

theorem integral_plain (f : x ⟶ₚ y) :
    R.chart.Integral (R.plain x) (R.plain y) (R.F.map f) := by
  change (R.deg _ (R.refProd 0 0)).extd (R.graph f) = (R.deg x 0).extd ⊤
  rw [refProd_zero, extd_zero, extd_zero, hR.h_graph, hR.top]

theorem integral_carries {Z : R.Ref x} {W : R.Ref y}
    (e : x ≅ₚ y) (h : ∀ v, R.Carries e (Z v) (W v)) :
    R.chart.Integral ⟨x,Z⟩ ⟨y,W⟩ (R.F.mapIso e).hom ∧
      (R.chart.d ⟨x,Z⟩).d ⊤ = (R.chart.d ⟨y,W⟩).d ⊤ := by
  obtain ⟨g,t⟩ := R.graph_of_carries (hR.h_graph _) h
  rw [Degree.extd_top, Degree.extd_top] at t
  exact ⟨g,WithBot.coe_eq_coe.mp t⟩

end OAI.NumberTheory.BSD.Realize.Raw
