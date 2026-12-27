module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin

/-!
# Specification for the sharply priced model

We isolate what is required of the construction, which the restoration
after the factorization will provide.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

/-- A uniform choice of sharply priced models. -/
structure Register where
  dress {α I : Type} [Finite I] [LinearOrder I] {C : Context} {P : Primary}
    {b : Budget α} {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
    (u : Bill C P b B x c) : Dress (booth C.R b B) u.X

variable {α β I : Type} [Finite I] [LinearOrder I]
variable {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}

/-- Arrow from a smaller twist to a larger one in a family, across any fan. -/
def Bill.row (u : Bill C P b B x c) {y : I} {f : Fringe b.loose}
    {A N D} (w : f.Fan y A N D) :
    (u.pull f.drop).Wire N ⟶ (Obj.change (VP.reindex f.drop)).obj (u.Wire D) :=
  (Γ (u.pull f.drop).X).map (homOfLE w.ND) ≫ ((u.pullTxn f.drop).app D).inv

theorem fringe_batch (f : Fringe b.loose) : b.Batch f.fiber :=
  (f.reindex (c := b) id b.loose_lin).fits

/-- Split epi after batching. -/
def Collects {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [Preadditive D] [Preadditive E]
    {p : D ⥤ E} {t : E ⥤ D} [p.Additive] [t.Additive] (a : BatchAdj p t)
    {X : Obj E} (Y : Obj D) (g : X ⟶ (Obj.change p).obj Y) : Prop :=
  IsSplitEpi ((Obj.change t).map g ≫ (Obj.changeNat a.left.counit).app Y)

/-- A row of arrows has a sharp lift that becomes split epi on batching. -/
def Ward.Cover {R : Realization} [R.World]
    {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    {cash : Bool} {X Y}
    (k : Ward (booth R (b.comp (Sigma.fst (β := δ))) (fun j => B j.1) cash) X)
    (m : Ward (booth R b B cash) Y)
    (h : b.Batch δ) (f : X ⟶ (Obj.change (VP.fan δ)).obj Y) : Prop :=
  ∃ g, k.Match (m.pull Sigma.fst) f g ∧ Collects (VP.adj h) m.rep g

namespace Register

structure Keeps (r : Register) (u : Bill C P b B x c) : Prop where
  pmat : IsPMat (blankRays b I) (r.dress u).Y
  frame : IsFrame u.margin u.margin FrameRule (RΓ (r.dress u).Y)
  coat {β : Type} (q : β → α) :
    (r.dress u).Coat (haul C.R b B q) (r.dress (u.pull q)) (u.pullTxn q)
  short (s : Cut (Ctrl b.loose.u ℝ)) (hs : Slate c s.val) :
    ((r.dress u).slot [iarch x s]).PaidHom (u.ink.slot [iarch x s]) (u.exit s) ∧
    (u.ink.slot [iarch x s]).PaidHom ((r.dress u).slot [iarch x s]) (u.enter s)
  fan {y : I} {f : Fringe b.loose} {A N D} (w : f.Fan y A N D) (h : u.Wide A) :
    ((r.dress (u.pull f.drop)).ward N).Cover ((r.dress u).ward D) (fringe_batch f) (u.row w)

def Accurate (r : Register) : Prop :=
  ∀ {α I : Type} [Finite I] [LinearOrder I] {C : Context} {P : Primary}
    {b : Budget α} {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
    (u : Bill C P b B x c), r.Keeps u

end Register
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
