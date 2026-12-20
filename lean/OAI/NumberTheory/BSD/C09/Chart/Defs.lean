module

public import OAI.NumberTheory.BSD.C09.Chart.Prod
public import OAI.NumberTheory.BSD.C09.Chart.Pull
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

structure Palette (G : Stage) where
  Expr : Type 2
  obj : Expr → G.Obj
  pair : Expr → Expr → Expr
  pairIso (x y : Expr) : obj (pair x y) ≅ₒ obj x ×ₒ obj y

variable {G : Stage}

namespace Palette

variable (P : Palette G) (x y x' y' z : P.Expr) {Z : G.Obj}

def swapIso : P.obj (P.pair x y) ≅ₒ P.obj (P.pair y x) :=
  ((P.pairIso x y).trans (prodComm _ _)).trans (P.pairIso y x).symm

def assocIso : P.obj (P.pair (P.pair x y) z) ≅ₒ P.obj (P.pair x (P.pair y z)) :=
  (P.pairIso _ _).trans <| ((P.pairIso x y).prod (.refl _)).trans <|
  (prodAssoc _ _ _).trans <| ((Iso.refl _).prod (P.pairIso y z).symm).trans (P.pairIso _ _).symm

def fst : P.obj (P.pair x y) ⟶ₒ P.obj x :=
  (Obj.fst _ _).comp (P.pairIso x y).hom

def snd : P.obj (P.pair x y) ⟶ₒ P.obj y :=
  (Obj.snd _ _).comp (P.pairIso x y).hom

def inl : P.obj x ⟶ₒ P.obj (P.pair x y) :=
  (P.pairIso x y).symm.hom.comp (Obj.inl _ _)

def inr : P.obj y ⟶ₒ P.obj (P.pair x y) :=
  (P.pairIso x y).symm.hom.comp (Obj.inr _ _)

def lift (f : Z ⟶ₒ P.obj x) (g : Z ⟶ₒ P.obj y) : Z ⟶ₒ P.obj (P.pair x y) :=
  (P.pairIso x y).symm.hom.comp (f.prod g)

def desc (f : P.obj x ⟶ₒ Z) (g : P.obj y ⟶ₒ Z) : P.obj (P.pair x y) ⟶ₒ Z :=
  (f.desc g).comp (P.pairIso x y).hom

def pairMap (f : P.obj x ⟶ₒ P.obj x') (g : P.obj y ⟶ₒ P.obj y') :
    P.obj (P.pair x y) ⟶ₒ P.obj (P.pair x' y') :=
  ((P.pairIso x' y').symm.hom.comp (f.prodMap g)).comp (P.pairIso x y).hom

def pairIsoMap (e : P.obj x ≅ₒ P.obj x') (f : P.obj y ≅ₒ P.obj y') :
    P.obj (P.pair x y) ≅ₒ P.obj (P.pair x' y') :=
  (P.pairIso x y).trans <| (e.prod f).trans (P.pairIso x' y').symm

def pairCut (U : (P.obj x).Cut) (V : (P.obj y).Cut) : (P.obj (P.pair x y)).Cut :=
  (P.pairIso x y).symm.cut (U.prod V)

def graph (f : P.obj x ⟶ₒ P.obj y) : (P.obj (P.pair x y)).Cut :=
  (P.pairIso x y).symm.cut f.graph

end Palette

variable [G.Full]

structure Chart (P : Palette G) where
  d : (x : P.Expr) → Degree (P.obj x).Cut
  add (x y : P.Expr) (U V) :
    (d (P.pair x y)).extd (P.pairCut x y U V) = (d x).extd U + (d y).extd V
  diag (x : P.Expr) :
    (d (P.pair x x)).extd (P.graph x x (P.obj x).id) = (d x).extd ⊤
  swap (x y : P.Expr) (U) :
    (d (P.pair y x)).extd ((P.swapIso x y).cut U) = (d (P.pair x y)).extd U
  assoc (x y z : P.Expr) (U) :
    (d (P.pair x (P.pair y z))).extd ((P.assocIso x y z).cut U) =
    (d (P.pair (P.pair x y) z)).extd U

namespace Chart

variable {P : Palette G} (D : Chart P)

lemma ext (E : Chart P) (h : ∀ x, D.d x = E.d x) : D = E := by
  cases D
  cases E
  congr
  exact funext h

def Closed : Prop := ∀ x, (D.d x).Closed

variable (x y : P.Expr)

def paired : Degree (P.obj x ×ₒ P.obj y).Cut :=
  (D.d (P.pair x y)).pull (P.pairIso x y).symm

lemma paired_prod (U : (P.obj x).Cut) (V : (P.obj y).Cut) :
    (D.paired x y).extd (U.prod V) = (D.d x).extd U + (D.d y).extd V :=
  D.add x y U V

lemma reg_pairCut (U : (P.obj x).Cut) (V : (P.obj y).Cut) :
    (D.d (P.pair x y)).reg (P.pairCut x y U V) ↔ (D.d x).reg U ∧ (D.d y).reg V := by
  simp only [← Degree.extd_ne_bot, D.add, WithBot.add_ne_bot]

def Integral (f : P.obj x ⟶ₒ P.obj y) : Prop :=
  (D.paired x y).extd f.graph = (D.d x).extd ⊤

end Chart
end OAI.NumberTheory.BSD
