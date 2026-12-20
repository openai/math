module
public import OAI.NumberTheory.EllipticRank.HX.ActZ
public import OAI.NumberTheory.EllipticRank.HX.Spell

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Spell

variable {X Y : C.Obj}

def sub {f g : X ⟶ₕ Y} (p : Spell f) (q : Spell g) : Spell (f-g) :=
  (p.add q.neg).move (sub_eq_add_neg _ _).symm

variable [G.Small I] [G.Small J] {A : I → C.Obj} {B : J → C.Obj}

def sum {f : I → (X ⟶ₕ Y)} (p : ∀ i, Spell (f i)) (hp : Legal p := by legal) :
    Spell (Hom.sum f) :=
  (codiag _ _).comp (pi p)

def copi {f : ∀ i, A i ⟶ₕ X} (p : ∀ i, Spell (f i))
    (hA : Legal A := by legal) (hf : Legal f := by legal) (hp : Legal p := by legal) :
    Spell (Hom.copi f) :=
  sum (fun i => (p i).comp (.eval ..))

@[legal] theorem legal_sub : Legal (@sub G kx C) := by unfold sub; legal

@[legal] theorem legal_sum : Legal (@sum G kx C) := by unfold sum; legal

@[legal] theorem legal_copi : Legal (@copi G kx C) := by unfold copi; legal

def matrix {f : ∀ j i, A i ⟶ₕ B j} (p : ∀ j i, Spell (f j i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hf : Legal f := by legal) (hp : Legal p := by legal) :
    Spell (Hom.matrix f) :=
  pi (fun j => copi (p j))

def copies (X : C.Obj) (n : ℕˢ) [G.Small (HFin n)] : Spell (Hom.copies X n) :=
  sum (fun _ => .id X)

def scalar (X : C.Obj) (a : G.Integer) : Spell (Hom.scalar X a) :=
  (copies X a.pos).sub (copies X (Scale.Integer.pos (-a)))

@[legal] theorem legal_matrix : Legal (@matrix G kx C) := by unfold matrix; legal

@[legal] theorem legal_copies : Legal (@copies G kx C) := by unfold copies; legal

@[legal] theorem legal_scalar : Legal (@scalar G kx C) := by unfold scalar; legal

/-- An integer matrix action, however generic the ambient wires, admits a spelling. -/
def actZ {D : Scale} (h : D ≤ G) (X : C.Obj) [D.Small I] [D.Small J]
    (F : D.MatZ I J) : Spell (Hom.actZ h X F) :=
  matrix (fun i j => scalar X ((F i j).widen h))

@[legal] theorem legal_actZ {D : Scale} :
    Legal (fun I J i j => @actZ G kx C I J i j D) := by unfold actZ; legal
