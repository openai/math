module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Aggregation of local subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter
open scoped Ac Topology

/-- Subobjects in a fixed window. -/
abbrev Win {R : Arith} (v : R.Place) (a b : ℝ) (X : R.Bundle) :=
  Sb (v.reduce a b X.obj)

section Finite

variable {R : Arith} (v : R.Place) (a b : ℝ)

/-- Amplification on the left. -/
def ampWin (Z X : R.Bundle) (s : Win v a b X) : Win v a b (Z.tensor X) :=
  (tAssoc Z.obj X.obj (v.window a b)).inv.push ((tLeft Z.obj).sub s)

/-- Binary sum of subobjects. -/
def bipWin (X Y : R.Bundle) (s : Win v a b X) (t : Win v a b Y) : Win v a b (X.bip Y) :=
  ((v.reduce a b).bipIso X.obj Y.obj).inv.push (s.prod t)

variable {ι : Type}

def Fold.win : (t : Fold ι) → (X : ι → R.Bundle) →
    (∀ i, Win v a b (X i)) → Win v a b (t.bundle X)
  | .leaf i, _, s => s i
  | .pair t u, X, s => bipWin v a b _ _ (Fold.win t X s) (Fold.win u X s)

def Avg.win (p : Avg R ι) (X : ι → R.Bundle) (s : ∀ i, Win v a b (X i)) :
    Win v a b (p.bundle X) :=
  p.tree.win v a b _ (fun i => ampWin v a b p.ribbon (X i) (s i))

end Finite

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}

abbrev Grid.Wins (X : Grid R ι) (v : ∀ i, (R i).Place) (a b : ℝ) :=
  ∀ i j, Win (v i) a b (X i j)

namespace Agg

variable (A : Agg U R S ι) {v : ∀ i, (R i).Place} {w : S.Place}
  (r : PlaceBridge A.p v w) (a b : ℝ)

/-- Window operation. -/
def win (X : Grid R ι) (ui : UI U (A.row X)) (s : X.Wins v a b) :
    Win w a b (A.bundle X) :=
  r.win (A.bridge X ui) a b
    (fun i => (A.avg i).win (v i) a b (X i) (s i))

/-- Relation on window subobjects. -/
structure Loc (X : Grid R ι) (s : X.Wins v a b) (t : Win w a b (A.bundle X)) : Prop where
  good : X.Good U
  ui : UI U (A.row X)
  eq : A.win r a b X ui s = t

variable {A r a b} in
theorem Loc.uniq {X s t t'} (h : A.Loc r a b X s t) (k : A.Loc r a b X s t') : t = t' :=
  h.eq.symm.trans k.eq

structure LocLaws : Prop where
  top {X : Grid R ι} : X.Good U → A.Loc r a b X (fun _ _ => ⊤) ⊤
  bot {X : Grid R ι} : X.Good U → A.Loc r a b X (fun _ _ => ⊥) ⊥

  inf {X s t s' t'} :
    A.Loc r a b X s t → A.Loc r a b X s' t' →
    A.Loc r a b X (fun i j => s i j ⊓ s' i j) (t ⊓ t')
  sup {X s t s' t'} :
    A.Loc r a b X s t → A.Loc r a b X s' t' →
    A.Loc r a b X (fun i j => s i j ⊔ s' i j) (t ⊔ t')
  le {X s t s' t'} (_ : A.Loc r a b X s t) (_ : A.Loc r a b X s' t') :
    (Most U.f fun i j => s i j ≤ s' i j) → t ≤ t'
  len {X s t} : A.Loc r a b X s t →
    Tendsto (fun i => avgReal (fun j => (v i).len (s i j).obj)) U.f (𝓝 (w.len t.obj))
  sp (m : ∀ i, Specialization (v i)) (n : Specialization w) [∀ i, (m i).Good] {X c d} :
    r.Spec m n → A.Cut X c d →
    A.Loc r a b X (fun i j => (m i).sp a b (X i j) (c i j)) (n.sp a b (A.bundle X) d)

class LocAPI : Prop where
  laws {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}
    (A : Agg U R S ι) {v w} (r : PlaceBridge A.p v w) {a b} :
    A.Ready → a ≤ b → A.LocLaws r a b

end Agg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
