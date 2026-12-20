module

public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.C06.Match.Integral
public import OAI.NumberTheory.BSD.C06.Match.Wire
public import OAI.NumberTheory.BSD.C06.Match.Zoom
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Monoidal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Match

open ShaFiniteness Stage HeckeWeil.AR

structure Pair (A : AC) [A.Tensor] where
  b : A.Bundle
  c : A.Bundle
  neutral_b : b.Neutral
  neutral_c : c.Neutral
  rank_b : b.rank = 1
  rank_c : c.rank = 1
  pool : Set (Cell (b ⊗ᵦ c).Cut)
  integral : ∀ u ∈ pool, Cell.Integral (b ⊗ᵦ c) u
  e : ℕ → Cell (b ⊗ᵦ c).Cut
  mem_pool : ∀ n, e n ∈ pool
  pos : ∀ n, 0 < len (e n).yes

namespace Pair

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable (p : Pair A)

abbrev d : A.Bundle := p.b ⊗ᵦ p.c

def zoom : Zoom where
  scale n := len (p.e n).yes
  pos := p.pos

def mask (X : A.Bundle) (n : ℕ) : (p.d ⊗ᵦ X).Cut :=
  (p.e n).yes ⊗ₛ ⊤

def compress (X : A.Bundle) (U : (p.d ⊗ᵦ X).Cut) (n : ℕ) : (p.d ⊗ᵦ X).Cut :=
  U ⊓ p.mask X n

/-- Invariant under the pool of cells. -/
def Inv (X : A.Bundle) (U : (p.d ⊗ᵦ X).Cut) : Prop :=
  ∀ u ∈ p.pool, (Cell.left u X.fiber).Preserves U

def InvB (X : A.Bundle) (U : (p.b ⊗ᵦ X).Cut) : Prop :=
  p.Inv X (U.edge13 p.c.fiber)

def InvC (X : A.Bundle) (V : (p.c ⊗ᵦ X).Cut) : Prop :=
  p.Inv X (V.edge23 p.b.fiber)

/-- Matching means invariant and nearly the same after compression.
The discrepancy must be small relative to the rank of the selected cell. -/
structure Matches (X : A.Bundle) (U : (p.b ⊗ᵦ X).Cut) (V : (p.c ⊗ᵦ X).Cut) : Prop where
  invB : p.InvB X U
  invC : p.InvC X V
  near : p.zoom.Near (p.compress X (U.edge13 p.c.fiber))
    (p.compress X (V.edge23 p.b.fiber))

def Matched (X : A.Bundle) (U : (p.b ⊗ᵦ X).Cut) : Prop :=
  ∃ V, p.Matches X U V

/-- The mask in product coordinates. -/
def rectMask (X Y : A.Bundle) (n : ℕ) :
    ((p.b.fiber ⊗ₒ X.fiber) ⊗ₒ (p.c.fiber ⊗ₒ Y.fiber)).Cut :=
  (Obj.interchange p.b.fiber p.c.fiber X.fiber Y.fiber).hom.map
    (p.mask (X ⊗ᵦ Y) n)

/-- Rank scaling hypothesis, tested only on rational cuts. -/
structure Scales : Prop where
  sideB (X U) (h : p.InvB X U) (r : (p.b ⊗ᵦ X).Good U) (n : ℕ) :
    len (p.compress X (U.edge13 p.c.fiber) n) = p.zoom.scale n * len U
  sideC (X V) (h : p.InvC X V) (r : (p.c ⊗ᵦ X).Good V) (n : ℕ) :
    len (p.compress X (V.edge23 p.b.fiber) n) = p.zoom.scale n * len V
  rect (X Y U V) (h : p.InvB X U) (h' : p.InvC Y V)
    (r : (p.b ⊗ᵦ X).Good U) (r' : (p.c ⊗ᵦ Y).Good V) (n : ℕ) :
    len ((U ⊗ₛ V) ⊓ p.rectMask X Y n) = p.zoom.scale n * (len U * len V)

/-- An observation of an extension via a background.

The exact, length-preserving observer `R` need not preserve tensors;
a two-factor tensor is observed with a single shared background.
We ask that the observations produce exactly the matched cuts.
-/
structure Reflection (F : A.Map A') [F.Monoidal] where
  R : AddFun A'.G A.G
  [exactR : R.Exact]
  [volR : R.Vol]
  see (X : A.Bundle) : R.Link (F.G.obj X.fiber) (p.b.fiber ⊗ₒ X.fiber)
  deg_see (X U) :
    (p.b ⊗ᵦ X).deg ((see X).cut U) = (F.bundle X).deg U
  old_see (X U) :
    (see X).cut (F.G.cut U) = ⊤ ⊗ₛ U
  mem_range (X U) :
    U ∈ Set.range (see X).cut ↔ p.Matched X U
  pair (X Y : A.Bundle) :
    R.Link (F.G.obj X.fiber ⊗ₒ F.G.obj Y.fiber) ((p.b.fiber ⊗ₒ X.fiber) ⊗ₒ Y.fiber)
  old_pair (X Y U) :
    (pair X Y).cut (((F.G.root X.fiber).tens (F.G.root Y.fiber)).cut U) =
      U.edge23 p.b.fiber
  left_pair (X Y U) :
    (pair X Y).cut (U ⊗ₛ ⊤) = ((see X).cut U).edge12 Y.fiber
  right_pair (X Y U) :
    (pair X Y).cut (⊤ ⊗ₛ U) = ((see Y).cut U).edge13 X.fiber

attribute [instance] Reflection.exactR Reflection.volR

end Pair

end OAI.NumberTheory.BSD.C06.Match
