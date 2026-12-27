module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairWide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Poly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat Filter

namespace Rx

/-- Admissibility of a compact prescription. -/
structure Good (P : Rx) : Prop where
  nonneg : 0 ≤ P
  pinned : P.Pinned
  smooth : P.seam.Smooth
  compact : P.seam.Compact

structure Split (P Q : Rx) (V : Pole) : Prop where
  left : P.Good
  right : Q.Good
  y_left : P.y = 0
  y_right : Q.y = 0
  disj : P ⊓ Q = 0
  guards : Guards P Q V

/-- Polynomial for the triple criterion. `L` will be seam-only. -/
def tripleB (P Q : Rx) (V : Pole) (L : Rx) (D : Pole × Pole) : ℝ :=
  (ofY V).B D + (P+Q).B D - P.B D + (P+L).B D

/-- Width condition sufficient for the exact length formula of a sharp
pair: allow two disjoint effective corrections, either of which makes
the packet zero. Also suffices to invoke the guard rule if clear for
the sum, without any dependence on the guard. -/
def Clear (P : Rx) (D : Pole × Pole) : Prop :=
  ∃ q s : Profile, 0 ≤ q ∧ q.Smooth ∧ 0 ≤ s ∧ s.Smooth ∧ q ⊓ s = 0 ∧
    (P.seam + q).IsNull ∧ (P.seam + s).IsNull ∧
    (P + ofSeam q + ofSeam s).Wide D

end Rx

namespace PairSheet
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable (W : PairSheet C)
attribute [local instance 2000] Preorder.smallCategory

/-- The guard rule holds at sufficiently large widths. -/
def HasGuard : Prop :=
  ∀ {P Q : Rx} {V : Pole}, P.Split Q V →
    ∀ᶠ D in wideRects, W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q


/-- First three clauses of sharpness. -/
structure IsTight (r : ℝ) : Prop where
  lengths : W.HasLengths r
  nullLength {p : Profile} : 0 ≤ p → p.Smooth → p.IsNull →
    ∀ D, size (W.vanish D p) = r * ((D.1.width - p.mu)⁺ * (D.2.width - p.nu)⁺)
  pullback {p : Profile} : 0 ≤ p → p.Smooth →
    ∀ {D E} (h : E ≤ D), (W.vanish D p).pull (W.incl h) = W.vanish E p
  eventualLength {p : Profile} : 0 ≤ p → p.Smooth → p.Compact →
    ∀ᶠ D in wideRects, size (W.vanish D p) = r * (Rx.ofSeam p).B D

/-- Sharp pair with length multiplier `r`. -/
structure IsSharp (r : ℝ) : Prop extends W.IsTight r where
  guardRule : W.HasGuard
  guardSwap : W.swap.HasGuard

/-- Inner approximation by subobjects compatible by pullback at
all rectangles: for the compact seams of clause (i). -/
structure Pocket (r : ℝ) (p : Profile) (J : ∀ D, Subobject (W.obj D)) : Prop where
  le (D) : J D ≤ W.vanish D p
  pull {D E} (h : E ≤ D) : (J D).pull (W.incl h) = J E
  size {D} (hw : (Rx.ofSeam p).Wide D) : r * (Rx.ofSeam p).B D ≤ size (J D)

/-- Second criterion bound at D. -/
def LowerTriple (r : ℝ) (D : Pole × Pole) : Prop :=
  ∀ {P Q : Rx} {V : Pole} {l : Profile},
    P.Split Q V →
    0 ≤ l → l.Smooth → l.Compact →
    P.seam ⊓ l = 0 → Q.seam ⊓ l = 0 →
    (P + Q + Rx.ofY V + Rx.ofSeam l).Wide D →
    r * P.tripleB Q V (Rx.ofSeam l) D ≤
      tripleSize (W.lower D (0,V)) (W.kernel D (P + Rx.ofSeam l)) (W.kernel D Q)

/-- The two lower bounds of the criterion, both orientations (the first
is symmetric). -/
structure PCrit (r : ℝ) : Prop where
  lengths : W.HasLengths r
  lower {p : Profile} : 0 ≤ p → p.Smooth → p.Compact → ∃ J, W.Pocket r p J
  lowerTriple (D) : W.LowerTriple r D
  lowerTripleSwap (D) : W.swap.LowerTriple r D

end PairSheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
