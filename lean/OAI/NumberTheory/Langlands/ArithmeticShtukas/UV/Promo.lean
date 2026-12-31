module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub

/-!
# UV activation across two slots

A rectangle is the simultaneous purchase of two posed receipts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications
open PIT Supply Cuisine Tide Anchor Origin

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

/-- A receipt recipe at each pose (unpaid on invalid poses). -/
abbrev Fleet (l : S.Scope p) (U : UFrame I) (L : Lamps M) :=
  Pose l → Recipe U L (Set Unit)

variable {U : UFrame I} {L : Lamps M}

def cut (r : Fleet l U L) (x : Qty) (A : Batch M.N) (f : Pose l) :=
  (r f).k x A Set.univ

/-- Tiling a UV plaque at fixed batch. -/
structure Split (o : Origin l a) (r : Fleet l U L) (x : Qty) (A : Batch M.N) : Prop where
  tiles {f} (h : o.Valid f) (π : Finpartition f.u) :
    cut r x A f = π.parts.inf fun u => cut r x A (f.shrink u)
  length {f} (h : o.Valid f) (π : Finpartition f.u) :
    (∑ u ∈ π.parts, len _ (cut r x A (f.shrink u)).quot) =
    len _ (cut r x A f).quot

def ballot (U : UFrame I) (L : Lamps M) (A : Batch M.N) (X : Sides L A) :
    Sb (meal U L A) :=
  (plank U L).totalSub (glow L A) X

/-- Lower bound direction of the rectangle glb for one pair of representatives. -/
def Base (o : Origin l a) (r s : Fleet l U L)
    (t : Recipe U L (Plaque S)) (x y : Qty) (A B : Batch M.N) : Prop :=
  ∀ Ω f g, o.Offer Ω f g → ∀ X Y,
    ballot U L A X = cut r x A f →
    ballot U L B Y = cut s y B g →
    t.k (x+y) (A.mul B) Ω ≤ ballot U L (A.mul B) (rect L A B X Y)

/-- Lower bound on occupied length for a finite list. -/
def Numeric (o : Origin l a) (r s : Fleet l U L)
    (x y : Qty) (A B : Batch M.N)
    (D : Finset (Pose l × Pose l)) (target : ℝ) : Prop :=
  ∀ (X : Pose l → Sides L A) (Y : Pose l → Sides L B),
    (∀ f, o.Valid f → ballot U L A (X f) = cut r x A f) →
    (∀ g, o.Valid g → ballot U L B (Y g) = cut s y B g) →
    target ≤ len _
      (D.inf (fun i => ballot U L (A.mul B) (rect L A B (X i.1) (Y i.2)))).quot

/-- The comparison, at two activated batches. No tensor on bowl required.
Representatives are unconstrained. -/
def Promo (o : Origin l a) (r s : Fleet l U L)
    (t : Recipe U L (Plaque S)) (x y : Qty) (A B : Batch M.N) : Prop :=
  ∀ Ω (X : Pose l → Sides L A) (Y : Pose l → Sides L B),
    (∀ f, o.Valid f → ballot U L A (X f) = cut r x A f) →
    (∀ g, o.Valid g → ballot U L B (Y g) = cut s y B g) →
    IsGLB {z | ∃ f g, o.Offer Ω f g ∧
        z = ballot U L (A.mul B) (rect L A B (X f) (Y g))}
      (t.k (x+y) (A.mul B) Ω)

variable {T : Theme I}

/-- Aperture. -/
def Tiled (o : Origin l a) (m : T.Records) {D : Face} (b : Bay D)
    (r : Fleet l U L) : Prop :=
  ∀ ⦃x A y k c⦄, b.Wide x → Swell M (m.station U D) x A y k c →
    Split o r x A

def Translucent (o : Origin l a) (m : T.Records) {d : Stereo.Twin} (σ : Strait d)
    (r s : Fleet l U L) (t : Recipe U L (Plaque S)) : Prop :=
  ∀ ⦃x A y B x' m₁ k y' m₂ n z' m₃ c⦄, σ.left.Wide x → σ.right.Wide y →
    Swell M (m.station U d.fx) x A x' m₁ k →
    Swell M (m.station U d.fy) y B y' m₂ n →
    Swell M (m.station U d.face) (x+y) (A.mul B) z' m₃ c →
      Promo o r s t x y A B


end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
