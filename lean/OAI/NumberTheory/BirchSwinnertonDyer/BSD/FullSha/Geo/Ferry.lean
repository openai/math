module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ArcBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Spec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

/-!
# From packets to rational ferries

Interface used in the closing argument. A ferry family for a plan of packets
and a mask is a choice of rational transport for every tuple of options,
with arc properties on the test set, and endpoint and pole estimates robust
under compatible changes of marker lattice.
-/

variable [Bundle V] [Bundle N]

/-- Demand robust to changing the marker lattice.

Given a full sublattice of the marker, with all gates lifting,
the rational transfer still has low pole and approximates any matching
endpoint gate at the test place on specialization. -/
def Robust (p : Plan b α) (m : Mask V N α b)
    (x : p.Tuple) {M : A.C} [Bundle M]
    (T : RIso (V ⊗ N ⊗ M) (V ⊗ N ⊗ M)) : Prop :=
  ∀ (S : Subobject V) (hS : liftCut S = ⊤)
    (g : (α → Y) → Gate (S : A.C) N),
    (∀ f, Gate.Hom S.arrow (g f) (m.gate f)) →
    let T' := ((RIso.lattice S hS).symm.right _).conjIso T
    T'.hom.pole ⊤ ≤ s.P ^ (0.6 - 10 * k.a) ∧
    ∀ (v : FPlace K) (f : α → Y), p.Match v x f →
    ∀ (t : ℝ), 0 < t → t ≤ s.P →
    let d := A.shiftAt K (.finite v) t
    let F := (m.W.cylL M).cylR (S : A.C)
    let hF := (m.rational.cylL M).cylR (S : A.C)
    ((T' ▶ᵣ F).spec d (hF.act _)).d₁
        (((g f).after M ▶ₐ F).spec d (hF.slideIso _))
      ≤ d.cost * s.L ^ (-30:ℝ)

structure Ferry (p : Plan b α) (m : Mask V N α b) where
  M : A.C
  [neutral : Neutral M]
  massM : mass M = 1
  move : p.Tuple → RIso (V ⊗ N ⊗ M) (V ⊗ N ⊗ M)
  keeps (x) {D : A.C} (c : Cut (D ⊗ V)) :
    (∀ f, ((m.gate f).before D).Preserves c) →
    ((move x).left D).push (pushCut (α_ D V (N ⊗ M)).hom (c ⊗ₖ ⊤)) =
      pushCut (α_ D V (N ⊗ M)).hom (c ⊗ₖ ⊤)
  valid (x v) : v ∈ b.test → (move x).Valid (A.shiftAt K (.finite v)).zone
  arc {x y v κ} : p.Walk v κ x y →
    Arc s (A.shiftAt K (.finite v)) κ
      (move x ▶ᵣ (m.W.cylL M).cylR V)
      (move y ▶ᵣ (m.W.cylL M).cylR V)
  robust (x) : Robust p m x (move x)

attribute [instance] Ferry.neutral

def Ready (A : Arith) [Shifts A] (s : Stage k) : Prop :=
  ∀ {V N : A.C} [Bundle V] [Bundle N] {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}
    (p : Plan b α) (m : Mask V N α b),
    mass V = 1 → mass N = 1 → Nonempty (Ferry p m)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
