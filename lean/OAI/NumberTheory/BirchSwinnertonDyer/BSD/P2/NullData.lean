module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Log SharedCat

structure Bonus (P S : Type*) where
  covers : P → P → S → Prop
  side : S → P → P → Prop

instance (P S : Type*) : Bot (Bonus P S) := ⟨⟨⊥,⊥⟩⟩

variable {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]

namespace Bonus

def family [Controls P] [Controls S] (B : Bonus P S) {ι : Type} (u : ι → ℝ) :
    Bonus (Ctrl u P) (Ctrl u S) where
  covers p q s := ∀ i, B.covers (p i) (q i) (s i)
  side s p q := ∀ i, B.side (s i) (p i) (q i)

variable (B : Bonus P S) [Edges S]

inductive Extra : Cut (Twist I P S) → Cut (Twist I P S) → Cut (Twist I P S) → Prop where
  | covers {i j : I} (h : i ≠ j) {p q : Cut P} {s : Cut S}
      (hs : edge s.val) (test : B.covers p.val q.val s.val) :
      Extra (unaryCut i p) (unaryCut j q) (seamCut i j s)
  | side {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (hs : edge s.val) (test : B.side s.val p.val q.val) :
      Extra (seamCut i j s) (unaryCut i p) (unaryCut j q)

variable [Apart S] [GuardSite P S] [Triangles S]

def Rule (p q g : Cut (Twist I P S)) : Prop :=
  FrameRule p q g ∨ B.Extra p q g

end Bonus

variable [Mass P ℝ] [Mass S ℝ] [Nulls S]
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace GreenDiagram

variable {C : Type*} [Category* C] [Abelian C] (V : GreenDiagram I P S C)

def Volume [Length C] (b : ℝ) : Prop :=
  ∀ {D : Twist I P S} (d : D.Green),
    len (V.sec d) = ∏ᶠ i, (D.width i / b)

/-- Incidence at one (green) twist, when also all three decreases
are green. -/
def Incidence (a b g : Cut (Twist I P S)) (D : Twist I P S) : Prop :=
  ∀ (d : D.Green) da db dg, imageSubobject (V.lower d g dg) ≤
    imageSubobject (V.lower d a da) ⊔ imageSubobject (V.lower d b db)

def High (a b g : Cut (Twist I P S)) : Prop :=
  ∀ σ : SeamTuple I S, ∃ t : ℝ, ∀ D : Twist I P S,
    D.seam = σ → (∀ i, t ≤ D.width i) → V.Incidence a b g D

/-- Incidences for null enlargements of a side-shaped triple. -/
def Side (i j : I) (s : Cut S) (p q : Cut P) : Prop :=
  ∀ a g : Cut S, a.val ∈ nulls S → g.val ∈ nulls S →
    s.val ≤ a.val → a.val - s.val ≤ g.val →
    V.High (seamCut i j a) (unaryCut i p) (seamCut i j g + unaryCut j q)

variable [Apart S] [Edges S] [GuardSite P S]

structure Guards (B : Bonus P S) : Prop where
  anchor {i j : I} (h : i ≠ j) {p q : Cut P} {s : Cut S}
      (hs : s.val ∈ nulls S) (test : covers p.val q.val s.val) :
    ∀ D, V.Incidence (unaryCut i p) (unaryCut j q) (seamCut i j s) D
  pin {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (hs : edge s.val) (test : costPin s.val p.val q.val) :
    V.Side i j s p q
  edges {i j : I} (h : i ≠ j) {s t : Cut S} {q : Cut P}
      (hs : edge s.val) (ht : edge t.val) (ha : apart s.val t.val)
      (test : costEdges s.val t.val q.val) :
    ∀ a b g : Cut S, a.val ∈ nulls S → b.val ∈ nulls S → g.val ∈ nulls S →
      s.val ≤ a.val → t.val ≤ b.val → apart a.val b.val →
      a.val - s.val + (b.val - t.val) ≤ g.val →
      V.High (seamCut i j a) (seamCut i j b) (seamCut i j g + unaryCut j q)
  bonusCovers {i j : I} (h : i ≠ j) {p q : Cut P} {s : Cut S}
      (hs : edge s.val) (test : B.covers p.val q.val s.val) :
    ∀ g : Cut S, g.val ∈ nulls S → s.val ≤ g.val →
      V.High (unaryCut i p) (unaryCut j q) (seamCut i j g)
  bonusSide {i j : I} (h : i ≠ j) {s : Cut S} {p q : Cut P}
      (hs : edge s.val) (test : B.side s.val p.val q.val) :
    V.Side i j s p q

end GreenDiagram

namespace ScalarCore

variable {A R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable [Controls P] [Controls S] [ControlsFlip S] [ControlsMass P] [ControlsMass S]
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
variable (W : ScalarCore (WideNullLayout A S hr) L M) (F : SensorSystem R C)

abbrev sensedGreen [Finite I] (k : I ↪ A) (j : J) : GreenDiagram I P S (C j) :=
  W.rawGreen k ⋙ F.eval j

variable [∀ j, Length (C j)] [Apart P] [Apart S] [Edges S] [GuardSite P S]

structure NullData (B : Bonus P S) : Prop where
  binary {I ι : Type} [Finite I] (b : Budget ι) (k : ι → I ↪ A) : (W.vpGreen b k).Binary
  volume {I : Type} [Finite I] (k : I ↪ A) (j : J) : (W.sensedGreen F k j).Volume (mass r)
  guards {I : Type} [Finite I] (k : I ↪ A) (j : J) : (W.sensedGreen F k j).Guards B

end ScalarCore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
