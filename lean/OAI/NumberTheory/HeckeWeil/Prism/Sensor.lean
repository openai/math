module

public import OAI.NumberTheory.HeckeWeil.Prism.PL.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open Filter Topology

/-- A label sensor: a label tap of quotient q along body h, plus a
masked exposure of y up to e. -/
@[ext] structure Sensor (V L K : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- Quotient tapped at sites giving body h. -/
  q : Setoid L
  /-- Body profile. -/
  h : PL V
  /-- Exposure profile. -/
  e : PL V
  /-- Signal exposed at e. -/
  y : L → K

/-- Configuration. -/
abbrev Kit (V L K : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Finset (Sensor V L K)

variable {V L M K : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Support profile. -/
structure PL.Body (h : PL V) : Prop where
  cvx : h.Cvx
  homog : h.Homog

/-- Determined by class. -/
def SetoidHas (q : Setoid L) (y : L → K) : Prop := ∀ ⦃x z⦄, q.r x z → y x = y z

/-- Pull sensor to other labels. -/
def Sensor.pull (s : Sensor V L K) (f : M → L) : Sensor V M K :=
  { s with q := Setoid.comap f s.q, y := s.y ∘ f }

/-- Classical equality, e.g., for `Finset.image`. -/
abbrev Sensor.decided : DecidableEq (Sensor V L K) := fun _ _ => Classical.propDecidable _

attribute [local instance] Sensor.decided

/-- Pull sensors to other labels. -/
def Kit.pull (c : Kit V L K) (f : M → L) : Kit V M K := c.image (·.pull f)

variable [Field K]

/-- `ValGE v x a`: v(x) ≥ a (zero valued as positive infinity). -/
def ValGE (v : K → ℝ) (x : K) (a : ℝ) : Prop := x ≠ 0 → a ≤ v x

namespace Sensor

/-- Label tap only. -/
def label (q : Setoid L) (h : PL V) : Sensor V L K := ⟨q, h, h, 0⟩

/-- Exposure, full label. -/
def full (h e : PL V) (y : L → K) : Sensor V L K := ⟨⊥, h, e, y⟩

/-- Valid sensor. -/
structure Good (s : Sensor V L K) (v : K → ℝ) : Prop where
  body : s.h.Body
  le : s.h ≤ s.e
  near : s.h =ᶠ[𝓝 0] s.e
  has : SetoidHas s.q s.y
  int : ∀ x, ValGE v (s.y x) 0

end Sensor

namespace Kit

/-- Valid sensors. -/
def Good (c : Kit V L K) (v : K → ℝ) : Prop :=
  ∀ s ∈ c, s.Good v

/-- Cloud sensors separate labels. -/
def Sep (c : Kit V L K) : Prop := ∀ ⦃x z⦄, (∀ s ∈ c, s.q.r x z) → x = z

/-- Admissible generator. -/
structure OK (c : Kit V L K) (v : K → ℝ) : Prop where
  good : c.Good v
  sep : c.Sep

/-- Label detection calculus. Profiles in Detects are bodies (for good kits). -/
inductive Detects (c : Kit V L K) : Setoid L → PL V → Prop
| trivial {h} (body : PL.Body h) : Detects c ⊤ h
| basic {s} (mem : s ∈ c) : Detects c s.q s.h
| lower {q h g} : Detects c q g → PL.Body h → h ≤ g → Detects c q h
| sup {q h g} : Detects c q h → Detects c q g → Detects c q (h ⊔ g)
| mono {q r h} : Detects c q h → q ≤ r → Detects c r h
| inf {q r h} : Detects c q h → Detects c r h → Detects c (q ⊓ r) h

end Kit

/-- Exposure inference rules. -/
inductive Infers {A : Type} [CommRing A] [Algebra K A]
    (v : K → ℝ) (base : A → PL V → Prop) : A → PL V → Prop
| basic {y f} : base y f → Infers v base y f
| lower {y f g} : Infers v base y g → f ≤ g → Infers v base y f
| zero {f} : Infers v base 0 f
| sup {y f g} : Infers v base y f → Infers v base y g → Infers v base y (f ⊔ g)
| neg {y f} : Infers v base y f → Infers v base (-y) f
| smul {y f} {a : K} {b : ℝ} : Infers v base y f → ValGE v a b →
    Infers v base (a • y) (f + PL.const b)
| add {y z f} : Infers v base y f → Infers v base z f → Infers v base (y + z) f
| mul {y z f g} {k : PL V} : Infers v base y f → Infers v base z g →
    (∀ x x', k (x + x') ≤ f x + g x') → Infers v base (y * z) k

namespace Kit

/-- Base for inference. -/
inductive Supply (c : Kit V L K) (v : K → ℝ) : (L → K) → PL V → Prop
| detects {q h y} {b : ℝ} : c.Detects q h → SetoidHas q y →
    (∀ x, ValGE v (y x) b) → Supply c v y (h + PL.const b)
| basic {s} (mem : s ∈ c) : Supply c v s.y s.e

/-- Exposure calculus. -/
abbrev Exposes (c : Kit V L K) (v : K → ℝ) : (L → K) → PL V → Prop :=
  Infers v (c.Supply v)

/-- c covers d if any reading of d is already exposed by c. -/
def Covers (c d : Kit V L K) (v : K → ℝ) : Prop :=
  ∀ s ∈ d, c.Detects s.q s.h ∧ c.Exposes v s.y s.e

end Kit

/-- Body and exposure profiles vary affinely. -/
structure Sensor.Chord (t : ℝ) (a b c : Sensor V L K) : Prop where
  q₁ : a.q = c.q
  q₂ : b.q = c.q
  y₁ : a.y = c.y
  y₂ : b.y = c.y
  h : c.h = (1 - t) • a.h + t • b.h
  e : c.e = (1 - t) • a.e + t • b.e

/-- Sensor lists in chord position, repetitions allowed. -/
def Kit.Chord (t : ℝ) (a b c : Kit V L K) : Prop :=
  ∃ (I : Type) (_ : Finite I) (f g h : I → Sensor V L K),
    (↑a : Set _) = Set.range f ∧ (↑b : Set _) = Set.range g ∧
    (↑c : Set _) = Set.range h ∧ ∀ i, Sensor.Chord t (f i) (g i) (h i)

end OAI.NumberTheory.HeckeWeil.Prism
