module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Form

/-!
# Real energy state

The data represent one grading at a time of a word in the entanglement argument.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

/-- Energy/Euler/covariance/interaction of a grading.
Convergence is pointwise for energy and norm for the forms. -/
abbrev State (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (V → ℝ) × Form V × Form V × Form V

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace State

@[match_pattern] def mk (w : V → ℝ) (e g h : Form V) : State V := (w,e,g,h)

/-- Twice energy at a positive test (set to 0 elsewhere). -/
def w (s : State V) := s.1
/-- Euler. -/
def e (s : State V) := s.2.1
/-- Pairing of mean-vectors, with rank weights. -/
def g (s : State V) := s.2.2.1
/-- Correction `κ ‖mean(x,y)‖²` for pairs of probes on the same block. -/
def h (s : State V) := s.2.2.2

/-- Twice-energy after centering at grade-means. -/
def r (s : State V) (x : V) := s.w x - s.g x x

/-- Euler after centering. -/
def b (s : State V) := s.e + s.h - s.g

/-- Deficit (monotone). -/
def d (s : State V) (x : V) := s.r x - s.b x x

end State

/-- The positive tests form a convex cone with nonempty interior. -/
structure Cone (K : Set V) : Prop where
  add {x y : V} : x ∈ K → y ∈ K → x+y ∈ K
  smul {x : V} {a : ℝ} : 0 ≤ a → x ∈ K → a • x ∈ K
  thick : (interior K).Nonempty

/-- Energy axiom and basic properties of a state. -/
structure Legal (K : Set V) (s : State V) : Prop where
  off {x} : x ∉ K → s.w x = 0
  g_pos X : 0 ≤ s.g X X
  h_pos {x y} : x ∈ K → y ∈ K → 0 ≤ s.h x y
  w_smul {x} {a : ℝ} : x ∈ K → 0 ≤ a → s.w (a • x) = a^2 * s.w x
  r_pos {x} : x ∈ K → 0 ≤ s.r x
  convex {x y} {a b : ℝ} : x ∈ K → y ∈ K → 0 ≤ a → 0 ≤ b → a+b=1 →
    s.r (a • x + b • y) ≤ a * s.r x + b * s.r y
  euler {x y} : x ∈ K → y ∈ K → s.r x + 2*s.b x y ≤ s.r (x+y)

/-- Basic relation between a state and its refinements. -/
structure Refines (K : Set V) (s t : State V) : Prop where
  e_eq : s.e = t.e
  w_le X : s.w X ≤ t.w X
  g_le X : s.g X X ≤ t.g X X
  h_le {x y} : x ∈ K → y ∈ K → s.h x y ≤ t.h x y

/-- A system with optimizer gradings. -/
structure Graded (K : Set V) (S : Set (State V)) : Prop where
  legal {s} : s ∈ S → Legal K s
  refine {s} {x} {ε : ℝ} : s ∈ S → x ∈ interior K → 0 < ε →
    ∃ t ∈ S, Refines K s t ∧ t.w x ≤ s.w x + ε ∧ t.r x ≤ ε

/-- Local energy jet attained from a state by refinement in the closure. -/
structure Jet (K : Set V) (s : State V) (x : V) (t : State V) : Prop extends Refines K s t where
  touch : t.g x x = s.w x
  exact : t.r x = 0
  localGap : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, t.r y ≤ ε * ‖y-x‖^2

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
