module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot

/-!
# The rim and the mesh test

The intrinsic finite lattice congruence test in a Gear.
A rim knows only wire envelopes, their rises (totalized),
distinguished lattice envelopes, and the balls.
The predicate is existential (with conjunctions over stamp pairs).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
/-- Wire data used in the mesh predicate. -/
structure Rim (E : Point) where
  wire : (ℕ →₀ Pole K) → Type
  [add : ∀ d, AddCommGroup (wire d)]
  [modu : ∀ d, Module E.R (wire d)]
  rise (d v) : wire d →ₗ[E.R] wire v
  L (d) : Submodule E.R (wire d)
  ball (d) : ℝ → Set (wire d)

attribute [instance] Rim.add Rim.modu

namespace Rim

variable {E : Point} (R : Rim K E) {J : Type} [Fintype J]
  (s : Signal K) (m q : ℕ)
  (c : Light.Comb K) (σ : J → J → c.I → ℤ)

/-- The discrepancy is paid modulo m and two lower rectangles. -/
def Payroll (v d e : ℕ →₀ Pole K) (z : R.wire v) : Prop :=
  ∃ t ∈ R.L v, ∃ x ∈ R.L d, ∃ y ∈ R.L e,
    z = R.rise d v x + R.rise e v y + m • t

/-- Congruence on all stamp pairs under consideration. -/
def Lands (tests : Pole K → Pole K → Prop) (z : R.wire s.v) : Prop :=
  ∀ p p', tests p p' →
    R.Payroll m s.v (s.v - Finsupp.single s.x p) (s.v - Finsupp.single s.y p') z

/-- One coefficient of the transport, y-side. -/
def Tooth (i j : J) (b : R.wire s.b) (z : R.wire s.v) : Prop :=
  z ∈ R.L s.v ∧
    ∀ t : c.I, R.Lands s m (Reads (c.F t)) (z - σ i j t • R.rise s.b s.v b)

/-- The incidence at one output, with specified error. -/
def Fastens (i : J) (a : R.wire s.a) (b : J → R.wire s.b) (error : R.wire s.v) : Prop :=
  ∃ z : J → R.wire s.v, (∀ j, R.Tooth s m c σ i j (b j) (z j)) ∧
    ∃ u ∈ R.L s.g, ∃ w ∈ R.L s.w, R.Lands s m s.e.Grip
      (q • R.rise s.a s.v a - (∑ j, z j) - R.rise s.g s.v u - R.rise s.w s.v w - error)

/-- The incidence, all components, allowing a bounded lattice error. -/
def Linked (radius : ℝ) (a : J → R.wire s.a) (b : J → R.wire s.b) : Prop :=
  ∀ i : J, ∃ error ∈ R.L s.v, error ∈ R.ball s.v radius ∧
    R.Fastens s m q c σ i (a i) b error

/-- Lattice rounds after amplification. -/
def Fits (amp : ℕ) (tol : ℝ) {d} (x a : J → R.wire d) : Prop :=
  ∀ j, a j ∈ R.L d ∧ amp • x j - a j ∈ R.ball d tol

/-- Mesh condition at this step. -/
def Mesh (amp : ℕ) (tol radius : ℝ) :
    Set ((J → R.wire s.a) × (J → R.wire s.b)) :=
  {p | ∃ a b, R.Fits amp tol p.1 a ∧ R.Fits amp tol p.2 b ∧
    R.Linked s m q c σ radius a b}

end Rim

variable {D : Cadre K}
  (P : ∀ u, ProLattice D.E (D.tower u).Full) (T : TanShift D.E)

def rim : Rim K T.target where
  wire d := (P d).Fiber T
  rise d v := (P d).map (P v) T (D.boost .elliptic d v)
  L d := ((P d).lat T).range
  ball d := (P d).disk T

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
