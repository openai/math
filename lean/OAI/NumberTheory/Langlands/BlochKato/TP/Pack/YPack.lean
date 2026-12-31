module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Act

/-!
# Packing via cap interpolation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable {ι κ : Type}

/-- Context for a packing problem.
Left target `L` at final budget `v`. Per piece i, inputs at
a "middle" shape and budget `F i, u i`. Matching tested by
a family of right shapes (e.g. decrementing a pin), potentially
in enlarged budgets. -/
structure Pack (B : Budget R U) (ι κ : Type) where
  L : Shape B ℝ
  v : U
  F : ι → Shape B ℝ
  u : ι → U
  T : ι → κ → Shape B ℝ
  D : ι → κ → Set U

namespace Pack

variable (P : Pack B ι κ)

/-- Homogeneous packets matching zero, allowing right loss δ. -/
def strip (I : Band) (δ : ℝ) : Set R :=
  {x | x ∈ P.L.cone I P.v 1 ∧
    ∀ i n, ∃ a ∈ P.D i n, x ∈ (P.T i n).cone I a (1 - δ)}

/-- Interpolation hypothesis. -/
def Interpolates (b : ℝ) : Prop :=
  ∀ I ≤ Band.unit, I.Pos → ∀ x : ι → R, (∀ i, x i ∈ (P.F i).cone I (P.u i) 1) →
    ∃ y ∈ P.L.cone I P.v 1, (∀ i, y ∈ (P.F i).cone I (P.u i) 1) ∧
      ∀ i n, ∃ a ∈ P.D i n, x i - y ∈ (P.T i n).cone I a (1 - b)

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

structure Regular : Prop where
  left : P.L.Regular
  mid (i) : (P.F i).Regular
  test (i n) : (P.T i n).Regular
  directed (i n) : DirectedOn (· ≤ ·) (P.D i n)
  reaches (i n) : ∃ a ∈ P.D i n, P.u i ≤ a

/-- Width bound on the strip, normalized by log band ratio. -/
structure Width (E : Point) [Module E.R R] (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  bound (I : Band) (hu : I ≤ Band.unit) (hi : I.Pos) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    E.h (P.strip I δ) ({0} : Set R) ≤ ENNReal.ofReal (δ * w * I.mass 0)

structure Target (y : Pulse B (J M)) : Prop where
  left : y ∈ P.L.pulse (J M) P.v 1
  mid (i) : y ∈ (P.F i).pulse (J M) (P.u i) 1

variable [Algebra K0 R] [Quartic] [Package]

/-- Match on right by small-radius inputs on each piece.
The budget of the input must fit in the middle sensor. -/
def Reads (r : ℝ) (y : Pulse B (J M)) : Prop :=
  ∀ i, ∃ a ≤ P.u i, B.ear a ≤ (P.F i).sensor (P.u i) 1 ∧
    ∃ x, B.Gauge a r x ∧
      ∀ n, ∃ d ∈ P.D i n, y - x ∈ (P.T i n).pulse (J M) d (1 - (r / M) ^ 2)

/-- Alternative direct hypothesis: each piece supplies its own cap. -/
def Capped (b : ℝ) (y : Pulse B (J M)) : Prop :=
  ∃ ℓ, Color.of B.quiet ℓ = y ∧
    ∀ i, ∃ q, Caps q (J.tor M _ ℓ) ∧
      In ((P.F i).sensor (P.u i) 1).toAddSubgroup q ∧
      ∀ n, ∃ d ∈ P.D i n, In ((P.T i n).route d 0 (10 * b)) q

end Pack

/-- API theorem for cap packing. -/
def Pack.Statement : Prop :=
  ∀ {R U : Type} [CommRing R] [Algebra K0 R]
    [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
    {B : Budget R U} [B.Scalar]
    [Quartic] [Package]
    (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [SMulCommClass K0 E.R R]
    [B.FiniteLength E]
    [Label.Stage E B.Trunc] [Color.Safe E B.quiet]
    {ι κ : Type} (P : Pack B ι κ) {w : ℝ},
    P.Regular → P.Width E w →
    ∀ {M : ℕ} [NeZero M] {H r : ℝ}, 1 < H → 0 < r →
    P.Interpolates ((r / M) ^ 2) →
    ∀ {y : Pulse B (J M)}, P.Target y → (P.Reads r y ∨ P.Capped ((r / M) ^ 2) y) →
    E.Force (32 * w / H) (fun m => B.Gauge P.v (100 * H * r) (m • y))

end OAI.NumberTheory.Langlands.BlochKato.TP
