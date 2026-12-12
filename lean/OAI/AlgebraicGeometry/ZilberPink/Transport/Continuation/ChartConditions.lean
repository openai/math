module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Presentation
public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.Continuation
public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Statement

/-!
ChartConditions for checkpoint and bridges.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

abbrev Level (L : TensorBand) (n : ℕ) := GL L.n (DigitRing n)
abbrev ReturnEstimates (L : TensorBand) := Level L 1
abbrev High (L : TensorBand) := Level L (L.R.len+1)

abbrev Move := ℂ →+* ℂ

variable {O : VariationTuple} {E : IntermediateField ℚ ℂ}

def field (φ : Move) : E →+* ℂ := φ.comp (algebraMap E ℂ)

def Pays [FiniteDimensional ℚ E]
    (L : TensorBand) (p : Pool) {P : Plane E} (u : Port P) : Prop :=
  Nat.card (High L) ∣ p.e.val ∧
  ∃ r a, u.Shelter (Port.inclusion E) r ∧ Port.AdelicReserve p.e p.w a ∧
    ∀ v, r v + Port.overhead (Nat.card (ReturnEstimates L)) (Nat.card (High L)) v ≤ a v

structure PlaneChart (O : VariationTuple) (E : IntermediateField ℚ ℂ) where
  P : Plane E
  map (j) : (O.U j).A →+* P.A
  rear : Port P
  fore : Port P

structure At (φ : Move) (s w : ℂ) {P : Plane E} (x : P.A →+* ℂ) : Prop where
  field (a) : x (P.k a) = field φ a
  s_value : x P.s = s
  w_value : x P.w = w

def holes (P : Plane E) (σ : E →+* ℂ) (s : ℂ) : Set ℂ :=
  {w | P.value σ s w = 0}

/-- Enough room on trunk side to interpolate the straight arc with the bridge point,
using line parameter h. cpZ excludes final coordinate w. -/
def sweep (O : VariationTuple) (φ : Move) (s h : ℂ) (j : O.J) (i : (O.t j).ι) : ℂ :=
  (1-h)*(φ ((O.a j).b i) + s * φ ((O.a j).slope i)) + h * ((O.G j).center (some i) : ℂ)

abbrev valid (Φ : Set Move) (φ : Move) : Prop := φ = .id _ ∨ φ ∈ Φ

structure CostBounded [FiniteDimensional ℚ E]
    (L : TensorBand) (p : Pool) (D : ℕ) (m : PlaneChart O E) : Prop where
  rear : m.rear.endpt = false
  fore : m.fore.endpt = true
  rear_paid : Pays L p m.rear
  fore_paid : Pays L p m.fore
  anchor : LocalStep.Anchor m.P
  size (σ s) :
    (holes m.P σ s).Finite ∧ 2 ≤ (holes m.P σ s).ncard ∧ (holes m.P σ s).ncard ≤ D

structure DiscCover (Φ : Set Move) (m : PlaneChart O E) (x y : O.Mark) : Prop where
  rear : m.rear.cusp = false
  disk {φ} : valid Φ φ → ∀ s w : ℂ, ‖w‖ < 16 → m.P.value (field φ) s w ≠ 0
  route {φ s w} {z : m.P.A →+* ℂ} : valid Φ φ → At φ s w z →
    ∀ j, (∀ a : (O.t j).E, z (m.map j (algebraMap _ _ a)) = a) ∧
      ∀ i, z (m.map j ((O.B j).open.X i)) =
        (O.B j).z (x j) i + w * ((O.B j).z (y j) i - (O.B j).z (x j) i)

structure Bridge (Φ : Set Move) (m : PlaneChart O E) (rs rw : ℝ) : Prop where
  rear : m.rear.cusp
  room {φ} : φ ∈ Φ → ∀ {s h w : ℂ}, ‖s‖ ≤ rs → ‖h‖ ≤ rw → ‖w‖ ≤ rw →
    ∀ j, splice (sweep O φ s h j) w ∈ (O.B j).good
  inside {φ} : φ ∈ Φ → ∀ {s w : ℂ}, ‖s‖ ≤ rs → ‖w‖ ≤ rw →
    m.rear.A.value (field φ) s w ≠ 0 ∧
    m.P.value (field φ) s (1+w) ≠ 0
  roof (j) : ∃ r : (O.B j).A →+* m.rear.A.A,
    r ((O.B j).X none) = m.rear.A.w ∧
    (∀ t, m.rear.i (r t) = m.map j ((O.B j).loc.ψ t)) ∧
    ∀ {φ}, valid Φ φ → ∀ {s w z}, At φ s w z →
      (∀ a : (O.t j).E, z (r (algebraMap _ _ a)) = a) ∧
      ∀ i, z (r ((O.B j).X (some i))) = sweep O φ s w j i

structure Networks (O : VariationTuple) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (L : TensorBand) (p : Pool) (Φ : Set Move) (d D : ℕ) (rs rw : ℝ) : Prop where
  fixed {φ} : φ ∈ Φ → ∀ x, O.Cheap x d → O.Along φ x x
  bridge : ∃ m : PlaneChart O E, CostBounded L p D m ∧ Bridge Φ m rs rw
  shuttle {x y} : O.Cheap x d → O.Cheap y d → O.Step x y →
    ∃ m : PlaneChart O E, CostBounded L p D m ∧ DiscCover Φ m x y

def moves {I : Type} (F : HodgeBounds.Leaf I) : Set Move :=
  {φ | ∃ (i : I) (t : HodgeBounds.Pick F i), t.aut.toRingHom = φ}

def Provision (O : VariationTuple) {I : Type} (F : HodgeBounds.Leaf I) (L : TensorBand)
    (d c : ℕ) (k C b₀ b₁ X : ℝ) (p : Pool) (D N : ℕ) : Prop :=
  p.tax = c ∧
  Networks O F.D L p (moves F) d D (exp (-(k^b₀))) (exp (-k/4)) ∧
  p.Charged 0 X N ∧
  ∀ φ ∈ moves F, ∀ β ∈ Set.Icc b₀ b₁, p.Aired (Port.restrictQ φ) (GridEstimates.pitch k C β)

open Nonstandard

def ChartConditions : Prop :=
  ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {R : ★ Region}, Protocol.Fit S R →
    ∀ {n : ★ Groups.FI} {O : ★ VariationTuple} {V : ★(TensorPresentation O n.α)} {d c : ★ ℕ},
      S.ParameterField O → Standard d → ☆(V.CenteredVariation d) → Standard c →
      ∃ (p : ★ Pool) (D N : ★ ℕ), Standard D ∧ Standard N ∧
        ☆(Provision O ⬡(S.L) ⟨n,R⟩ d c ⬡(S.k) ⬡(S.C) ⬡(S.b₀) ⬡(S.b₁) ⬡(S.X) p D N)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
