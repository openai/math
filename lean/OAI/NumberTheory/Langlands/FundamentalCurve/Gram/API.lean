module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Signed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Measured Gram extraction API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram
open Filter Set MeasureTheory

/-!
## The measured Gram experiment (data API)
-/

section

open scoped Matrix

/-- Extension by zero off an injection. -/
def pad {I J A : Type} [Zero A] (e : I ↪ J) (x : I → A) : J → A :=
  Function.extend e x 0

theorem pad_apply {I J A : Type} [Zero A] (e : I ↪ J) (x : I → A) (i : I) :
    pad e x (e i) = x i :=
  e.injective.extend_apply _ _ _

theorem pad_zero {I J A : Type} [Zero A] (e : I ↪ J) (x : I → A) (j : J)
    (h : j ∉ Set.range e) :
    pad e x j = 0 :=
  Function.extend_apply' _ _ _ h

/-- The measured labels, their rules for reading a sublist, and scores at probes.
`fee p x` = score density at mark `x` when the probes are `p` (Paper 2,
alignment measured-basis lemma, first-column theta tests). -/
structure Data (A : Type) where
  W (I : Type) [Fintype I] [Nonempty I] : Type
  [ms : ∀ {I : Type} [Fintype I] [Nonempty I], MeasurableSpace (W I)]
  law (I : Type) [Fintype I] [Nonempty I] : Measure (W I)
  pull {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (e : I ↪ J) : W J → W I
  fee {I : Type} [Fintype I] [Nonempty I] (p : I → A) (x : I → ℤ) : W I → ℝ

attribute [instance] Data.ms

variable {A : Type}

/-- Gram value for integer mark. -/
def value {I : Type} [Fintype I] (M : Matrix I I ℝ) (x : I → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ (M *ᵥ fun i => (x i : ℝ))

variable {Z : Type} [AddCommGroup A] [Module ℝ A]

/-- Rowwise multiples of phases. -/
def Test (q : Z → A) {I : Type} (p : I → A) : Prop :=
  ∀ i, ∃ r : ℝ, ∃ z, p i = r • q z

/-- Word-local properties. Requirements are separate a.e. at each test;
quadraticity too can hold separately, i.e., in `L^0` sense. -/
structure Fees [One Z] (q : Z → A) (d : ℕ) (D : Data A)
    (I : Type) [Fintype I] [Nonempty I] : Prop where
  meas (p : I → A) (hp : Test q p) (x) : Measurable (D.fee p x)
  quadratic (x : I → ℤ) : ∃ Q : D.W I → QuadraticForm ℝ (I → A),
    ∀ p, Test q p → D.fee p x =ᵐ[D.law I] (fun w => Q w p)
  model (p : I → A) (hp : Test q p) :
    ∀ᵐ w ∂(D.law I), ∃ M : Matrix I I ℝ,
      M.PosSemidef ∧ M.rank ≤ d ∧ ∀ x, D.fee p x w = value M x
  vanishes (p : I → A) (hp : Test q p) (i : I) (hi : p i = 0) :
    letI := Classical.typeDecidableEq I
    D.fee p (Pi.single i 1) =ᵐ[D.law I] 0
  common (z : Z) (x : I → ℤ) :
    D.fee (fun _ => q z) x =ᵐ[D.law I] D.fee (fun _ => q 1) x

/-- Consistent array laws. No composition on pullbacks required. We only
need independent slices on disjoint subwords and extension by zeros. -/
structure Laws [One Z] (q : Z → A) (d : ℕ) (D : Data A) : Prop where
  prob (I : Type) [Fintype I] [Nonempty I] : IsProbabilityMeasure (D.law I)
  fees (I : Type) [Fintype I] [Nonempty I] : Fees q d D I
  mp {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (e : I ↪ J) : MeasurePreserving (D.pull e) (D.law J) (D.law I)
  pair {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]
    (e : I ↪ K) (f : J ↪ K) (h : Disjoint (range e) (range f)) :
    (D.law K).map (fun w => (D.pull e w, D.pull f w)) = (D.law I).prod (D.law J)
  pad_fee {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (e : I ↪ J) (p : I → A) (hp : Test q p) (x : I → ℤ) :
    D.fee (pad e p) (pad e x) =ᵐ[D.law J] D.fee p x ∘ D.pull e

end

/-!
## Gram inputs from signed moment comparison
-/

section

variable {A Z : Type}

/-- Labels for signed moments on each word; must combine additively at doubling. -/
abbrev Labels (D : Data A) :=
  ∀ (I : Type) [Fintype I] [Nonempty I], D.W I → Triple

def Adds {D : Data A} (g : Labels D) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I],
    g (I ⊕ I) =ᵐ[D.law (I ⊕ I)]
      (fun w => g I (D.pull (.inl) w) + g I (D.pull (.inr) w))

/-- Inputs from the array lemma (`fc:alignment:array` (2)-(3)). -/
structure Input [One Z] [AddCommGroup A] [Module ℝ A]
    (q : Z → A) (a β : ℝ) (d : ℕ) (D : Data A) (g T : Labels D) : Prop
    extends Laws q d D where
  dim : 4 * a = d
  inv : a * β = 1
  adds_g : Adds g
  adds_T : Adds T
  cal (I : Type) [Fintype I] [Nonempty I] :
    Calibrated (a * Fintype.card I) (D.law I) (g I) (T I)
  signed (I : Type) [Fintype I] [Nonempty I] (x : I → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1) :
    Signed (a * Fintype.card I) β (D.law I) (g I) (T I) (D.fee (fun _ => q 1) x)

end

/-!
## Measured Gram frames

Ratio convention `R12 : V₂ → V₁`; `Y12` measures marks of factor 1 in frame
of factor 2, varying linearly with phase matrix.
-/

section

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev BasisLabel (d : ℕ) (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  Fin d → A →L[ℝ] V d

abbrev OrthoGroup (d : ℕ) := V d ≃ₗᵢ[ℝ] V d

abbrev Pair (d : ℕ) := Fin d ⊕ Fin d

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

structure Frames (d : ℕ) [NeZero d] (D : Data A) where
  good : Set (D.W (Fin d))
  K : Set (BasisLabel d A)
  Y : D.W (Pair d) → BasisLabel d A
  R : D.W (Pair d) → OrthoGroup d

variable {d : ℕ}

/-- The integer combination of marks evaluated on a probe. -/
def combo (y : BasisLabel d A) (p : A) (x : Fin d → ℤ) : V d :=
  ∑ i, (x i : ℝ) • y i p

def here {I E : Type} [Zero E] (x : I → E) : I ⊕ I → E :=
  Sum.elim x 0

variable [NeZero d] {D : Data A} {Z : Type} [One Z]

/-- Pair label lies over the good event in each factor. -/
def Frames.OK (f : Frames d D) (w : D.W (Pair d)) : Prop :=
  D.pull .inl w ∈ f.good ∧ D.pull .inr w ∈ f.good

structure ValidFrames (q : Z → A) (f : Frames d D) : Prop where
  good : MeasurableSet f.good
  pos : 0 < D.law (Fin d) f.good
  meas_R : Measurable (fun w => (f.R w).toContinuousLinearEquiv.toContinuousLinearMap)
  meas_Y : Measurable f.Y
  compact : IsCompact f.K
  mem (w) : f.Y w ∈ f.K
  basis (y) (hy : y ∈ f.K) (z) : LinearIndependent ℝ (fun i => y i (q z))
  norm (y) (hy : y ∈ f.K) (z) (x) : ‖combo y (q z) x‖ = ‖combo y (q 1) x‖
  self (r : ℝ) (z : Z) (x : Fin d → ℤ) :
    ∀ᵐ w ∂(D.law (Pair d)), f.OK w →
      D.fee (here (fun _ => r • q z)) (here x) w = ‖combo (f.Y w) (r • q z) x‖ ^ 2 ∧
      D.fee (fun _ => r • q z) x (D.pull .inl w) = ‖combo (f.Y w) (r • q z) x‖ ^ 2
  cocycle :
    ∀ᵐ w ∂(D.law (Fin d ⊕ Pair d)), D.pull .inl w ∈ f.good → f.OK (D.pull .inr w) →
      f.R (D.pull (.sumMap (.refl _) .inl) w) * f.R (D.pull .inr w) =
        f.R (D.pull (.sumMap (.refl _) .inr) w)
  cross (r r' : ℝ) (z z' : Z) (x x' : Fin d → ℤ) :
    ∀ᵐ w ∂(D.law (Pair d ⊕ Pair d)), f.OK (D.pull .inl w) → f.OK (D.pull .inr w) →
      D.fee (Sum.elim (here (fun _ => r • q z)) (here (fun _ => r' • q z')))
          (Sum.elim (here x) (here x')) w =
        ‖combo (f.Y (D.pull .inl w)) (r • q z) x +
          f.R (D.pull (.sumMap .inr .inr) w) (combo (f.Y (D.pull .inr w)) (r' • q z') x')‖ ^ 2

end

/-!
## Measured Gram basis theorem, interface
-/

section

/-- Frame basis extraction (`fc:alignment:measured`, measured Gram part,
after consistency; frame transport rather than module classification).
-/
class FrameAPI : Prop where
  exists_frames {A Z : Type} [One Z]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {q : Z → A} {a β : ℝ} {d : ℕ} [NeZero d] {D : Data A}
    {g T : Labels D} (h : Input q a β d D g T) : ∃ f : Frames d D, ValidFrames q f

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
