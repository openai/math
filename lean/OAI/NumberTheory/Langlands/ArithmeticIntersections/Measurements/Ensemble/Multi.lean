module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ExtendedTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RectangleSave

/-!
# Box patterns with several rows

After `measurements:W:box`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Finite ι] [Finite X]

/-- A full integral box. Each coordinate interval has length p^m * B. -/
structure Pack (p : ℕ) [Fact p.Prime] (ι X : Type) where
  m : ℕ
  B : ι → ℕ
  pos (i) : 0 < B i
  y : X → ι → ℤ
  boxed (i) : ∃ c : ℤ, ∀ x, y x i ∈ Set.Ico c (c + ((p^m * B i : ℕ) : ℤ))
  inj : Function.Injective y
  card : Nat.card X = ∏ᶠ i, p^m * B i
  u : Plane
  a : ℝ
  hu : u ≠ 0
  ha : 0 < a

variable (b : Pack p ι X)

namespace Pack

def η := ∑ᶠ i, Real.log (b.B i) / Real.log p
def shell := slab b.u b.a (p*b.a)
def μ := (Λ Plane).restrict b.shell

/-- Complete ξ^m test on one coordinate, using as ξ the branch of ℚ. -/
def basic (i : ι) : Reading p ι :=
  branch (algebraMap ℚ (Cp p)) b.m (Pi.single i 1)

def mat : (X → AinfC p) →ₗ[AinfC p] (ι → AinfC p) :=
  combine p (fun x i => b.y x i)

end Pack

/-- A row on box coordinates, tested from `time` at extended depth `f`. -/
structure Line (p : ℕ) [Fact p.Prime] (ι : Type) where
  read : Reading p ι
  time : ℝ
  f : Plane → ℝ≥0∞

structure Pattern (p : ℕ) [Fact p.Prime] (ι : Type) where
  sites : Finset Plane
  rows : Finset (Line p ι)

def axis (t : ℝ) : Plane := ⟨0,t⟩

def g (sites : Finset Plane) (t : ℝ) (q : Plane) : ℝ :=
  suppFun sites q - t*q.im

/-- Readings subsumed (algebraically) by complete tests. -/
def Allowed (r : Reading p ι) : Prop :=
  r.Valid ∧ ∀ d, balls b.basic (fun _ => d) ≤ r.ball d

structure Admissible (s : Finset Plane) (l : Line p ι) : Prop where
  allowed : Allowed b l.read
  site : axis l.time ∈ s
  lsc : LowerSemicontinuous l.f
  finite : (∫⁻ q, l.f q ∂b.μ) < ∞
  off : ∀ᵐ q ∂Λ Plane, q ∉ b.shell → l.f q ≤ ENNReal.ofReal (g s l.time q)

def Line.d (l : Line p ι) (t : ℝ) (q : Plane) : ℝ :=
  (l.f q).toReal + (l.time - t)*q.im

namespace Pattern

open ArithmeticGeometry.Langlands

variable (P : Pattern p ι) (t : ℝ)

instance : LE (Pattern p ι) := ⟨fun P Q => P.sites ⊆ Q.sites ∧ P.rows ⊆ Q.rows⟩

structure Valid : Prop where
  center : axis t ∈ P.sites
  rows : ∀ l ∈ P.rows, Admissible b P.sites l

abbrev Index := ι ⊕ P.rows

def read : P.Index → Reading p ι :=
  Sum.elim b.basic (fun l => l.1.read)
def levels (q : Plane) : P.Index → ℝ :=
  Sum.elim (fun _ => g P.sites t q) (fun l => l.1.d t q)

def joint (q : Plane) := balls (P.read b) (P.levels t q)

def L (q : Plane) := (boxOut p ⊤ (P.joint b t q)).toReal

/-- Price formula at the chosen vertical origin. Levels at infinite-depth frequencies
can be ignored (a null set). Negative levels give trivial conditions. -/
def bill := ∫ q, b.η * g P.sites t q + P.L b t q ∂b.μ

end Pattern

variable {N : Type} [Nontrivial N] (c : LocalScene p N) (a : Apt N)

def recs (s : Finset Plane) : State c.D.data X :=
  ⨆ v ∈ s, c.D.record (a.site v) id

variable [VerticalSystem]

def Line.test (l : Line p ι) : State c.D.data X :=
  c.etest a l.time (l.read.comap b.mat) l.f

def Pattern.state (P : Pattern p ι) : State c.D.data X :=
  recs c a P.sites ⊔ ⨆ l ∈ P.rows, l.test b c a

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
