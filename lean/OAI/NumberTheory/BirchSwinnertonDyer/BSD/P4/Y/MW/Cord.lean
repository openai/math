module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Key
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl

/-!
# The theta string
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common Filter

instance : curve.space.IsCurve := EC.isCurve _

scoped instance (K : Type) [Field K] [Algebra ℚ K] {F : Type} [CommRing F]
    (f : K →+* F) : AddCommGroup ((E K).space.pt f) := (E K).group f

instance (K : Type) [Field K] [Algebra ℚ K] : (E K).space.IsCurve := EC.isCurve _

abbrev Cp (p : Nat.Primes) := PadicComplex p

/-- The fields used for metrics on T and local analytic estimates. -/
class inductive Venue : (K : Type) → [NontriviallyNormedField K] → Prop
  | arch : Venue ℂ
  | padic (p : Nat.Primes) : Venue (Cp p)

attribute [instance] Venue.arch Venue.padic

section

variable {K : Type} [NontriviallyNormedField K] [v : Venue K]

scoped instance (priority := low) : CharZero K := by cases v <;> infer_instance
scoped instance (priority := low) : IsAlgClosed K := by cases v <;> infer_instance
scoped instance (priority := low) : CompleteSpace K := by cases v <;> infer_instance

end

open CategoryTheory

abbrev mult₀ (m : ℕ) : curve.space ⟶ curve.space :=
  (m • 𝟙 curve.toGS).space

/-- The fixed line data. We use a class to choose this data once and for all,
and hide the choice throughout. -/
class Cord where
  line : LineBundle curve.space
  sigma : line.Section
  theta : (line^1).Section
  tau : (line^2).Section
  zoom (m : ℕ) : ((line^1).pull (mult₀ m)).Iso (line^(m^2))
  fee {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]
    {n : ℕ} : ((line.bc (algebraMap ℚ K))^n).Section → T K → ℝ

/-- The rational rest used as a common zero of sigma and tau. -/
def rest (K : Type) [Field K] [Algebra ℚ K] : T K :=
  curve.map (algebraMap ℚ K) rfl exists_point.choose

lemma lift_rest {K F : Type} [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F] (e : K →+* F) :
    liftT e (rest K) = rest F := by
  rw [liftT, rest, rest]
  erw [GS.map_map]
  exact curve.map_congr (Subsingleton.elim ..) _

variable [Cord]

section

variable (K : Type) [Field K] [Algebra ℚ K]

@[instance_reducible] def L : LineBundle (E K).space :=
  Cord.line.bc (algebraMap ℚ K)

abbrev V (n : ℕ) := ((L K)^n).Section

def σ : (L K).Section := Cord.sigma.bc _

def θ : V K 1 := Cord.theta.bc _

def τ : V K 2 := Cord.tau.bc _

abbrev mult (m : ℕ) : (E K).space ⟶ (E K).space :=
  (m • 𝟙 (E K).toGS).space

def zoomIso (m : ℕ) : (((L K)^1).pull (mult K m)).Iso ((L K)^(m^2)) :=
  (Cord.zoom m).bc _

variable {K}

def zoom (m : ℕ) (s : V K 1) : V K (m^2) :=
  (zoomIso K m).sections (s.pull _)

abbrev Shift (n : ℕ) (x : T K) :=
  (((L K)^n).pull ((E K).translate x)).Iso ((L K)^n)

def Shift.raise {n : ℕ} {x : T K} (u : Shift n x) (S : ℕ) : Shift (n*S) x :=
  let p := LineBundle.Iso.powMul (L K) n S
  (p.symm.pull _).trans ((u.pow S).trans p)

/-- Transport by a line isomorphism over translation. -/
def shift {n : ℕ} {x : T K} (e : Shift n x) (s : V K n) : V K n :=
  e.sections (s.pull _)

end

section

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]

def sz {n : ℕ} (s : V K n) (x : T K) : ℝ := Cord.fee s x

def Bnd {n : ℕ} (s : V K n) (C : ℝ) : Prop := ∀ x, sz s x ≤ C

def g (x : T K) : ℝ := sz (θ K) x

def stamp (x : T K) : ℝ := sz ((σ K).pow 1) x

def Same {n : ℕ} {x : T K} (e : Shift n x) : Prop :=
  ∀ (s : V K n) (y : T K), sz (shift e s) y = sz s (y+x)

/-- Uniform, loose bounds on all three seed sections. -/
structure Cap (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] (b : ℝ) : Prop where
  one_le : 1 ≤ b
  high (x : T K) : g x ≤ b
  stamp_le (x : T K) : stamp x ≤ b
  tau : Bnd (τ K) b
  low (x : T K) : b⁻¹ ≤ max (g x) (stamp x)

/-- Compatibility with field norms, in each frame of the line. -/
def Receipts (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] : Prop :=
  ∀ u : (L K).Total (algebraMap K K), ∃ r : ℝ, 0 < r ∧
    ∀ {n} (s : V K n), sz s u.point = ‖u.read s‖ * r ^ n

end

/-- Archimedean entire frames; we record just a norm identity. -/
def Entire (c : ℝ) : Prop :=
  ∀ {n} (s : V ℂ n) (x : T ℂ), ∃ f : ℂ → ℂ,
    (∀ z, AnalyticAt ℂ f z) ∧
    ∀ z, sz s (x + expC z) = ‖f z‖ * Real.exp (-(c * n * ‖z‖^2))

/-- Shear, at fixed powers. Algebraic shear isomorphism followed
by contraction in the second variable against an entire frame. -/
def Shear (c : ℝ) : Prop :=
  ∀ (a b p : ℕ), a = p * b →
    ∀ t : V ℂ b,
    ∃ F : ℂ → V ℂ a →ₗ[ℂ] V ℂ (a+b),
      (∀ (s : V ℂ a) (l : V ℂ (a+b) →ₗ[ℂ] ℂ) z, AnalyticAt ℂ (fun w => l (F w s)) z) ∧
      ∀ z s y, sz (F z s) y = sz s (y - expC z) * sz t (y + p • expC z) *
        Real.exp (c * (a+p^2 * b : ℕ) * ‖z‖^2)

/-- Algebraic input over algebraically closed fields. -/
structure Rigged (K : Type) [Field K] [Algebra ℚ K] : Prop where
  degree : (L K).degree = 2
  theta : (θ K).order (0 : T K) = 2
  tau : (τ K).order (0 : T K) = 1
  rest_sigma : (σ K).app (rest K) = 0
  rest_tau : (τ K).app (rest K) = 0
  safe (x : T K) (hx : IsOfFinAddOrder x) : (σ K).app x ≠ 0
  shift {n : ℕ} {x : T K} :
    (2*n) • x = 0 → Nonempty (Shift n x)

structure Tight (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] : Prop where
  receipt : Receipts K
  one : stamp (0 : T K) = 1
  bounded {n} (s : V K n) : ∃ C, Bnd s C
  zoom (m : ℕ) (s : V K 1) (x : T K) : sz (zoom m s) x = sz s (m • x)
  shift {n : ℕ} {x : T K} :
    (2*n) • x = 0 → ∃ e : Shift n x, Same e
  cap : ∃ b, Cap K b

structure Tuned : Prop where
  rig (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K] : Rigged K
  tight (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K] : Tight K
  good : ∀ᶠ p in cofinite, Cap (Cp p) 1
  even (x : T ℂ) : stamp (-x) = stamp x
  sound : ∃ c, Entire c ∧ Shear c
  /-- A shift over Ω compatible after any powering and embedding
  with a local isometric shift. -/
  beamed {x : T Ω} {n : ℕ} : (2*n) • x = 0 →
    ∃ u : Shift n x, ∀ (K : Type) [NontriviallyNormedField K] [Venue K] (e : Ω →+* K),
      let _ := (e.comp (algebraMap ℚ Ω)).toAlgebra
      ∀ S : ℕ, ∃ v : Shift (n*S) (liftT e x), Same v ∧
        ∀ s, (shift (u.raise S) s).bc e = shift v (s.bc e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
