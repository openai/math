module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Topology.Covering.Basic

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

open Matrix Topology Filter Polynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.Spec

/-- Raw data in Betti coordinates over a cover Y of a punctured plane.
`P` computes values of a basis of a split bundle over the affine line;
`P∞` comes from its basis at infinity.
We only work in a single fiber (no parameters). -/
structure FiberVariation (n Y : Type) [DecidableEq n] [Fintype n] where
  z : Y → ℂ
  nz : ∀ y, z y ≠ 0
  w : ℤ
  P : Y → GL n ℂ
  δ : n → ℤ
  B : Pairing n
  F : Y → Filtration n

namespace FiberVariation
variable {n Y : Type} [DecidableEq n] [Fintype n] (C : FiberVariation n Y)

def atInfinity (y : Y) : GL n ℂ :=
  C.P y * gradeUnit C.δ (.mk0 _ (C.nz y))

def change (x y : Y) : GL n ℂ := C.P y * (C.P x)⁻¹

/-- Multivalued for Betti change of frame. -/
def Agrees (a : Y → n → ℂ) : Prop :=
  ∀ x y, C.z x = C.z y → a y = (C.change x y).val *ᵥ a x

/-- Local filter near finite c. -/
def near (c : ℂ) : Filter Y := comap C.z (𝓝 c)

/-- Local filter near infinity. -/
def far : Filter Y := comap C.z (cocompact ℂ)

/-- Bounded in P-basis near each finite puncture. -/
def Bounded (a : Y → n → ℂ) : Prop :=
  ∀ c ∉ Set.range C.z, ∃ K : ℝ, ∀ᶠ y in C.near c, ‖(C.P y)⁻¹.val *ᵥ a y‖ ≤ K

/-- Polynomial growth near infinity, in P-basis. -/
def Moderate (a : Y → n → ℂ) : Prop :=
  ∃ k : ℕ, ∃ K : ℝ, ∀ᶠ y in C.far, ‖(C.P y)⁻¹.val *ᵥ a y‖ ≤ K * ‖C.z y‖ ^ k

variable [TopologicalSpace Y]

/-- Local chart condition, allowing a simple formulation of derivatives. -/
def Branch (q : Y → ℂ) (y : ℂ → Y) (t : ℂ) : Prop :=
  ContinuousAt y t ∧ (q ∘ y) =ᶠ[𝓝 t] id

/-- Matrix connection dP=PA dt/t, around t=0. -/
def LogAt (q : Y → ℂ) (P : Y → GL n ℂ) (R : Matrix n n ℂ) : Prop :=
  ∃ A : ℂ → Matrix n n ℂ, (∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) ∧
    A 0 = R ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ y, Branch q y t →
      HasDerivAt (fun s => (P (y s)).val) (t⁻¹ • ((P (y t)).val * A t)) t

/-- Clean exponents. -/
def Band (R : Matrix n n ℂ) : Prop :=
  ∀ z ∈ spectrum ℂ R, z.im = 0 ∧ 0 < z.re ∧ z.re < 1

structure Good : Prop where
  cover : IsCoveringMapOn C.z (Set.range C.z)
  finite : (Set.range C.z)ᶜ.Finite
  hol {y t} : Branch C.z y t → DifferentiableAt ℂ (fun s => (C.P (y s)).val) t
  integral (x y) : C.z x = C.z y →
    ∃ M : Matrix n n ℤ, (C.change x y).val = M.map (Int.castRingHom ℂ)
  isom (x y) : C.z x = C.z y → C.B.Isom (C.change x y).val
  sign : C.B.Qᵀ = ((-1 : ℂ)^C.w) • C.B.Q
  flag (x y) : C.z x = C.z y → C.F y = push (C.change x y).val (C.F x)
  horizontal {y t} : Branch C.z y t → OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (C.F ∘ y) t
  anti (y) : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal C.B C.w (C.F y)
  log (c) : c ∉ Set.range C.z → ∃ R, LogAt (fun y => C.z y - c) C.P R ∧
    (Band R ∨ IsNilpotent (R - 1))
  infinity : LogAt (fun y => (C.z y)⁻¹) C.atInfinity ((2⁻¹:ℂ) • 1)

def Clean : Prop :=
  ∀ c ∉ Set.range C.z, ∃ R, LogAt (fun y => C.z y - c) C.P R ∧ Band R

/-- A holomorphic differential and a pole-part primitive. -/
structure Wave (C : FiberVariation n Y) where
  a : Y → n → ℂ
  f : Y → n → ℂ
  df : Y → n → ℂ

namespace Wave
variable {C} (A : C.Wave)

structure Tuned : Prop where
  agrees : C.Agrees A.a
  agrees_f : C.Agrees A.f
  hol {y t} : Branch C.z y t → DifferentiableAt ℂ (A.a ∘ y) t
  derivative {y t} : Branch C.z y t → HasDerivAt (A.f ∘ y) (A.df (y t)) t
  moderate : C.Moderate A.f
  remainder : ∃ K : ℝ, ∀ᶠ y in C.far,
    ‖C.z y • (((C.atInfinity y)⁻¹).val *ᵥ (A.a y - A.df y))‖ ≤ K

/-- At worst logarithmic at finite punctures in the finite lattice. -/
def Logs : Prop :=
  ∀ c ∉ Set.range C.z, ∃ K : ℝ, ∀ᶠ y in C.near c,
    ‖(C.z y - c) • (((C.P y)⁻¹).val *ᵥ A.a y)‖ ≤ K

/-- A step condition on both differential and pole part. -/
def High (p : ℤ) : Prop :=
  ∀ y, A.a y ∈ C.F y (p - 1) ∧ A.f y ∈ C.F y p

structure Prim (γ : Y → n → ℂ) : Prop where
  agrees : C.Agrees γ
  derivative {y t} : Branch C.z y t → HasDerivAt (γ ∘ y) (A.a (y t)) t

def Exact : Prop := ∃ γ, A.Prim γ

/-- If classes represented by A and A' are conjugate,
A ← A' via dγ = A.a dz − conjugate A'.a dz. -/
def Conjugate (A' : C.Wave) : Prop :=
  ∃ γ : Y → n → ℂ, C.Agrees γ ∧
    ∀ y t, Branch C.z y t →
      DifferentiableAt ℝ (γ ∘ y) t ∧
      ∀ v, fderiv ℝ (γ ∘ y) t v =
        v • A.a (y t) - star (v • A'.a (y t))

/-- Bilinear current to take Res∞. -/
def differential (A' : C.Wave) (y : Y) : ℂ :=
  A.a y ⬝ᵥ C.B.Q *ᵥ A'.f y - A.f y ⬝ᵥ C.B.Q *ᵥ (A'.a y - A'.df y)

/-- Residue minus coefficient at z⁻¹; more generally modulo exact
holomorphic differentials in a neighborhood of infinity. -/
def Pair (A' : C.Wave) (r : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ∀ y, HasDerivAt g (A.differential A' y + r / C.z y) (C.z y)
end Wave

/-- Analytic strictness, comparison kernel, polarization criterion. -/
structure Laws : Prop where
  strict {A : C.Wave} {γ} {p : ℤ} :
    A.Tuned → A.High p → A.Prim γ → C.Bounded γ →
    ∀ y, γ y ∈ C.F y p
  kernel {A : C.Wave} {γ} :
    C.Clean → A.Tuned → A.Logs → A.Prim γ →
    ∃ x : n → ℂ[X], ∀ y, γ y = (C.P y).val *ᵥ fun i => (x i).eval (C.z y)
  signature {A A' : C.Wave} {r} :
    C.Clean → A.Tuned → A.Logs → A'.Tuned → A'.Logs →
    A.Conjugate A' → A'.Pair A r →
    r.im = 0 ∧ (∀ p : ℤ, A.High p → A'.High (C.w+1-p) → ¬ A.Exact →
      0 < (-1:ℝ)^p * r.re)
end FiberVariation

def Pos : Prop :=
  ∀ {n Y : Type} [DecidableEq n] [Fintype n] [TopologicalSpace Y] (C : FiberVariation n Y),
    C.Good → C.Laws
