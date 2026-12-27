module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Moorings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Missing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Fees
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Tag
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Ports.Treasury

set_option autoImplicit false
open Abelian Samples Laurent CategoryTheory

/-! ## Common calculation -/

/-- Index assembled from β (strict determinant) and weights w (local factors). -/
def index (β : ℚ) (w : Nat.Primes → ℚ) (S : Finset Nat.Primes) (p : Nat.Primes) : ℤ :=
  padicValRat p (β * ∏ q ∈ S, w q)

variable {I : Type}

/-- Strict and local index formulas at coefficient prime p.
Includes that z gives a rational strict Selmer basis. Locally use
standard coboundary columns for the acyclic normalization, with
additional fixed-lift columns u at p. -/
structure Pieces (a : Atlas) (V : Profile) (β : ℚ) (w : Nat.Primes → ℚ) (p : Nat.Primes)
    (z : I → Cochain V p G) (u : I → Cochain V p (localGal p)) : Prop where
  beta (m) : Beta a V p z m ↔ m = padicValRat p β
  here (m) : Fee V p (LocalCondition a V p p) (Sum.elim (cobAt a V p p) u) m ↔
    m = padicValRat p (w p)
  away (q) : q ≠ p → ∀ m, Fee V p (LocalCondition a V p q) (cobAt a V p q) m ↔
    m = padicValRat p (w q)

/-- The punctured arithmetic calculation, with inverse Euler factors δ.

Outside S, the local weight at p is cancelled by the crystalline
correction (determinant 1−φ), yielding the simple formula `index` for
the full Selmer index. Then `volume` evaluates the punctured volume.

Used with finite I indexing the columns (also the Lie basis). -/
structure Punctured (a : Atlas) (V : Profile) (β : ℚ) (w δ : Nat.Primes → ℚ)
    (z : ∀ p, I → Cochain V p G) (u : ∀ p, I → Cochain V p (localGal p))
    (P : ℝ) (admissible : Finset Nat.Primes → Prop) (target : Finset Nat.Primes → ℝ) :
    Prop where
  positive : 0 < P ∧ 0 < β ∧ ∀ p, 0 < w p ∧ 0 < δ p
  pieces (p) : Pieces a V β w p (z p) (u p)
  deRham (p) : Low a V p (Nat.card I)
  cancels {S} : admissible S → ∀ p ∉ S, CrisDet a V p (δ p) ∧ w p = δ p
  tally {S} : admissible S → ∀ p m,
    Tally a V p S (δ p) (z p) (u p) m ↔ m = index β w S p
  support (S) : (Function.support (index β w S)).Finite
  volume {S} : admissible S →
    P * ∏' p, (p.val : ℝ) ^ index β w S p = target S

/-! ## Bloch -/

/-- Product of strict exponents in multiplicative form. -/
def blochBeta {A : Points ℚ} (C : Arithmetic A) (m : ℕ) : ℚ :=
  realIndex A * Nat.card (Sha A C.C) /
    ((2 * (m : ℚ)) ^ A.rank * torsionOrder A.rational * torsionOrder C.dual.D)

/-- For a Bloch frame with arithmetic data, choose local exponential columns u
in its Lie basis, calibrated by Kummer. The global columns are the marks
in the frame. Use all puncture sets S including the bad primes. `a.j = j`
is required separately.

The volume obtained is exactly the arithmetic expression of `Pantry.MarkedLimit`.
-/
def Bloch (a : Atlas) {j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {V : Profile} {A Y : Points ℚ}
    {betti : Betti V j Y} {ι : torus ℚ (Fin A.rank) ⟶ Y} {π : Y ⟶ A} {C : Arithmetic A}
    (f : Frame C betti ι π) : Prop :=
  ∃ (w δ : Nat.Primes → ℚ), ∃ D u,
    IsEuler A D ∧
    (∀ p, (δ p : ℂ) = drop D p 0 * drop tateEuler p 0 ^ A.rank) ∧
    (∀ p v, q v = p.val → w p = C.Y.tamagawa v * δ p) ∧
    Punctured a V (blochBeta C f.m) w δ f.z u |f.per.det| A.GoodOutside
      (fun S => C.B * ‖gap D S 0‖ * ‖gap tateEuler S 0‖ ^ A.rank) ∧
    (∀ p i, ∃ B d, Libra.KummerTag betti a B (f.lie i) d (u p i))

/-- Acceptable multiplier: positive even, with the bounded lifting properties. -/
def Multiplier {A : Points ℚ} (D : Dual A) (Q : Fin A.rank → D.D) (m : ℕ) : Prop :=
  0 < m ∧ Even m ∧ ∃ E : Extension A (Fin A.rank),
    CompactLifts E.p ∧ ∀ i, E.Push (Pi.single i 1) (D.ext (m • Q i))

/-- The arithmetic calculations also with flexible extension choices:
given bases modulo torsion, all sufficiently divisible positive integers
are acceptable multipliers. For **every** acceptable multiplier, one has
a frame with the punctured volume formula.
-/
def Flexible (X : Machine) (P : Pantry X.M) (M : P.Moorings X) (a : Atlas) (A : Points ℚ) :
    Prop :=
  ∀ (D : Dual A) (Q : Fin A.rank → D.D) (R : Fin A.rank → A.rational),
    BasisModTorsion Q → BasisModTorsion R →
    (∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m → Multiplier D Q m) ∧
    ∀ m, Multiplier D Q m →
      ∃ (Y : Points ℚ) (y : P.valid Y)
        (ι : torus ℚ (Fin A.rank) ⟶ Y) (π : Y ⟶ A)
        (C : Arithmetic A) (f : Frame C (M.betti Y y) ι π),
        (∀ S, A.GoodOutside S → P.ready S Y y) ∧
        f.m = m ∧ C.Z.P = R ∧
        (∀ i, Extension.Same (D.ext (Q i)) (C.dual.ext (C.Z.Q i))) ∧
        Bloch a f

/-! ## Circle -/

def chi : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

def circleFactor (p : Nat.Primes) : ℚ :=
  1 - (ZMod.χ₄ p.val : ℚ) / p.val

/-- Use for V the circle profile, north = i. The global column
is the loop mark (so the period is 2π); the local column is
exponential with fixed-lift column −i/t.
The volume is exactly the arithmetic expression of `Rose`, also
the punctured value of χ's Dirichlet L-function. -/
def Circle (a : Atlas) (V : Profile) (north : AlgebraicClosure ℚ) : Prop :=
  chi.LFunction 1 = ↑(Real.pi / 4) ∧
  ∃ u,
    Punctured a V (1 / 8) circleFactor circleFactor
      (fun p (_ : Unit) => V.cob p 1) u
      (2 * Real.pi) (fun S => ⟨2, Nat.prime_two⟩ ∈ S)
      (fun S => Real.pi / 4 * ∏ p ∈ S, (1 - (ZMod.χ₄ p.val : ℝ) / p.val)) ∧
    (∀ p, ∃ B, ExpColumn a V B (fun _ => -B.ι (a.prolong p north) / B.t) (u p ()))

end BSDSpec.Ports.Treasury

namespace BSDSpec.Ports

open Abelian

/-- Two punctured volumes. -/
def Volumes (X : Machine) (P : Pantry X.M) (m : P.Moorings X) (C : Compass X.M) : Prop :=
  ∃ a : Samples.Atlas, a.j = X.M.j ∧ a.c = X.M.conjugation ∧
    (∀ (A : Points ℚ) (ha : A.IsAV),
      (∃ (F : Arithmetic A)
        (f : Treasury.Frame F (m.betti _ (P.bloch_valid A ha)) (m.incl A ha) (m.proj A ha)),
        torsionOrder F.dual.D ∣ f.m ∧ Treasury.Bloch a f) ∧
      Treasury.Flexible X P m a A) ∧
    Treasury.Circle a (X.M.repr C.circle.obj) C.north

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
