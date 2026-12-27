module
public import Mathlib.NumberTheory.Padics.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity
public import Mathlib.GroupTheory.Torsion


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Norm

open Abelian Conductor Polynomial CategoryTheory

def count (q : Nat.Primes) : ℕ :=
  1 + Nat.card {v : ZMod q.val × ZMod q.val //
    v.2^2 = v.1^3 - 4*v.1^2 - 32*v.1 - 16}

/-- The primes in the theorem, for n>1 a p-power. -/
def eligible (p : Nat.Primes) (n : ℕ) : Set Nat.Primes :=
  {q | 2*n ∣ q.val - 1 ∧ q.val ≠ 389 ∧ ¬ p.val ∣ count q}

variable (p : Nat.Primes)

abbrev R := Polynomial ℤ_[p]

def relation (n : ℕ) : R p := X^n - 1

def norm (n : ℕ) : R p := ∑ i ∈ Finset.range n, X^i

def image (Θ : Polynomial ℤ) : R p := Θ.map (Int.castRingHom _)

/-- Pullback to R of (f) in the group algebra. -/
def generated (n : ℕ) (f : R p) :=
  Ideal.span {relation p n} ⊔ Ideal.span {f}

section

variable {L : Type} [Field L] [NumberField L] (A : Points L) (C : Completions L)

abbrev ShaP : Type := AddCommGroup.primaryComponent (Sel A C ⊤) p.val

abbrev S := Sel A C (A.primary p.val)

abbrev Y := S p A C →+ AddCircle (1 : ℚ)

/-- Forgetting gives an isomorphism onto primary Sha. -/
def PresentsSha : Prop :=
  ∃ i : S p A C ≃+ ShaP p A C, Sel.MapsBase (𝟙 A) (fun x => (i x).val)

variable {A C}

/-- Presentation of Y by one generator with relations J.
Action: X on Y is dual to *inverse* shift on S. -/
structure Presentation (s : A ⟶ A) (J : Ideal (R p))
    (g : R p →+ Y p A C) : Prop where
  primary (x : S p A C) : ∃ k : ℕ, p.val ^ k • x = 0
  scalar (f x) (a : ℤ_[p]) (k : ℕ) : p.val ^ k • x = 0 →
    g (f * Polynomial.C a) x = (PadicInt.toZModPow k a).val • g f x
  shift : ∃ u : S p A C ≃+ S p A C, Sel.MapsBase s u ∧
    ∀ f x, g (f * X) (u x) = g f x
  onto : Function.Surjective g
  kernel (f) : g f = 0 ↔ f ∈ J

end

/-- e = gcd(n,2). -/
abbrev e (n : ℕ) := n.gcd 2

variable {q : Nat.Primes} {n : ℕ}

def inc (q : Nat.Primes) {m : ℕ} (d : m ∣ n) : K q m →ₐ[ℚ] K q n :=
  IntermediateField.inclusion (K_mono q d)

variable (E : Points ℚ)

def SamePoints (q : Nat.Primes) (n : ℕ) : Prop :=
  Function.Bijective (E.map _ (inc q (Nat.gcd_dvd_left n 2)).comp_algebraMap)

def Shapiro (q : Nat.Primes) (n : ℕ) : Prop :=
  let L := K q n
  let A := E.over L
  ∃ h : A.HasEv ℚ, ∀ C D,
    ∃! i : S p (E.resB L) C ≃+ S p A D, Sel.Maps _ (A.resEv ℚ h) i

open scoped Classical in
/-- The number b of steps with nonzero primitive value. -/
def steps (χ : Character q n) :=
  (n.divisors.filter (fun d => 1 < d ∧ ∃ z : ℂ,
    IsPrimitiveRoot z d ∧ χ.theta E z ≠ 0)).card

def Reads (χ : Character q n) (z : ℂ) (ι : ℂ →+* PadicAlgCl p) (f : R p) : Prop :=
  aeval (ι z) f = ι (χ.theta E z)

variable {E} {χ : Character q n}

def Diagram (H : Hub E χ.κ) (J : Ideal (R p)) : Prop :=
  ∀ C, ∃ i : S p H.A C →+ S p (E.resB (K q n)) C, Sel.MapsBase H.i i ∧
    ∃ g h, Presentation p (C := C) H.s J g ∧
      Presentation p (C := C) H.sa (J ⊔ Ideal.span {norm p n}) h ∧
      ∀ f x, g f (i x) = h f x

/-- Conclusion for the last-step kernel A'. -/
structure Primitive {m : ℕ} {d : m ∣ n} {H : Hub E χ.κ} (T : H.Apex (inc q d)) : Prop where
  av : T.A.IsAV
  presentation (z : ℂ) : IsPrimitiveRoot z n → ∀ ι f, Reads p E χ z ι f →
    ∀ C, ∃ g, Presentation p (C := C) T.sa
      (Ideal.span {cyclotomic n ℤ_[p]} ⊔ Ideal.span {f}) g
  vanishing (z : ℂ) : IsPrimitiveRoot z n → χ.theta E z = 0 →
    T.A.rank = n.totient ∧ ∀ C, Subsingleton (ShaP p T.A C)
  nonvanishing (z : ℂ) : IsPrimitiveRoot z n → χ.theta E z ≠ 0 →
    T.A.rank = 0 ∧ ∀ C, PresentsSha p T.A C

variable (E) in
/-- At degree e: Y is free of rank one over the group algebra. -/
def First (χ : Character q n) : Prop :=
  let L := K q (e n)
  Shapiro p E q (e n) ∧
  (E.over L).rank = e n ∧
  (∀ C, Subsingleton (ShaP p (E.over L) C)) ∧
  ∀ (H : Hub E (χ.lower (Nat.gcd_dvd_left n 2)).κ) C, ∃ g,
    Presentation p (C := C) H.s (Ideal.span {relation p (e n)}) g

/-- The tests and their consequences, for n > 2.
In `Result`, win is independent of n and χ. -/
structure Tests (P : BiLine E E) (y : E.rational)
    (H : Hub E χ.κ) (win : Prop) : Prop where
  test (d) : d ∣ n → e n < d → ∀ (z : ℂ), IsPrimitiveRoot z d →
    ∀ (ι : ℂ →+* PadicAlgCl p),
      win ↔ ‖ι (χ.theta E z)‖ ^ d.totient = (p.val : ℝ)⁻¹ ^ e n
  ideal (Θ) : χ.IsTheta E Θ →
    (win ↔ generated p n (image p Θ) = Ideal.span {relation p (e n)})
  points (C) : win ↔ SamePoints E q n ∧ Subsingleton (ShaP p (E.over (K q n)) C)
  contact (C b) : H.IsContact C P y y b → (win ↔ addOrderOf b = n / e n)

  diagram : win → Diagram p H (Ideal.span {relation p (e n)})
  rank : win → (E.over (K q n)).rank = e n ∧ H.A.rank = e n - 1
  generator : win → ∀ C, ∃ i : ZMod (n / e n) ≃+ ShaP p H.A C, H.IsTauClass y (i 1).val

structure Tables (P : BiLine E E) (y : E.rational)
    (H : Hub E χ.κ) (win : Prop) : Prop where
  -- Values
  sound : χ.Sound E
  integral : ∃ Θ, χ.IsTheta E Θ
  low (Θ) : χ.IsTheta E Θ → relation p (e n) ∣ image p Θ
  reads (Θ) : χ.IsTheta E Θ → ∀ z : ℂ, IsPrimitiveRoot z n →
    ∀ ι, Reads p E χ z ι (image p Θ)

  -- Relative
  divisor : n / p.val ∣ n
  kernel (d : n / p.val ∣ n) : Nonempty (H.Apex (inc q d)) ∧ Subsingleton (H.Apex (inc q d))
  primitive (d : n / p.val ∣ n) (T : H.Apex (inc q d)) : Primitive p T

  -- Absolute
  first : First p E χ
  diagram (Θ) : χ.IsTheta E Θ →
    (∃ C, Subsingleton (ShaP p (E.over (K q (n / p.val))) C)) →
    Diagram p H (generated p n (image p Θ))
  single : n = p.val * e n →
    ∀ z : ℂ, IsPrimitiveRoot z n → ∀ ι f, Reads p E χ z ι f →
      relation p (e n) ∣ f → Diagram p H (generated p n f)
  contact (C) : ∃! b, H.IsContact C P y y b
  order (C) : ∃ t : ShaP p H.A C, H.IsTauClass y t.val ∧ addOrderOf t = p.val ^ steps E χ
  trace (z : E.rational) : (∃ x, H.tr.app _ x = z) ↔ ∃ y, p.val ^ steps E χ • y = z

  tests : 2 < n → Tests p P y H win

variable (E)

@[instance_reducible]
def repeatFactor (I : Type) : Points ℚ where
  pt f := I → E.pt f
  map i h := AddMonoidHom.pi (fun j => (E.map i h).comp (Pi.evalAddMonoidHom _ j))

def Power (L : Type) [Field L] [Algebra ℚ L] (Z : Points ℚ) : Prop :=
  ∃ I : Type, Finite I ∧ Nonempty I ∧
    Nonempty (Z.over L ≅ (repeatFactor E I).over L)

def PrimePower (n : ℕ) : Prop := ∃ a : ℕ, n = p.val ^ a

/-- Prescribe the entire p-primary group. -/
def Realization : Prop :=
  ∀ (D : Type) [AddCommGroup D] [Finite D], PrimePower p (Nat.card D) →
    ∃ (n : ℕ) (q : Nat.Primes) (Z : Points ℚ),
      PrimePower p n ∧ 1 < n ∧ q ∈ eligible p n ∧
      Z.IsAV ∧ Power E (K q n) Z ∧
      ∀ C, Nonempty (D ≃+ ShaP p Z C)

structure Tower (P : BiLine E E) (y : E.rational) (win : Set Nat.Primes) : Prop where
  padic : Nonempty (ℂ →+* PadicAlgCl p)
  cyclotomic (n : ℕ) : PrimePower p n →
    ∀ z : PadicAlgCl p, IsPrimitiveRoot z n →
      (∀ f : R p, aeval z f = 0 ↔ Polynomial.cyclotomic n ℤ_[p] ∣ f) ∧
      (1 < n → ‖1 - z‖ ^ n.totient = (p.val : ℝ)⁻¹)
  fields (n : ℕ) : PrimePower p n → 1 < n → ∀ q ∈ eligible p n,
    Module.finrank ℚ (K q n) = n ∧
    NumberField.IsTotallyReal (K q n) ∧
    Shapiro p E q n ∧ Nonempty (Character q n)
  tables (n : ℕ) : PrimePower p n → 1 < n → ∀ q ∈ eligible p n,
    ∀ (χ : Character q n) (H : Hub E χ.κ), Tables p P y H (q ∈ win)
  density (n : ℕ) : PrimePower p n → 2 < n →
    HasConditionalDensity (eligible p n) win (1 - 1 / p.val)

/-- Conclusions at E = F₁. Use with HubOk. -/
structure Result (P : BiLine E E) (y : E.rational) : Prop where
  points : Function.Bijective (fun n : ℤ => n • y)
  law (p : Nat.Primes) : ∃ win, Tower p E P y win
  realization (p : Nat.Primes) : Realization p E

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Norm
