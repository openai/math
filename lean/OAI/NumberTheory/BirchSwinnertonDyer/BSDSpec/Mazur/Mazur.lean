module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Law
public import Mathlib.Algebra.Module.CharacterModule


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Mazur
open BSDSpec.Kato
open Nat (Primes)
open scoped Matrix Classical PowerSeries.WithPiTopology

/-! ### Fields and logarithms -/

abbrev Z (p : Primes) := ℤ_[p]
abbrev K (p : Primes) := ℚ_[p]
abbrev A (p : Primes) := (Z p)ˣ

variable {p : Primes}

/-- Absolute Galois group of the field obtained by adjoining all p-power
roots of unity (over ℚ or over ℚp). -/
def cyclKer (L : Type) [Field L] (p : Primes) : Subgroup (Galois L) :=
  ((cyclotomicCharacter (AlgebraicClosure L) p).comp (MulSemiringAction.toRingAut _ _)).ker

abbrev N (p : Primes) : Subgroup Γ := cyclKer ℚ p

def sky (p : Primes) : IntermediateField (K p) (Closure p) :=
  IntermediateField.fixedField (cyclKer (K p) p)

abbrev Sky (p : Primes) := ↥(sky p)

/-- Roots in Sky (to be pinned by Frame). Also lifts of deck transformations;
we'll care only about their action on elements of the corresponding finite layer. -/
structure Dial (p : Primes) where
  ζ : ℕ → Sky p
  seat (n) : Deck p n → Gal(Sky p/K p)
  acts (n d) : seat n d (ζ n) = (ζ n) ^ d.val.val

abbrev Log (E : WeierstrassCurve ℚ) (p : Primes) :=
  Points E (Sky p) →+ Sky p

open Filter in
/-- Normalizing log by the usual limit at zero (chart from Kato.Frame:
parameters −X/Y, Z/Y). -/
def IsLog {E : WeierstrassCurve ℚ} (log : Log E p) : Prop :=
  ∀ x : Points E (Sky p),
    ∃ m : ℕ, 0 < m ∧ ∃ u v : ℕ → Sky p,
      Tendsto (fun n => spectralNorm (K p) _ (u n / p.val^n - m * log x)) atTop (nhds 0) ∧
      Tendsto (fun n => spectralNorm (K p) _ (v n / p.val^n)) atTop (nhds 0) ∧
      ∀ᶠ n in atTop, chart (p.val^n • m • x) = some (u n, v n)

/-! ### Selmer at infinite level

Global cocycles are continuous (discrete target) in E[p∞], with
zero restriction-class at all finite places away from p and an
allowed Kummer condition at p. Use an existential presentation for
the resulting group of classes; pin the action of the Iwasawa algebra.
-/

variable {E : WeierstrassCurve ℚ}

def Primary (p : Primes) (x : Points E Qbar) : Prop :=
  ∃ n : ℕ, p.val^n • x = 0

def act (g : Γ) (x : Points E Qbar) :=
  mapPoint g.toAlgHom.toRingHom x

abbrev Cochain (E : WeierstrassCurve ℚ) (p : Primes) :=
  N p → Points E Qbar

def Cobdy (z : Cochain E p) : Prop :=
  ∃ x, Primary p x ∧ ∀ g : N p, z g = act g x - x

/-- Test on the conjugate decomposition groups intersected with N. -/
def Away (P : Places) (z : Cochain E p) : Prop :=
  ∀ q : Primes, q ≠ p → ∀ g : Γ,
    ∃ x : Points E Qbar, Primary p x ∧
      ∀ h : N p, g⁻¹ * h.val * g ∈ (P.loc q).range → z h = act h x - x

/-- Kummer at the unique prime over p, from x tensored with p⁻ʳ;
Kummer cocycle via division point y. -/
def AtP (P : Places) (log : Log E p) (U : Sky p → Prop) (z : Cochain E p) : Prop :=
  ∃ (x : Points E (Sky p)) (r : ℕ) (y : Points E (Closure p)),
    p.val^r • y = mapPoint (algebraMap (Sky p) _) x ∧ U (log x / p.val^r) ∧
      ∀ g, ∀ h : P.loc p g ∈ N p,
        mapPoint (P.ι p) (z ⟨_, h⟩) = mapPoint g.toAlgHom.toRingHom y - y

structure Conditions (P : Places) (log : Log E p) (U : Sky p → Prop) (z : Cochain E p) :
    Prop where
  lc : IsLocallyConstant z
  primary (g) : Primary p (z g)
  crossed (g h) : z (g*h) = z g + act g (z h)
  away : Away P z
  atP : AtP P log U z

/-- Action commuting with scalars. -/
abbrev Winds (p : Primes) (X : Type) [AddCommGroup X] [Module (Λ p) X] :=
  A p →* Module.End (Λ p) X

/-- Specify completed action by continuity on the discrete module
and action of a generator. -/
def Fine {X : Type} [AddCommGroup X] [Module (Λ p) X] (s : Winds p X) : Prop :=
  (∀ x : X, IsLocallyConstant fun r : Λ p => r • x) ∧
  ∃ γ : A p, γ.val = (if p.val = 2 then 5 else 1 + (p.val : Z p)) ∧
    ∀ x, s γ x = (1 + PowerSeries.X : Λ p) • x

structure Book (p : Primes) where
  S : Type
  [add : AddCommGroup S]
  [modu : Module (Λ p) S]
  s : Winds p S

attribute [instance] Book.add Book.modu

/-- The relation `reads x z` presents the Selmer classes by their
cocycles. Also pin deck action by cocycle conjugation. -/
def Presents (P : Places) (log : Log E p) (U : Sky p → Prop) (b : Book p) : Prop :=
  Fine b.s ∧ ∃ reads : b.S → Cochain E p → Prop,
    (∀ z, (∃ x, reads x z) ↔ Conditions P log U z) ∧
    (∀ x, ∃ z, reads x z) ∧
    (∀ x y z w, reads x z → reads y w →
      reads (x + y) (z + w) ∧ (x = y ↔ Cobdy (z-w))) ∧
    (∀ (g : Γ) x z w, reads x z →
      (∀ h h' : N p, g * h'.val = h.val * g → w h = act g (z h')) →
      reads (b.s (κ p g) x) w)

/-- Torsion eigenspace (± at 2). -/
def shade {X : Type} [AddCommGroup X] [Module (Λ p) X] (k : ℕ)
    (act : A p → Module.End (Λ p) X) : Submodule (Λ p) X :=
  ⨅ d, ⨅ (_ : IsOfFinOrder d),
    LinearMap.eqLocus (act d) (PowerSeries.C (d.val ^ k) • LinearMap.id)

/-- Take character module (additive maps to ℚ/ℤ), with label
action, i.e., precomposition; then take torsion eigenspace. -/
def dualShade (k : ℕ) (b : Book p) : Submodule (Λ p) (CharacterModule b.S) :=
  shade k fun a => CharacterModule.dual (b.s a)

/-- Equality away from 2 with (the numerator L of) a p-adic L-function. -/
def Correct (b : Book p) (k : ℕ) (L : Λ p) : Prop :=
  Module.Finite (Λ p) (CharacterModule b.S) ∧
    (L ≠ 0 →
      (∀ x : dualShade k b, ∃ c : Λ p, c ≠ 0 ∧ c • x = 0) ∧
      ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (2 : Λ p) ∉ v →
        locLength v (dualShade k b) ≠ ⊤ ∧
        locLength v (dualShade k b) = locLength v (Λ p ⧸ Ideal.span {L}))

def Predict (P : Places) (log : Log E p) (U : Sky p → Prop)
    (k : ℕ) (L : Λ p) : Prop :=
  ∃ b, Presents P log U b ∧ Correct b k L

/-! ### Evaluation conventions -/

abbrev Chars (p : Primes) (n : ℕ) := Deck p n →* ℂ

/-- j identifies the coefficient fields. -/
abbrev Ident (p : Primes) := Closure p ≃+* ℂ

/-- Transport on scalars. -/
def scalar (j : Ident p) : K p →+* ℂ :=
  j.toRingHom.comp (algebraMap _ _)

def Fits (j : Ident p) (k : ℕ) {n : ℕ} (χ : Chars p n) : Prop :=
  ∀ a, IsOfFinOrder a → χ (reduce p n a) = scalar j (a.val ^ k : Z p)

def Tests (j : Ident p) (η : A p →* Λ p) {n : ℕ}
    (χ : Chars p n) (ev : Λ p →+* ℂ) : Prop :=
  (∀ x : Z p, ev (PowerSeries.C x) = scalar j x) ∧
  ∀ a, ev (η a) = χ (reduce p n a)

variable {W : WeierstrassCurve ℤ} {P : Places}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Primitive period for the Weierstrass differential and sign. -/
def period (F : Frame W p P ι) (k : ℕ) :=
  F.speed * F.period (F.y ((-1)^k))

/-- Complex target (L omits p). Use only on y at level n. -/
def goal (F : Frame W p P ι) (t : Dial p) (j : Ident p) (k : ℕ)
    (n : ℕ) (χ : Chars p n) (y : Sky p) : ℂ :=
  F.L n χ / period F k * ∑ a, (χ a)⁻¹ * j (t.seat n a y)

/-- Sequence defined by a second-order recursion; keep previous term. -/
def rawPair (t : Dial p) (r s : K p) : ℕ → Sky p × Sky p
  | 0 =>
    let y := algebraMap (K p) (Sky p) (p.val / (p.val - r - s))
    (y, y)
  | n+1 =>
    let z := rawPair t r s n
    (t.ζ (n+1) + (r • z.1 + s • z.2) / p.val, z.1)

def raw (t : Dial p) (r s : K p) (n : ℕ) :=
  (rawPair t r s n).1

def ap (W : WeierstrassCurve ℤ) (p : Primes) : ℤ :=
  p.val + 1 - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : ℤ)

/-! ### Ordinary -/

def UnitRoot (a : ℤ) (α : Z p) : Prop :=
  IsUnit α ∧ α^2 - a * α + p.val = 0

def av (t : Dial p) (α : Z p) (n : ℕ) : Sky p :=
  ((α : K p)^n)⁻¹ • raw t α 0 n

abbrev Branches (p : Primes) := ℕ → A p →* Λ p

/-- Interpolation at all characters on branch k;
L uses denominator d. -/
def AV (F : Frame W p P ι) (t : Dial p) (j : Ident p) (η : Branches p)
    (α : Z p) (k : ℕ) (d : Z p) (L : Λ p) : Prop :=
  ∀ n, 0 < n → ∀ (χ : Chars p n) ev, Tests j (η k) χ ev →
    ev L = scalar j d * goal F t j k n χ (av t α n)

def Ordinary (F : Frame W p P ι) (t : Dial p) (log : Log (W.baseChange ℚ) p)
    (j : Ident p) (η : Branches p) : Prop :=
  ∃ α, UnitRoot (ap W p) α ∧
    ∀ k, ∃ d L,
      AV F t j η α k d L ∧
      (∀ d' L', AV F t j η α k d' L' → PowerSeries.C d * L' = PowerSeries.C d' * L) ∧
      d ≠ 0 ∧ (p.val ≠ 2 → d = 1) ∧ L ≠ 0 ∧
      Predict P log (fun _ => True) k L

/-! ### Signed -/

/-- Generator of principal units (p odd). -/
def Generator (g : A p) : Prop :=
  ∀ n, orderOf (reduce p (n+1) g) = p.val^n

section
variable {R : Type} [CommRing R]

/-- Φ of order p^(n+1). -/
def phi (p : Primes) (t : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range p.val, (t ^ (p.val ^ n)) ^ i

/-- Signed logarithm matrices (Sprung). -/
def H (p : Primes) (a : ℤ) (t : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => !![0, 1; -1, -a]
  | n+1 => H p a t n * !![(a : R), phi p t n; -1, 0]

end

def D (t : Dial p) (a : ℤ) :=
  raw t a (-1)

abbrev Row (p : Primes) := Fin 2 → Λ p

/-- Characterizing a signed pair u = (sharp, flat) on a branch.
Evaluate its right product by H on all characters of level n+1;
prescribe both entries by r. -/
def Matches (t : Dial p) (j : Ident p) (η : Branches p) (a : ℤ) (g : A p)
    (k : ℕ) (r : (n : ℕ) → Chars p n → Sky p → ℂ) (u : Row p) : Prop :=
  ∀ n (χ : Chars p (n+1)) ev, Tests j (η k) χ ev →
    let w := u ᵥ* H p a (η k g) n
    ev (w 0) = r _ χ (D t a (n+1)) ∧
    ev (w 1) = r _ χ (D t a n)

def Whole (x : K p) : Prop :=
  ∃ z : Z p, (z : K p) = x

abbrev Forms (p : Primes) := Sky p →ₗ[K p] K p

/-- Moment prescription. Used only on y at level n. -/
def mom (t : Dial p) (j : Ident p) (f : Forms p) (n : ℕ)
    (χ : Chars p n) (y : Sky p) : ℂ :=
  ∑ b, χ b * scalar j (f (t.seat n b⁻¹ y))

/-- Integral-valued on logs. -/
def OnLogs (log : Log E p) (f : Forms p) : Prop :=
  ∀ x, Whole (f (log x))

/-- Signed local condition in logs. Test against forms in
the kernel of the i-th signed Coleman map (all branches). -/
def Win (t : Dial p) (log : Log E p) (j : Ident p) (η : Branches p)
    (a : ℤ) (g : A p) (i : Fin 2) (y : Sky p) : Prop :=
  ∀ f, OnLogs log f →
    (∀ k, ∃ u, Matches t j η a g k (mom t j f) u ∧ u i = 0) →
    Whole (f y)

/-- Explicit trace parity condition in logs. -/
def Traces (t : Dial p) (log : Log E p) (i : Fin 2) (y : Sky p) : Prop :=
  ∃ x, y - log x ∈ Submodule.span (K p)
    {z | ∃ n b, (n = 0 ∨ n % 2 = i.val) ∧ t.seat n b (t.ζ n) = z}

/-- Image constraint on a branch, in terms of constant coefficients. -/
def ImageTest (a : ℤ) (k : ℕ) (u : Row p) : Prop :=
  let b : Z p := if (p.val - 1) ∣ k then (p.val : Z p) - 1 else 0
  (a - 2) * PowerSeries.constantCoeff (u 0) =
    ((a - 2) * a - b) * PowerSeries.constantCoeff (u 1)

/-- Exceptional correction to remove, if any. -/
def factor (η : Branches p) (a : ℤ) (g : A p) (k : ℕ) (i : Fin 2) : Λ p :=
  if i = 0 ∧ a = 0 ∧ ¬ (p.val - 1) ∣ k then η k g - 1 else 1

/-- Signed Coleman map: well-defined, with exact image per branch. -/
def Coleman (t : Dial p) (log : Log E p) (j : Ident p) (η : Branches p)
    (a : ℤ) (g : A p) : Prop :=
  ∀ k,
    (∀ f, OnLogs log f → ∃! u, Matches t j η a g k (mom t j f) u) ∧
    (∀ u, ImageTest a k u ↔ ∃ f, OnLogs log f ∧ Matches t j η a g k (mom t j f) u)

def Signed (F : Frame W p P ι) (t : Dial p) (log : Log (W.baseChange ℚ) p)
    (j : Ident p) (η : Branches p) : Prop :=
  let a := ap W p
  (∃ g : A p, Generator g) ∧ ∀ g, Generator g →
    Coleman t log j η a g ∧
    (a = 0 → ∀ i y, Win t log j η a g i y ↔ Traces t log i y) ∧
    ∀ k, ∃ u,
      Matches t j η a g k (goal F t j k) u ∧
      (∀ u', Matches t j η a g k (goal F t j k) u' → u' = u) ∧
      ImageTest a k u ∧ u ≠ 0 ∧
      ∀ i, (a = 0 → u i ≠ 0) ∧
        ∃ L, u i = factor η a g k i * L ∧ Predict P log (Win t log j η a g i) k L

/-! ### Statement -/

structure Setup (F : Frame W p P ι) (t : Dial p) (log : Log (W.baseChange ℚ) p)
    (j : Ident p) (η : Branches p) : Prop where
  algebraicity : Ratios F
  agree (x) : j (P.ι p x) = P.ιInf x
  zet (n) : (t.ζ n : Closure p) = F.ζ n
  limit : IsLog log
  branch (k) : Branch p k (η k)
  eval (k n) (χ : Chars p n) : Fits j k χ → ∃! ev, Tests j (η k) χ ev

/-- Good ordinary or good supersingular (p odd for the latter). -/
def Theorem : Prop :=
  HasModels ∧
  ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic → IsMinimal W →
    ∀ p : Primes, (W.baseChange (ZMod p)).Δ ≠ 0 →
    ((p.val : ℤ) ∣ ap W p → p.val ≠ 2) →
    ∃ (P : Places) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (F : Frame W p P ι), ∃ t log j η,
      Setup F t log j η ∧
      (¬ (p.val : ℤ) ∣ ap W p → Ordinary F t log j η) ∧
      ((p.val : ℤ) ∣ ap W p → Signed F t log j η)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Mazur
