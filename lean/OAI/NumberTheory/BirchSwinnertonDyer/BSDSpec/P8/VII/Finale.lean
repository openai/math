module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LiftWorkshop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Notation


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

open Abelian CategoryTheory Conductor Filter

variable (J : Points ℚ) (F : Type) [Field F] [NumberField F] (ℓ : Nat.Primes)

/-- Good split primes q ≡ 1 mod ℓ, fixed dimension at most 1. -/
def arena : Set Nat.Primes :=
  {q ∈ Law.eligible J ℓ | Nonempty (F →ₐ[ℚ] ℚ_[q]) ∧
    Nat.card (J.pts ℚ_[q] ⧸ (ℓ.val • (AddMonoidHom.id (J.pts ℚ_[q]))).range)
      ∈ Set.Icc 1 ℓ.val}

/-- Ratio limit via leading terms. -/
def normalized (A : Points ℚ) (χ : Chars F ℚ) (q : Nat.Primes) : ℝ :=
  let B := A.over (K q ℓ.val)
  q.val ^ (ℓ.val - 1) / (ℓ.val * (J.period / disc χ) ^ (ℓ.val - 1)) *
    if B.rank = 1 then coeff B / coeff A else 0

/-- At each good split prime, all the twists locally are J itself
(hence also have isomorphic reductions). -/
def Together (T : Twists J F) : Prop :=
  ∀ q : Nat.Primes, Nonempty (F →ₐ[ℚ] ℚ_[q]) → ∀ χ,
    Nonempty ((T χ).B.over ℚ_[q] ≅ J.over ℚ_[q])

/-- Charts for a twist pass the generation test iff I is an ℓ-unit.
Take W from `Layer.stripe`, any generator y; multiplier m
on the negative polarization. Thus the real norm of the
very same lift gives m times the hχ in the leading coefficient. -/
def Readout (A : Points ℚ) (I : Nat.Primes → ℕ) : Prop :=
  ∀ (W : BiLine A A) (y : A.rational) (m : ℤ), Stripe W → Generates y →
    (m : ZMod ℓ.val) = 1 →
    (A.KillsComponents m →
      ∃ C : LiftChart A 1, C.Covers W (fun _ => y) (-m) ∧ C.Neron ∧
        ∀ q ∈ arena J F ℓ, C.Good q) ∧
    ∀ C : LiftChart A 1, C.Covers W (fun _ => y) (-m) →
      (∀ l, LiftChart.RealLog C.M l →
        l (C.M.map (algebraMap ℚ ℝ) rfl (C.marks.h 0 0)) = m * A.regulator) ∧
      ∀ q ∈ arena J F ℓ, C.Good q → (C.Pass q ℓ.val ↔ ¬ ℓ.val ∣ I q)

/-- Properties at one ℓ. -/
structure Pattern (T : Twists J F) (I : Chars F ℚ → Nat.Primes → ℕ) : Prop where
  image : ∀ χ, Law.FullImage (T χ).B ℓ
  values : ∀ χ, ∀ q ∈ arena J F ℓ,
    let A := (T χ).B
    let B := A.over (K q ℓ.val)
    1 ≤ B.rank ∧
    B.euler.HasLeading B.rank (coeff B) ∧
    normalized J F ℓ A χ q = I χ q ∧
    Nonempty (Character q ℓ.val) ∧
    (∀ ψ : Character q ℓ.val, ψ.Sound A ∧ ψ.V A = ℓ.val * I χ q) ∧
    (B.rank = 1 → B.shaOrder = A.shaOrder * I χ q) ∧
    IsSquare (I χ q)
  multiplier : ∃ m : ℤ, 0 < m ∧ Even m ∧ (m : ZMod ℓ.val) = 1 ∧
    ∀ χ, (T χ).B.KillsComponents m
  chart : ∀ χ, Readout J F ℓ (T χ).B (I χ)
  density (s : Set (Chars F ℚ)) : HasConditionalDensity (arena J F ℓ)
    {q | ∀ χ, (¬ ℓ.val ∣ I χ q) ↔ χ ∈ s}
    ((1 - (ℓ.val : ℝ)⁻¹) ^ s.ncard * (ℓ.val : ℝ)⁻¹ ^ (sᶜ).ncard)

/-- The closing independent divisibility result. Conjoining to `Leading`:
for each layer, any choice of twists, then sufficiently large ℓ. -/
def Finale : Prop :=
  ∃ J e P, Results J e P ∧ Exact J ∧ ∀ {F : Type} [Field F] [NumberField F],
    InTower F → ∀ T : Twists J F, Together J F T ∧
      ∀ᶠ ℓ in cofinite, ∃ I, Pattern J F ℓ T I

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
