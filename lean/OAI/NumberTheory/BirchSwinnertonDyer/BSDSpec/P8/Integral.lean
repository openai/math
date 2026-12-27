module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel

/-!
# Integral comparison under Weil restriction
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8

open CategoryTheory BSDSpec.Abelian

namespace Integral

open NumberField

variable (k : Type) [Field k] [NumberField k]
variable {K : Type} [Field K] [NumberField K] [Algebra k K]

variable (K) {k} in
abbrev Above (w : FinitePrime k) :=
  { v : FinitePrime K // v.asIdeal.LiesOver w.asIdeal }

abbrev residueDegree (v : FinitePrime K) : ℕ := v.asIdeal.inertiaDeg (𝓞 k)

variable (A : Points K)
local notation "X" => A.res k
local notation "η" => algebraMap k K

/-- Height comparison; the identification on duals pinned by adjointness
between inclusion of the distinguished factor and evaluation. -/
def DualComparison : Prop :=
  ∃ (B : Points K) (P : BiLine A B) (Q : BiLine X (B.res k)),
    B.IsAV ∧ P.IsDuality ∧ Q.IsDuality ∧
    (∀ x y, Q.height x y = P.height (A.resPts k x) (B.resPts k y)) ∧
    ∃ (i : A ⟶ (X).bc η) (hA : A.HasEv k) (hB : B.HasEv k),
      P.IsAdjoint (Q.bc η) i (B.resEv k hB) ∧
      i ≫ A.resEv k hA = 𝟙 A ∧
      ∀ σ τ : K →+* AlgebraicClosure k, σ ≠ τ → ∀ h : τ.comp η = σ.comp η,
        ∀ x, A.resPt (f := σ.comp η) (.id _) h (i.app σ x) = 0

structure Comparison : Prop where
  -- setup
  isAV : (X).IsAV
  dim : (X).dim = Module.finrank k K * A.dim
  ev : A.HasEv k
  pts : Function.Bijective (A.resPts k)

  -- heights and point lattices
  dual : DualComparison k A
  regulator : (X).regulator = A.regulator
  rank : (X).rank = A.rank
  torsion : torsionOrder (X).rational = torsionOrder A.rational
  dualTorsion : (X).dualTorsion = A.dualTorsion

  -- Shapiro
  sha (C : Completions k) (D : Completions K) :
    ∃! e : Sel X C ⊤ ≃+ Sel A D ⊤, Sel.Maps η (A.resEv k ev) e
  sel (C : Completions k) (D : Completions K) (n : ℕ) :
    ∃! e : Sel X C ((X).ntors n) ≃+ Sel A D (A.ntors n), Sel.Maps η (A.resEv k ev) e
  primary (C : Completions k) (D : Completions K) (p : Nat.Primes) :
    ∃! e : Sel X C ((X).primary p) ≃+ Sel A D (A.primary p), Sel.Maps η (A.resEv k ev) e
  shaOrder : (X).shaOrder = A.shaOrder

  -- Euler product
  finite (w : FinitePrime k) : Finite (Above K w)
  euler (w : FinitePrime k) :
    (X).euler w = ∏ᶠ v : Above K w, (A.euler v).comp (Polynomial.X ^ residueDegree k v.val)
  L (s : ℂ) : 3 / 2 < s.re → (X).euler.L s = A.euler.L s

  -- periods and Tamagawa numbers
  period : (X).period = A.period
  tamagawa (w : FinitePrime k) :
    (X).tamagawa w = ∏ᶠ v : Above K w, A.tamagawa v
  product : (∏ᶠ w, (X).tamagawa w) = ∏ᶠ v, A.tamagawa v

  -- combined
  B : (X).B = A.B

end Integral

def Integral : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] (A : Points K), A.IsAV → Integral.Comparison k A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
