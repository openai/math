module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Tower.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.KummerPin

/-!
# Cyclotomic main conjecture

The assertion gives containment and equality of lengths
at height-one primes not containing 2, and inverse-determinant
generation on every integral branch, including at 2.
For the large-primes version see `Large`.

Here the zeta classes are characterized on the elliptic curve by
the period law. Identifying them with Kato's constructed classes
uses external comparison theorems.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open scoped Matrix PowerSeries.WithPiTopology

variable {W : WeierstrassCurve ℤ} {p : Primes} {P : Places}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Frame W p P ι)
    (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
    {T : Tower p} {s : Shelf p}
    (h : T.One s (T.induced (κ p) F.ρ) P)

def lift (v : ι → ℤ) : ι → ℤ_[p] := fun i => v i

/-- Zeta system by its period law on Betti inputs. Use a common
denominator and linear lifts to cocycles vanishing at conjugation. -/
structure System where
  b : ℤ_[p]
  ne : b ≠ 0
  z : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (Γ → ι → T.Ω)
  mem (v) : z v ∈ h.Z
  vanishes (v) : z v P.c = 0
  rule (v : ι → ℤ) : PeriodLaw F pin T v b (z (lift v))

variable {F pin h}

/-- Numerator of the class. -/
def System.value (Z : System F pin h) (v : ι → ℤ_[p]) : h.H :=
  h.classOf ⟨Z.z v, Z.mem v⟩

/-- Determinant assertion on every branch. For torsion character
with exponent k substitute deck variable κ⁻¹η⁻¹; use sign (-1)^k
and input X/2. -/
def System.Branches (Z : System F pin h) : Prop :=
  ∀ k : ℕ, ∃ (η : ℤ_[p]ˣ →* Λ p) (cut : T.Ω →ₐ[ℤ_[p]] Λ p),
    Branch p k η ∧ Continuous cut ∧ (∀ a, cut (T.ψ a) = η a) ∧
      ∀ S, Support W p S →
        let e := (-1 : ℤ) ^ k
        Determinant P S F.ρ (η ∘ κ p) (F.y e) (2 * Z.b)
          (fun g i => cut (Z.z (lift (F.X e)) g i))
          (correction W η S)

/-- At a curve and prime:

* the setup exists (support, conventions, periods, cohomology);
* zeta system exists; it is unique on classes after inverting p;
* every system satisfies the lengths and determinant conclusions. -/
def Assertion (W : WeierstrassCurve ℤ) (p : Primes) : Prop :=
  (∃ S, Support W p S) ∧
  ∃ (P : Places) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (F : Frame W p P ι)
    (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
    (T : Tower p) (s : Shelf p) (h : T.One s (T.induced (κ p) F.ρ) P),
    KummerPin F pin ∧
    Nonempty (System F pin h) ∧
    (∀ (Z Z' : System F pin h) v, ∃ c : ℤ_[p], c ≠ 0 ∧
      algebraMap ℤ_[p] T.Ω (c * Z'.b) • Z.value v =
        algebraMap ℤ_[p] T.Ω (c * Z.b) • Z'.value v) ∧
    ∀ Z : System F pin h,
      T.Lengths s (κ p) F.ρ P h Z.b Z.value ∧ Z.Branches

def Theorem : Prop :=
  HasModels ∧ ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
    IsMinimal W → ∀ p, Assertion W p

def Large : Prop :=
  HasModels ∧ ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
    IsMinimal W → ∀ᶠ p in Filter.cofinite, Assertion W p

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
