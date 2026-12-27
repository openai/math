module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Sends

/-!
# Criterion on a symbol pair producing an edge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
open _root_.CategoryTheory CategoryTheory AlgebraicGeometry Plate Common Spray Sing Esis
open scoped Common.Analytic

variable {U X : QP ℚ}
variable {E : EC ℚ} {p : Nat.Primes}

def pointVal (a : X ⟶ QP.gm ℚ) (x : X.pt here) : ℂˣ :=
  Additive.toMul (a.hom.app here x)

/-- Tropical test on total symbols over every complex fibre. -/
def Bare (q : Nat.Primes) (f : X ⟶ U) (a b : X ⟶ QP.gm ℚ) : Prop :=
  ∀ V : ValuationSubring ℂ, (∀ r : Nat.Primes, r ≠ q → (r.val : ℂ)⁻¹ ∈ V) →
  ∀ i j, Sees V i → Sees V j → ∀ y,
    ∑ᶠ x : {x // f.hom.app here x = y}, det i j (pointVal a x, pointVal b x) = 0

/-- Arithmetic sends compatible with a global array of p-adic values. -/
def Floats (i : U ⟶ E.qp) {f : X ⟶ U} (hf : f.IsEtCover)
    (a b : X ⟶ QP.gm ℚ) (y : GalAbs ℚ → Col E p) : Prop :=
  ∀ n : ℕ,
    ((Scint.kum Vista.qq (p.val ^ n) a * Scint.kum Vista.qq (p.val ^ n) b).tr hf).Sends
      (fun g ↦ i.B here _ (E.port here _ (PadicInt.toZModPow n ∘ y g)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
