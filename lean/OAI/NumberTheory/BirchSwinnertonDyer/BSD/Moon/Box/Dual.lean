module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Reflection

/-! Functional equation symmetry for all powers of Frobenius. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory AlgebraicGeometry

variable {X : Land} {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {p : Nat.Primes} {d : ℕ}

theorem supertrace_dual (v : (spec k).Inv p) (hd : SmoothOfRelativeDimension d f.scm)
    (hp : Proper f) (x : (spec k).Pt) (n : ℕ) :
    let C := K! f (U p X)
    (V p x C).supertrace ℚ_[p] (phi p x C ^ n) =
      (Nat.card k : ℚ_[p]) ^ (d*n) *
        (V p x C).supertrace ℚ_[p] ((vm p x (inv (frEnd C)) : Module.End _ _) ^ n) := by
  exact Weights.duality v hd hp x n

variable [Algebra ℚ_[p] ℂ]

lemma roots_dual (v : (spec k).Inv p) (hd : SmoothOfRelativeDimension d f.scm)
    (hp : Proper f) (x : (spec k).Pt) (n : ℕ) :
    let r := roots p x (K! f (U p X))
    ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((r i).map (· ^ n)).sum =
      (Nat.card k : ℂ) ^ (d*n) * ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((r i).map (fun z => z⁻¹ ^ n)).sum := by
  exact Weights.roots_dual v hd hp x n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
