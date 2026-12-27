module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP

/-!
# Weight of a rational frame for a module over the p-adic integers

`weight p f b` is torsion length plus valuation of **b in** a lattice basis.
One description: lift the columns scaled by some r ∈ ℚp nonzero,
take the colength in the original module, subtracting the rank times
the valuation of r.

We work in an arbitrary ambient space, possibly larger than the span,
e.g. actual vector-valued functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
open Function

variable (p : Nat.Primes)
variable {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
  [AddCommGroup N] [Module ℤ_[p] N]
  {E F : Type} [AddCommGroup E] [Module ℚ_[p] E]
  [AddCommGroup F] [Module ℚ_[p] F]
  {ι κ : Type}

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

abbrev tors (M : Type) [AddCommGroup M] [Module ℤ_[p] M] : ℕ :=
  alog p (Submodule.torsion R M)

structure Based (f : M →ₛₗ[toK] E) (b : ι → E) : Prop where
  fg : Module.Finite R M
  card : Nat.card ι = Module.finrank R M
  indep : LinearIndependent K b
  spans (i) : b i ∈ Submodule.span K (Set.range f)

def LiftWeight (f : M →ₛₗ[toK] E) (b : ι → E) (w : ℤ) : Prop :=
  ∃ (r : K) (_ : r ≠ 0) (x : ι → M), (∀ i, f (x i) = r • b i) ∧
    w = alog p (M ⧸ Submodule.span R (Set.range x)) - Nat.card ι * r.valuation

@[no_expose]
def weight (f : M →ₛₗ[toK] E) (b : ι → E) : ℤ :=
  Classical.epsilon (LiftWeight p f b)

lemma weight_spec (f : M →ₛₗ[toK] E) (b : ι → E) (h : ∃ w, LiftWeight p f b w) :
    LiftWeight p f b (weight p f b) :=
  Classical.epsilon_spec h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
