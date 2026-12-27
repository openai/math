module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.PrincipleProof

/-!
# A q-expansion principle

Bounded denominators at each prime; and transfer of such bounds
between cusps with identical p-part marking.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F

open Auto CongruenceSubgroup
open scoped MatrixGroups LaurentSeries

variable {p : Nat.Primes} {f : F} {d : ℕ} {s : ℂ⸨X⸩}

theorem Hol.coeff_bounded (hf : f.Hol) (hs : f.mer.HasQ d s)
    (σ : ℂ →+* Common.Hodge.Cp p) :
    ∃ C : ℝ, ∀ n, ‖σ (s.coeff n)‖ ≤ C := by
  exact Geo.bounded hf hs σ

theorem Hol.coeff_transfer (hf : f.Hol) (hs : f.mer.HasQ d s)
    (σ : ℂ →+* Common.Hodge.Cp p)
    {r : ℝ} (h : ∀ n, ‖σ (s.coeff n)‖ ≤ r)
    {N : ℕ} (hN : N ≠ 0) (hl : f.Level N)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Γ(p.val ^ N.factorization p.val))
    {d' : ℕ} {s' : ℂ⸨X⸩} (hs' : (F.slash (GQ.int γ) f).mer.HasQ d' s') :
    ∀ n, ‖σ (s'.coeff n)‖ ≤ r := by
  exact Geo.transfer_bound hf hs σ h hN hl hγ hs'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
