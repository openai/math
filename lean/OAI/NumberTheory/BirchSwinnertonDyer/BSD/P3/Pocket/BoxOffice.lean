module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Assemble

/-!
# Uniform Arena theorem

Each arithmetic instance has an arena. For full-depth work we have
arbitrary shapes. At sufficiently high finite depths we can work in
a pool of windows; the uniform polynomial statement is packaged for
the asymptotic estimates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open Common Raw Stars

theorem uniform
    (S : Finset Nat.Primes) (M : FRep (GalS ℚ S))
    (b L : ℝ) (bp : 0 < b) (lp : 1 ≤ L) (hr : L ≤ Node.reach S)
    (I : Type) (n : I → ℕ) (pool : I → Set Window)
    (h : Coaches n pool) :
    ∃ fee : Bound.Growth, (∀ x : ℝ, 1 ≤ fee x) ∧
    ∀ (C : P4.Context) (i : I) (V : Finset ℝ), V.card = n i → ↑V ⊆ C.model.axes →
    ∀ D : Sheet C, (∀ x ∈ V, D.width x = b) →
    ∃ A : Arena (Book C) ⟨V,b,L,fee V.card,pool i⟩,
      MatchesFace ((rational S).M M) D A.F ∧ A.volume = D.volume := by
  exact assemble S M b L bp lp hr I n pool h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
