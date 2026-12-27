module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TracePlusTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD BSD.Common Abelian Sonar Filter
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem hymn (A : AV K) (e : A.spec.Coeff) (D : EulerProduct K)
    (h : IsIdempotentElem e) (hD : IsProj A.spec e D)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    let V := A.projRep ℓ (coeffEquiv A.toGS e)
    (∃ E, IsPure (standard K) ℓ E 1 V) ∧
    ∀ᶠ v : FPlace K in cofinite,
      tones D v.toPrime 1 = (V.adj ℓ 1).char v.arithFrob ∧
      conj (tones D v.toPrime 1) = V.char v.arithFrob ∧
      ‖tones D v.toPrime 1‖ ≤ V.dim * Real.sqrt v.q := by
  intro V
  have h' := h.map (coeffEquiv A.toGS)
  obtain ⟨E, hp⟩ := A.pure_adj_projRep ℓ h'
  have hV : IsPure (standard K) ℓ E 1 V := hp.adj.iso <| by
    change ((V.adj ℓ 1).adj ℓ 1).Iso V
    rw [Rho.adj, Rho.adj, Rho.dual_twist, Rho.twist_twist_cancel']
    exact V.dual_dual
  refine ⟨⟨_, hV⟩, ?_⟩
  filter_upwards [A.eventually_goodAt,
    FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
    hV.pureAt] with v hg hℓ pure
  change PureAt E v.q 1 (V.roots v.arithFrob) at pure
  have hd : tones D v.toPrime 1 = (V.adj ℓ 1).char v.arithFrob := by
    rw [tones, jet, reciprocalRoots, (isProj_iff A e h D).mp hD, ← Rho.sum_roots]
    rw [ofCovariant_roots _ _ (by
      rw [A.eulerCompatible.proj_eq_frobPoly h' v ℓ hℓ.symm]
      apply frobPoly_constant_ne)]
    dsimp only [V]
    rw [A.roots_adj_projRep ℓ h' v hg hℓ.symm]
    simp
  have hc : (V.adj ℓ 1).char v.arithFrob = conj (V.char v.arithFrob) := by
    rw [← Rho.sum_roots, ← Rho.sum_roots, V.roots_adj 1 v hℓ, map_multiset_sum]
    congr 1
    exact Multiset.map_congr rfl (pure.adj_eq v.q_pos)
  refine ⟨hd, by rw [hd, hc, starRingEnd_self_apply], ?_⟩
  rw [hd, hc, Complex.norm_conj]
  exact V.norm_char_le_mul v.arithFrob (fun z hz => le_of_eq (by
    rw [pure.abs z hz, Nat.cast_one, ← Real.sqrt_eq_rpow]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
