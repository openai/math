module

public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Statement
public import OAI.NumberTheory.Langlands.BZ.Classification

/-!
# Finite local tests

In equal rank, at any given point choose a test attaining
the order of the local L-factor. In adjacent rank we'll only
need nonvanishing (as meromorphic function).
-/

public section

namespace OAI.NumberTheory.Langlands.FiniteRS

open RS BZ MGL _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
  [Classification K]
  (hg : GCD.Results K)
  {m : ℕ} {π τ : Irr K} {ψ : AddCharacter K}

include hg

private lemma standard (h : π.rank = m) (hp : π.Generic) :
    GCD.Standard (π.repAt h) π := by
  obtain ⟨_,l,hl,h',-⟩ := hg.exists_standard π
  refine ⟨l,hl,h', (HIso.repAt π h).symm.trans ((HIso.rep_iff π).mpr ?_)⟩
  have e : Irr.ofBlocks (Multiset.ofList l) = π := by rw [← hl, π.ofBlocks_blocks]
  simpa only [e] using Classification.induce_st (l := l) (hl ▸ hp.unlinked)

lemma BalancedFE.point {b : Balanced} {hp : π.rank = b.rank m} {ht : τ.rank = m}
    {μ : Measure (MGL m K)} (H : BalancedFE b ψ π τ hp ht μ)
    (hm : 0 < m) (hμ : IsMeasure μ) (hψ : ψ ≠ 1)
    (gp : π.Generic) (gt : τ.Generic) (s : ℂ) :
    ∃ W ∈ Whittaker ψ (π.repAt hp),
    ∃ W' ∈ Whittaker ψ⁻¹ (τ.repAt ht),
    ∃ Φ, IsLocalSB Φ ∧ ∃ I : MerUnits,
      IsIntegral b μ W W' Φ I ∧
        (b = .equal → I.ord s = (pairL π τ).ord s) := by
  by_cases hb : b = .equal
  · subst b
    have he := hg.equal hm (standard hg hp gp) (standard hg ht gt) hψ hμ
    obtain ⟨_,⟨W,hw,W',hw',Φ,hΦ,rfl⟩,hn⟩ := he.gcd.nonvanishing s
    have hz : GCD.eqZ μ W W' Φ ≠ 0 := fun e => hn (by rw [e,zero_div]; rfl)
    let I := MerUnits.ofMer _ hz
    refine ⟨W,hw,W',hw',Φ,hΦ,I,?_,fun _ => ?_⟩
    · exact (he.right hw hw' hΦ).mono fun _ h => ⟨h.integrable,h.reg,h.eq⟩
    · rw [← sub_eq_zero, ← MerUnits.ord_div, MerUnits.ord_eq_zero_iff]
      change (I / pairL π τ).val s ≠ 0
      rw [div_eq_mul_inv, map_mul, MerUnits.val_inv, ← div_eq_mul_inv]
      exact hn
  · obtain ⟨W,hw,W',hw',Φ,hΦ,h⟩ := H.test
    exact ⟨W,hw,W',hw',Φ,hΦ,1,by rw [map_one]; exact h, by simp [hb]⟩

end OAI.NumberTheory.Langlands.FiniteRS
