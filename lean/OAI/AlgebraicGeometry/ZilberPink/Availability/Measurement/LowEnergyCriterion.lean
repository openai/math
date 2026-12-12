module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.AnalyticGerms
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MatrixInsertion

/-! Checking the LowEnergy criterion externally. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

open scoped Matrix.Norms.Frobenius

private lemma by_entries {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} {k : ℝ}
    (p : 0 < k) (c : (Fintype.card ι:ℝ) ≤ k) (h : ∀ i j, ‖M i j‖ ≤ (k^13)⁻¹) :
    ‖M‖ ≤ (k^12)⁻¹ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Vec.frob_sq]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ((k^13)⁻¹)^2 :=
       Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by gcongr; exact h i j
    _ ≤ k * (k * ((k^13)⁻¹)^2) := by simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]; gcongr
    _ = _ := by field_simp

lemma calm : ∀ᵂ M, ∀ [IndexWorld M] (I : Type) [FrameIx I] [Fintype I] [DecidableEq I]
    {p : ★ℝ → Prop} [Alcove p] {k}, Huge k → Holds p k →
    ∀ {d : I → ℤ} {f : GermSequence I},
    (∀ z, cnorm z ≤ 1 → Walks f z ∧ (stroll f z).det ≠ 0 ∧
       ShiftGE d d (-1) (tempo f z) ∧ MaxEntry (Mist p) (tempo f z)) →
    ∃ q, Codes I d q ∧ Enough k f q := by
  eventually M =>
  intro _ I _ _ _ p _ k g l d f b
  obtain ⟨q,t⟩ := ‡(asVec_surjective ℤ) I (fun i => (d i : ★ℤ))
  refine ⟨q,t.symm,?_⟩

  have H z (hz : cnorm z ≤ 1) :
      Walks f z ∧ (stroll f z).det ≠ 0 ∧
      ∀ i j, (asVec ℤ I q i < asVec ℤ I q j - 1 → tempo f z i j = 0) ∧
        cnorm (tempo f z i j) ≤ (k^13)⁻¹ := by
    obtain ⟨a,c,s,r⟩ := b z hz
    refine ⟨a,c,fun i j => ⟨?_, ?_⟩⟩
    · rw [t]; intro e
      dsimp only at e
      have : d i < d j - 1 := by exact_mod_cast e
      exact s (by omega)
    · have pos := pow_pos g.pos 13
      have pk : p (k^13) := by
        have : p |k^13| := l.pow 13
        rwa [abs_of_pos pos] at this
      rw [← one_div]
      exact (le_div_iff₀ pos).mpr (r i j pos.le pk).le

  simp only [(toIx I).symm.surjective.forall,tempo,stroll,ne_eq] at H
  have := ixOf_finite I
  have card := ((ixOf I).standard.limited.lt g).le
  have pos := g.pos
  lin_transfer [H,card,pos]
  intro h c p
  exact ⟨fun e => (h _ e).1,fun e => (h _ e).2.1,
    fun e i j => ((h _ e).2.2 i j).1,
    fun e => by_entries p c fun i j => ((h _ e).2.2 i j).2⟩

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
