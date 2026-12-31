module

public import OAI.Analysis.Harmonic.SolidHarmonic.FiniteTests
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import OAI.Analysis.AsymptoticField.NI

/-!
# Sampling jets

Linear reconstruction by finite sampling. Here applied to exterior jets:
shell samples give a left inverse of unit sharp norm.
See also `finite_tests`, used for the regular jets (in Colombeau synthesis).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

noncomputable section

namespace SolidHarmonic

namespace VJet
open AsymptoticField Set
open scoped FastCol

variable [HarmFrame]

public lemma shell_samples [Scale] [HarmCol] (d : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → AsymptoticVector3)
      (L : (ι → AsymptoticVector3) →L[𝓡] Col (VJet d)),
      (∀ i, ‖x i‖ = 1) ∧ ‖L‖ ≤ 1 ∧ ∀ j, L (fun i => couter j (x i)) = j := by
  let T (p : shell) : VJet d →L[ℝ] R3 := outerL p.val
  have h j (hj : ∀ p, T p j = 0) : j = 0 := by
    have e : EqOn j.outer 0 shell := fun p hp => hj ⟨p, hp⟩
    have h0 := readOut_congr d e
    rwa [readOut_outer, cut_self, readOut_zero] at h0
  obtain ⟨s, L, hL⟩ := finite_tests T h
  have k := cLin_const (s → CEu 3) (Col (VJet d)) L
  let x : s → shell := Subtype.val
  let y := fun i => toVc (fixed (x i).val)
  have hy (i) : ‖y i‖ = 1 := by
    unfold y
    rw [LinearIsometryEquiv.norm_map, ← norm_cmag,
      (represents_fixed (x i).val).cmag.eq (represents_fixed _)]
    exact norm_fixed (zero_lt_one.trans_le (x i).property.1).ne'
  refine ⟨s, inferInstance, y, _, hy, k.norm, ?_⟩
  intro j
  obtain ⟨j', hj⟩ := exists_represents j
  have h : Represents (fun n i => (j' n).outer (x i)) (fun i => CEu.ofVc (couter j (y i))) :=
    fun i => represents_couter hj (represents_fixed _).vc (norm_ne_zero_iff.mp (by simp [hy]))
  exact (k.rep h).eq_of_eq hj (.of_forall fun _ => hL _)

end VJet
end SolidHarmonic

end

end OAI.Analysis.Harmonic
