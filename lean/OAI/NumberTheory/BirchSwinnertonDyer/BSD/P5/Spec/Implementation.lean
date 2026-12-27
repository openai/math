module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Spec.Compares
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.ServiceB
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Euler comparison in the joint machine — proof
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real

namespace BSD.P5.Spec

open BSDSpec Ports

open P4 P4.Spec P6.Interpolation Common Abelian

variable (B : Basin)

private lemma machine_raw (Y : Primary) :
    (machine B).potential Y (eye _) = raw B Y := by
  funext S
  by_cases h : Guarded S ∧ Entry S Y
  · rw [machine_potential_eye _ _ _ h.1 h.2, raw_eq _ h.1 h.2, P6.sectionPotential_eq_def]
  · rw [raw, dite_eq_right h, Machine.potential, dite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

private lemma machine_primary (Y : GS ℚ) [Y.IsSplitSemiAV] (b : Y.spec.Coeff) :
    pantry.primary (machine B) Y.spec b =
      primary B Y (coeffEquiv Y b) :=
  funext (primary_at B Y b)

private lemma central_from {P L σ r v} (h : Behavior.Base P L σ r v) :
    Central P 0 r (log v) :=
  central_iff.mpr ⟨h.atomic 0 trivial, h.residue_zero, h.regular_zero⟩

private theorem spec_av (A : AV ℚ) (D) (hd : IsEuler A.spec D) :
    Compares D (pantry.primary (machine B) A.spec 1) (pantry.allowed A.spec A.spec_isAV) (1/2) := by
  rw [(isEuler_iff ..).mp hd, machine_primary B A.toGS, map_one,
    show (1 : ℝ)/2 = -1/2 + 1 by norm_num]
  apply compares_ofCovariant A.eulerCompatible.good
  intro S hs
  rw [show (-1 : ℝ)/2 + 1 = 1/2 by norm_num]
  exact euler_av B A hs.1 hs.2

private theorem spec_summand (A : AV ℚ) (b : A.spec.Coeff) (D)
    (hb : IsIdempotentElem b) (hd : IsProj A.spec b D) :
    Compares D (pantry.primary (machine B) A.spec b) (pantry.allowed A.spec A.spec_isAV) (1/2) := by
  have hb' := hb.map (coeffEquiv A.toGS)
  rw [(isProj_iff A b hb D).mp hd, machine_primary B A.toGS,
    show (1 : ℝ)/2 = -1/2 + 1 by norm_num]
  apply compares_ofCovariant (A.eulerCompatible.proj_good hb')
  intro S hs
  rw [show (-1 : ℝ)/2 + 1 = 1/2 by norm_num]
  exact euler_projected B A _ hb' hs.1 hs.2

private theorem center_av (A : AV ℚ) (X : Arithmetic A.spec) (D)
    (hd : IsEuler A.spec D) (S) (hs : pantry.allowed A.spec A.spec_isAV S) :
    Central (Ports.restore D (pantry.primary (machine B) A.spec 1 S) S) 0
      (A.spec.rank : ℝ) (log X.B) := by
  rw [(isEuler_iff ..).mp hd, machine_primary B A.toGS, map_one, X.B_eq A, restore_ofCovariant]
  exact central_from (central_av B A hs.1 hs.2)

private theorem center_summand (A : AV ℚ) (b : A.spec.Coeff) (D)
    (hb : IsIdempotentElem b) (hd : IsProj A.spec b D) (S) (hs : pantry.allowed A.spec A.spec_isAV S) :
    ∃ v, Central (Ports.restore D (pantry.primary (machine B) A.spec b S) S) 0 (projRank A.spec b : ℝ) v := by
  have h := central_projected B A _ (hb.map (coeffEquiv A.toGS)) hs.1 hs.2
  rw [(isProj_iff A b hb D).mp hd, machine_primary B A.toGS, projRank_eq A b, restore_ofCovariant]
  exact ⟨_, central_from h⟩

public theorem comparison_impl : Comparison (machine B) pantry compass where
  fitting := fitting
  footing A ha := by
    have := Relative.sha_finite ha.av
    exact Abelian.footing ha.av
  projection A ha := projectionOk ha.av
  av A ha := spec_av B ha.av
  summand A ha := spec_summand B ha.av
  split := by
    change Compares _ (pantry.primary (machine B) (GS.Gm ℚ).spec 1) _ _
    rw [tateEuler_eq, machine_primary B (GS.Gm ℚ), map_one,
      show (0 : ℝ) = -1 + 1 by norm_num]
    apply compares_ofCovariant GS.eulerCompatible_Gm.good
    intro S hs
    rw [neg_add_cancel]
    exact euler_torus B hs
  circle := by
    rw [circleEuler_eq gaussian_reverse, machine_raw,
      show (0 : ℝ) = -1 + 1 by norm_num]
    apply compares_ofCovariant gaussian_good
    intro S hs
    rw [neg_add_cancel]
    exact euler_gaussian B hs
  central A ha := center_av B ha.av
  central_summand A ha := center_summand B ha.av

end BSD.P5.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
