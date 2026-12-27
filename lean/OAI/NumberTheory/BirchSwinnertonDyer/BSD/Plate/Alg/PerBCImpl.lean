module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg.PerComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap

/-!
# Algebraic period isomorphism

Proof and more detailed comparison results.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K]

namespace Alg

/-- Algebraic de Rham comparison over ℂ for single varieties. Via
compactification, algebraic and holomorphic logarithmic comparison,
and GAGA on logarithmic forms. -/
theorem toHol_qi_unrestricted (X : QP ℂ) : (toHol.app X).QI := by
  obtain ⟨W⟩ := (inferInstance : Nonempty X.Wrap)
  let P := W.snc
  apply (AlgLog.restrict_qi P).comp_right_iff.mp
  have e := congrArg (fun f => f.app P) AlgLog.toHol_restrict
  simp only [Theory.Hom.comp_app] at e
  change (toHol.app X).comp _ = _ at e
  rw [e]
  exact (HolLog.restrict_qi P).comp (AlgLog.toHol_qi P)

theorem toSmooth_qi (X : QP ℂ) :
    ((toSmooth (.id ℂ)).app X).QI := by
  rw [toSmooth_id, Theory.Hom.comp_app]
  exact (HolDR.toSmooth_qi X).comp (toHol_qi_unrestricted X)

theorem toSmooth_qbc_of_flat [GoodBase R] (r : R →+* ℂ) (hr : r.Flat) (X : QP R) :
    ((toSmooth r).app X).QBC r := by
  have q := (toSmooth_qi (X.bc r)).qbc (toSmooth_semilinear _ (X.bc r))
  have e : (toSmooth r).app X = ((toSmooth (.id ℂ)).app (X.bc r)).comp ((bc r).app X) :=
    congrArg (fun f => f.app X) (toSmooth_comp r (.id ℂ))
  rw [e]
  exact without_expected_type q.comp (bc_qbc r hr X)

theorem toSmooth_qbc (r : K →+* ℂ) (X : QP K) :
    ((toSmooth r).app X).QBC r := by
  let := GoodBase.of_field r
  exact toSmooth_qbc_of_flat r (field_flat r) X

theorem toHol_eval_qi (D : Dia (QP ℂ)) : (toHol.eval D).QI :=
  toHol.eval_qi D (fun _ => toHol_qi_unrestricted _)

theorem toSmooth_eval_qi (D : Dia (QP ℂ)) : ((toSmooth (.id ℂ)).eval D).QI :=
  (toSmooth _).eval_qi D (fun _ => toSmooth_qi _)

theorem toSmooth_eval_qbc_of_flat [GoodBase R] (r : R →+* ℂ) (hr : r.Flat) (D : Dia (QP R)) :
    ((toSmooth r).eval D).QBC r :=
  (toSmooth r).eval_qbc D hr (fun _ => toSmooth_qbc_of_flat r hr _)

theorem toSmooth_eval_qbc (r : K →+* ℂ) (D : Dia (QP K)) :
    ((toSmooth r).eval D).QBC r := by
  let := GoodBase.of_field r
  exact toSmooth_eval_qbc_of_flat r (field_flat r) D

theorem period_bc_route [GoodBase R] (r : R →+* ℂ) (hr : r.Flat) :
    (period r).BC r := by
  have f : (toSmooth r).route.BC r := fun D => (toSmooth_eval_qbc_of_flat r hr D).bc
  have g : Sm.period.BC (.id ℂ) :=
    Sm.period_linear.bc_of_bijective Function.surjective_id Sm.period_bijective
  rw [period_eq]
  exact without_expected_type (g.pre (stage r)).comp f

end Alg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
