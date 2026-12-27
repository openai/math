module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg.PerBCImpl

/-!
# Algebraic period isomorphism

* Algebraic to Betti period exhibits extension of scalars over
  fields embedded in ℂ, also more generally at a flat point of a
  good base.
* Extension of scalars for algebraic de Rham and log version.
* Restriction from log to interior isomorphism.

See PerBCImpl for the isomorphisms throughout the ladder of comparisons.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function

variable {R S : Type} [CommRing R] [CommRing S]
  {K : Type} [Field K]

namespace Dia

section Good

variable [GoodBase R] [GoodBase S]

lemma per_bc_of_flat (D : Dia (QP R)) (r : R →+* ℂ) (hr : r.Flat) :
    (D.per r).BC r := by
  exact Alg.period_bc_route r hr D

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg.bc_eval_qbc (a : R →+* S) (ha : a.Flat) (D : Dia (QP R)) :
    ((Alg.bc a).eval D).QBC a := by
  exact (Alg.bc a).eval_qbc D ha (fun _ => Alg.bc_qbc a ha _)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgLog.bc_eval_qbc (a : R →+* S) (ha : a.Flat) (C : Dia (SNC R)) :
    ((AlgLog.bc a).eval C).QBC a := by
  exact (AlgLog.bc a).eval_qbc C ha (fun _ => AlgLog.bc_qbc a ha _)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgLog.restrict_eval_qi (C : Dia (SNC R)) :
    ((AlgLog.restrict R).eval C).QI := by
  exact (AlgLog.restrict R).eval_qi C (fun _ => AlgLog.restrict_qi _)

theorem extDR_bc (D : Dia (QP R)) (a : R →+* S) (ha : a.Flat) :
    (D.extDR a).BC a :=
  (Alg.bc_eval_qbc a ha D).bc

theorem extLogDR_bc (C : Dia (SNC R)) (a : R →+* S) (ha : a.Flat) :
    (C.extLogDR a).BC a :=
  (AlgLog.bc_eval_qbc a ha C).bc

theorem fromLog_bijective (C : Dia (SNC R)) : Bijective C.fromLog :=
  AlgLog.restrict_eval_qi C

end Good

/-- Algebraic period isomorphism. -/
theorem per_bc (D : Dia (QP K)) (r : K →+* ℂ) : (D.per r).BC r := by
  let := GoodBase.of_field r
  exact D.per_bc_of_flat r (field_flat r)

theorem per_injective (D : Dia (QP K)) (r : K →+* ℂ) : Injective (D.per r) :=
  (D.per_bc r).injective (field_faithfullyFlat r)

theorem per_bijective (D : Dia (QP K)) (r : K →+* ℂ) (hr : Bijective r) :
    Bijective (D.per r) :=
  (D.per_bc r).bijective hr

theorem per_id_bijective (D : Dia (QP ℂ)) : Bijective (D.per (.id ℂ)) :=
  D.per_bijective _ bijective_id

end Dia

theorem Alg.period_id_bijective : (Alg.period (.id ℂ)).Bijective :=
  Dia.per_id_bijective

namespace QP

theorem extDR_bc [GoodBase R] [GoodBase S] (X : QP R) (a : R →+* S) (ha : a.Flat) :
    (X.extDR a).BC a :=
  (Dia.of X).extDR_bc a ha

theorem per_bc_of_flat [GoodBase R] (X : QP R) (r : R →+* ℂ) (hr : r.Flat) :
    (X.per r).BC r :=
  (Dia.of X).per_bc_of_flat r hr

theorem per_bc (X : QP K) (r : K →+* ℂ) : (X.per r).BC r :=
  (Dia.of X).per_bc r

theorem per_injective (X : QP K) (r : K →+* ℂ) : Injective (X.per r) :=
  (X.per_bc r).injective (field_faithfullyFlat r)

theorem per_bijective (X : QP K) (r : K →+* ℂ) (hr : Bijective r) :
    Bijective (X.per r) :=
  (X.per_bc r).bijective hr

theorem per_id_bijective (X : QP ℂ) : Bijective (X.per (.id ℂ)) :=
  X.per_bijective _ bijective_id

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
