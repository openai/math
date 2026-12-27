module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Enroll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerSmooth

/-!
# Periods of global forms

Computing comparisons in terms of smooth periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Common
open scoped BSD.Common.Analytic

namespace BSD.Plate

variable {R : Type} [CommRing R]

lemma Sm.fromGlob_injective (X) : Function.Injective (Sm.fromGlob.app X) :=
  X.stage.deRham.injective_η.Γ.comp X.stage.dRToΓ_bijective.injective

namespace Dia

variable (D : Dia (QP R)) (r : R →+* ℂ)

/-- Agreement of representatives after comparison to the smooth theory. -/
def CoRegisters (x : D.eval (Alg R)) (y : (D.map (Alg.stage r)).eval Glob) : Prop :=
  (Alg.toSmooth r).eval D x = Sm.fromGlob.eval _ y

variable {D r} {x : D.eval (Alg R)} {y : (D.map (Alg.stage r)).eval Glob}

lemma CoRegisters.cycle (h : D.CoRegisters r x y) (hx : (D.eval (Alg R)).Cycle x) :
    ((D.map (Alg.stage r)).eval Glob).Cycle y := by
  rw [DG.cycle_iff]
  apply Sm.fromGlob.eval_injective _ (fun _ => Sm.fromGlob_injective _)
  unfold CoRegisters at h
  rw [map_zero, ← DG.Hom.d_apply₀, ← h]
  exact DG.Hom.cycle _ hx

lemma CoRegisters.per (h : D.CoRegisters r x y) (hx : (D.eval (Alg R)).Cycle x) :
    D.per r ((D.eval (Alg R)).cl x hx) =
      (D.map (Alg.stage r)).globPer (((D.map (Alg.stage r)).eval Glob).cl y (h.cycle hx)) :=
  D.per_glob r hx _ h

end Dia

namespace QP

variable {X Y : QP R} (r : R →+* ℂ)

/-- Strict-stage slice in the global forms theory. -/
def sliceGlob (α : X.Raw) (h : X.Valid α) :
    Glob.obj ((Alg.stage r).obj X) :=
  ⟨(X.bc r).slice (.id ℂ) (X.rawBC r α),
    fun x => (h.bc r ⟨_,x⟩).good_slice_alg⟩

variable {α : X.Raw} (h : X.Valid α)

lemma coRegisters_enroll :
    (Dia.of X).CoRegisters r (X.enroll α h) (sliceGlob r α h) :=
  toSmooth_enroll h r

variable (j : Y ⟶ X)

lemma coRegisters_enroll_pair :
    (Dia.pair j).CoRegisters r (X.enroll α h, 0) (sliceGlob r α h, 0) :=
  Prod.ext (toSmooth_enroll h r)
    ((map_zero ((Alg.toSmooth r).app Y)).trans (map_zero (Sm.fromGlob.app _)).symm)

lemma deg_enroll_pair {i} (hd : X.Deg i α) :
    ((Dia.pair j).eval (Alg R)).Deg i (X.enroll α h, 0) :=
  Prod.ext (X.deg_enroll h hd) (map_zero (((Alg R).obj Y).part (i - 1)))

lemma cycle_enroll_pair (hd : X.d α = 0) (hj : j.raw α = 0) :
    ((Dia.pair j).eval (Alg R)).Cycle (X.enroll α h, 0) := by
  refine Prod.ext (X.cycle_enroll h hd) ?_
  change (Alg R).pull j (X.enroll α h) - ((Alg R).obj Y).d 0 = 0
  rw [pull_enroll, map_zero, sub_zero, ← enroll_zero]
  exact Y.enroll_congr _ _ hj

lemma per_enroll_base (hd : X.d α = 0) :
    X.per r (((Alg R).obj X).cl (X.enroll α h) (X.cycle_enroll h hd)) =
      ((X.bc r).scene (.id ℂ)).period
        ((X.bc r).slice (.id ℂ) (X.rawBC r α)) := by
  have hx := X.cycle_enroll h hd
  have e := coRegisters_enroll r h
  refine (e.per hx).trans ?_
  exact (Stage.period_val ((X.bc r).scene (.id ℂ)).toStage
    (x := sliceGlob r α h) (e.cycle hx)).symm

lemma per_enroll (hd : X.d α = 0) :
    X.per r (((Alg R).obj X).cl (X.enroll α h) (X.cycle_enroll h hd)) =
      (X.scene r).period (X.slice r α) :=
  per_enroll_base r h hd

end QP

lemma Theory.Route.ev_map_pair {C E : Type*} [Category* C] [Category* E]
    {T U : Theory E} (p : T.Route U)
    {X Y : C} (j : Y ⟶ X) (F : C ⥤ E) :
    p.ev ((Dia.pair j).map F) = p.ev (Dia.pair (F.map j)) := by
  apply DG.Hom.ext
  intro x
  have h := p.natural (Dia.mapPairIso j F).hom x
  rw [Dia.ev_mapPairIso, Dia.ev_mapPairIso] at h
  exact h

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
