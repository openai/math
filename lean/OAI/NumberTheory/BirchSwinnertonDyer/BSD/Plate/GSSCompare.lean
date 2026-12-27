module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.IntegrationSheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Flexible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-!
# Comparison of smooth cubes by derived sections

Smooth and ordinary cubical chains compute the same homology for stages
(manifolds). This follows by duality from a comparison of derived
sections.
-/

open Sing _root_.Topology Topology TopologicalSpace

namespace Sing

variable {X : Type} [TopologicalSpace X] (A : Stage X)
  (M : Type) [AddCommGroup M]

theorem SmCoSheaf.flexible (P : Set X → Prop) : (SmCoSheaf A M).Flexible P :=
  have := A.metrizableSpace
  fun {v} _ => Shape.sheaf_res_surjective (smShape A) M v

theorem SmCoSheaf.flabby : (SmCoSheaf A M).Flabby :=
  SmCoSheaf.flexible A M _

open Shape

/-- Restriction is a quasi-isomorphism. -/
theorem toSm_qi : (toSm A M).QI := by
  have := A.metrizableSpace
  have := A.openLC
  have hu : ∀ x, (sPull (sm_cforget A) M x).QI := fun _ =>
    sPull_qi (sm_cforget A) (sm_sCnst_qi _ _ _) (CoSheaf.cnst_qi _ _)
  have hv : (sPull (sm_cforget A) M).Γ.QI := by
    have hr : (CoSheaf X M).Flabby := fun {v} _ => CoSheaf.res_surjective v M
    exact Sheaf.Map.QI.Γ_flabby hu hr (SmCoSheaf.flabby A M)
  exact (DG.qi_iff_of_square ((space X).toΓ M) ((smShape A).toΓ M)
    (fun x => (sPull_toΓ (sm_cforget A) x).symm)
    (DG.Hom.qi_of_bijective _ (toΓ_bijective _ _))
    (DG.Hom.qi_of_bijective _ (toΓ_bijective _ _))).mpr hv

theorem toSmRaw_qi : (toSmRaw A M).QI :=
  (Shape.cPull_qi_iff (sm_forget A) (space_map continuous_id) (sm_cforget A) M).mp (toSm_qi A M)

/-- Forgetting smoothness induces an isomorphism on integral homology. -/
theorem forgetCh_qi : (forgetCh A).QI :=
  DG.Hom.qi_of_dual_map (forgetCh A) fun N _ => toSmRaw_qi A N

variable {M}

theorem exists_smCh (z : (Ch X).H) :
    ∃ x, ∃ hx : (SmCh A).Cycle x,
      (Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx) = z := by
  obtain ⟨x,rfl⟩ := (forgetCh_qi A).2 z
  obtain ⟨x,hx,rfl⟩ := DG.exists_cl _ x
  exact ⟨x,hx, ((forgetCh A).H_cl x hx).symm⟩

theorem exists_smRaw_lift (a : SmRaw A M) (ha : (SmRaw A M).Cycle a) :
    ∃ b, (Raw X M).Cycle b ∧ toSmRaw A M b = a := by
  obtain ⟨x,hx⟩ := (toSmRaw_qi A M).2 ((SmRaw A M).cl a ha)
  obtain ⟨b,hb,rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl, DG.cl_eq] at hx
  obtain ⟨y,h⟩ := hx
  obtain ⟨c,rfl⟩ := toSmRaw_surjective A M y
  refine ⟨b - (Raw X M).d c, hb.sub (DG.cycle_d ..), ?_⟩
  rw [map_sub, ← DG.Hom.d_apply₀, h, sub_sub_cancel]

theorem exists_smCh_deg {z : (Ch X).H} {i} (hz : (Ch X).H.Deg i z) :
    ∃ x, ∃ hx : (SmCh A).Cycle x, (SmCh A).Deg i x ∧
      (Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx) = z := by
  obtain ⟨x,hx,rfl⟩ := exists_smCh A z
  refine ⟨_, hx.part i, DG.deg_part _ i x, ?_⟩
  unfold DG.Deg at hz
  simp only [DG.part_cl, DG.Hom.part_apply₀] at hz
  exact hz

variable {A}

theorem bEval_smQ (a : SmRaw A M) (ha : (SmRaw A M).Cycle a)
    (b : Betti X M)
    (h : (toSm A M).H b = (SmCo A M).cl (smQ A M a) ((smQ A M).cycle ha))
    (x) (hx : (SmCh A).Cycle x) :
    bEval X M b ((Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx)) = a x := by
  obtain ⟨c,hc,rfl⟩ := exists_smRaw_lift A a ha
  have : b = bQ X M ((Raw X M).cl c hc) := by
    apply (toSm_qi A M).1
    rw [h, bQ, DG.Hom.H_cl, DG.Hom.H_cl]
    simp only [toSm_q]
  rw [this, bEval_bQ_cl, toSmRaw_apply]

variable (A) [Module ℚ M]

theorem bEval_ext_smCh {b c : Betti X M}
    (h : ∀ x (hx : (SmCh A).Cycle x),
      bEval X M b ((Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx)) =
      bEval X M c ((Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx))) :
    b = c := by
  refine (bEval_bijective_of_rat X M).1 (DFunLike.ext _ _ fun z => ?_)
  obtain ⟨x,hx,rfl⟩ := exists_smCh A z
  exact h x hx

theorem bEval_ext_smCh_deg {b c : Betti X M} {i}
    (hb : (Betti X M).Deg i b) (hc : (Betti X M).Deg i c)
    (h : ∀ x (hx : (SmCh A).Cycle x), (SmCh A).Deg (-i) x →
      bEval X M b ((Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx)) =
      bEval X M c ((Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx))) :
    b = c := by
  refine (bEval_bijective_of_rat X M).1 (DFunLike.ext _ _ fun z => ?_)
  obtain ⟨x,hx,dx,e⟩ := exists_smCh_deg A (DG.deg_part _ (-i) z)
  rw [← ((bEval X M).deg₀ hb).dual_part z, ← ((bEval X M).deg₀ hc).dual_part z, ← e]
  exact h x hx dx

end Sing

variable (M : Type) [AddCommGroup M]

theorem SS.restrict_qi (X : StageCat) : ((SS.restrict M).app X).QI :=
  toSm_qi X.stage M

theorem SmRawTh.restrict_qi (X : StageCat) : ((SmRawTh.restrict M).app X).QI :=
  toSmRaw_qi X.stage M

namespace GSS

theorem fromCS_qi (X : StageCat) : ((fromCS M).app X).QI := by
  rw [fromCS_app]
  exact Sheaf.Map.QI.RΓ (GSSF.cnst_qi M X)

theorem restrict_qi (X : StageCat) : ((restrict M).app X).QI := by
  rw [restrict_app]
  exact Sheaf.Map.QI.RΓ (GSSF.restrict_qi M X)

theorem fromSS_qi (X : StageCat) : ((fromSS M).app X).QI := by
  rw [fromSS_app]
  have h : (SmCoSheaf X.stage M).η.Γ.QI := by
    exact (SmCoSheaf.flabby X.stage M).η
  have := X.stage.metrizableSpace
  exact h.comp
    (DG.Hom.qi_of_bijective _ (Shape.toΓ_bijective (smShape X.stage) M))

end GSS

/-! Integration comparison at the level of sheaf families. -/

theorem Sing.integrateSheaf_qi {X : Type} [TopologicalSpace X] (A : Stage X) :
    (integrateSheaf A).QI := by
  intro x
  apply (A.deRhamUnit_qi x).comp_right_iff.mp
  have : (integrateSheaf A x).comp (A.deRhamUnit x) = (smShape A).sCnst ℂ x :=
    DG.Hom.ext (integrateSheaf_unit A x)
  rw [this]
  exact sm_sCnst_qi A ℂ x

namespace GSSF

/-- Comparison from smooth de Rham to smooth cubes. -/
@[instance_reducible]
def integrate : SmF.Hom (GSSF ℂ) where
  app X := integrateSheaf X.stage
  natural f x _ := integrateSheaf_pull f.smooth x _

theorem integrate_app (X) : integrate.app X = integrateSheaf X.stage := rfl

theorem integrate_linear : integrate.Linear ℂ :=
  fun X => integrateSheaf_linear X.stage

theorem integrate_qi (X) : (integrate.app X).QI :=
  integrateSheaf_qi X.stage

theorem integrate_unit : integrate.comp SmF.unit = cnst ℂ :=
  SheafFamily.Map.ext fun X => integrateSheaf_unit X.stage

theorem integrate_bar :
    integrate.comp SmF.bar = (coeff (starRingEnd ℂ).toAddMonoidHom).comp integrate :=
  SheafFamily.Map.ext fun _ => integrateSheaf_bar

theorem integrate_fromGlob :
    integrate.ΓTh.comp SmF.fromGlob = (toΓ ℂ).comp SS.integrate :=
  Theory.Hom.ext fun _ => integrateSheaf_Γ

end GSSF

/-! The derived integration comparison. -/

namespace GSS

abbrev integrate : Sm.Hom (GSS ℂ) := GSSF.integrate.rTh

theorem integrate_linear : integrate.Linear ℂ := GSSF.integrate_linear.rTh

theorem integrate_app (X) : integrate.app X = (integrateSheaf X.stage).RΓ := rfl

theorem integrate_qi (X) : (integrate.app X).QI :=
  Sheaf.Map.QI.RΓ (GSSF.integrate_qi X)

theorem integrate_unit : integrate.comp Sm.unit = fromCS ℂ :=
  (GSSF.integrate.comp_rTh SmF.unit).symm.trans
    (congrArg SheafFamily.Map.rTh GSSF.integrate_unit)

theorem integrate_bar :
    integrate.comp Sm.bar = (coeff (starRingEnd ℂ).toAddMonoidHom).comp integrate :=
  SheafFamily.Map.rTh_sq GSSF.integrate_bar

theorem integrate_fromGlob :
    integrate.comp Sm.fromGlob = (fromSS ℂ).comp SS.integrate :=
  SheafFamily.Map.rTh_sq_ΓTh GSSF.integrate_fromGlob

end GSS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
