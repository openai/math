module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LiftWorkshop

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.WorkshopInternal
import OAI.NumberTheory.BirchSwinnertonDyer.BiHeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormContinuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LogNormUnique

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common CategoryTheory LiftChart
open scoped Analytic

private lemma realLog {A : GS ℚ} [A.IsAV] (M : Biext A A)
    (l : (M.obj (algebraMap ℚ ℝ)).E → ℝ) :
    RealLog M.spec l ↔ l = M.logNorm (algebraMap ℚ ℝ) := by
  let f := algebraMap ℚ ℝ
  constructor
  · intro h
    have c : Continuous l := (Sch.continuous_iff_plotEval (X := M.space) l).mpr
      (fun x => h.continuous x (fun t => (ContinuousMap.evalAlgHom ℝ ℝ t).toRingHom)
        (fun _ => rfl) (fun a => a.continuous))
    exact (M.bc f).existsUnique_isLogNorm.unique
      (M.isLogNorm_of_continuous c h.scale h.horizontal h.vertical) (M.isLogNorm_logNorm f)
  · rintro rfl
    exact ⟨M.logNorm_smul f,M.logNorm_h_add f,M.logNorm_v_add f,fun x i h hc =>
      (M.continuous_logNorm f).comp
        (Sch.continuous_family (X := M.space) x i h hc)⟩

theorem liftWorkshop : LiftWorkshop := by
  intro X hX
  let A := hX.av
  constructor
  · intro M
    obtain ⟨M,rfl⟩ := Biext.spec_surjective (G := A.toGS) (H := A.toGS) M
    exact ⟨_,(realLog M _).mpr rfl,fun _ => (realLog M _).mp⟩
  intro P r y m
  obtain ⟨P,rfl⟩ := Biext.spec_surjective (G := A.toGS) (H := A.toGS) P
  constructor
  · intro hs hk
    obtain ⟨C,h,a,b⟩ := LiftFile.workshop ((P.spec_symmetric (𝟙 _)).mp hs)
      ((A.spec_killsComponents_iff m).mp hk) y
    refine ⟨C.spec,(C.spec_covers P y m).mpr h, C.spec_neron.mpr a, fun q g => ?_⟩
    let v := ratPlace q
    exact (C.spec_good q).mpr (b q ((extends_spec A v
      ⟨v.Completion,v.p,v.dense,v.norm_le_one_iff⟩).mp g))
  · intro C
    obtain ⟨C,rfl⟩ := LiftFile.spec_surjective (A := A.toGS) C
    intro h l hl i j
    obtain rfl := (realLog C.M l).mp hl
    rw [P.spec_height]
    exact ((C.spec_covers P y m).mp h).log_height C i j

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
