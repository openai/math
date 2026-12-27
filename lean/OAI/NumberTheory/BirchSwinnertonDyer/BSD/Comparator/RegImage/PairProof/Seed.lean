module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Loop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.PairProof.Extraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Parcel

/-!
# Polarization calibration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Plate BSDSpec.RegImage

namespace PairProof

open RdAux Sing Mesh
open scoped Common.Analytic

private theorem via_raw (X : StageCat) (v : (Sing.Betti X ℚ).slice 1) :
    ∃ z : Leaf (Sing.SmRaw X.stage ℚ) 1,
      Sm.bridge ℚ (.of X) z.cl = v.val ∧
      ∀ (x : X) (p : Path x x),
        let c := fun t : Sing.Box 1 => p (t 0)
        SmoothCube X.stage c →
        look (smShape X.stage) 1 z.val c = evalLoop (.mk p) v.val := by
  obtain ⟨a,da,ea⟩ := (q X ℚ).H.lift_deg₀ v.2 ((q_qi X ℚ).surjective v.val)
  obtain ⟨z,rfl⟩ := Leaf.cl_surj a da
  refine ⟨z.map (toSmRaw X.stage ℚ), (Sm.bridge_iff ..).mpr ?_, ?_⟩
  · rw [←ea,Leaf.cl_map]
    change (smQ X.stage ℚ).H _ = (toSm X.stage ℚ).H _
    rw [Leaf.cl, DG.Hom.H_cl,DG.Hom.H_cl,DG.Hom.H_cl,DG.Hom.H_cl]
    exact DG.cl_congr (toSm_q _ _).symm
  · intro x p c hc
    rw [← ea, Leaf.cl, DG.Hom.H_cl, evalLoop_cl, evalPath_q p z.cycle]
    refine (look_good _ _ ⟨c,hc⟩).trans ?_
    change Sing.Shape.rPull (sm_forget X.stage) ℚ z.val _ = _
    rw [Sing.Shape.rPull_apply,Sing.Shape.mapCh_gen]
    rfl

variable (E : EC ℚ)
local notation "C" => E.qp.cordOne.space
local notation "D" => over (Dia.of E.qp)
local notation "S" => models.singular inc ℚ
local notation "here" => arch (placeQ ())

open P6.SampleSpec _root_.Matrix Matrix

theorem seeds :
    ∃ b : BSDSpec.Ports.Betti (profile E.cof) atlas.j E.spec,
    UsesBasis E b ∧
    ∃ g : C → Page D inc ℚ 1,
      (∀ v, value (g v) = v.val) ∧
      ∀ ε : ℚ, ε * ε = 1 →
          Polarization.Calibrated b (space_nice E.qp) S (ε • E.luff.castInt ℚ)
            (fun x => (g (rep E ε x)).val) := by
  obtain ⟨b,hb⟩ := loops E
  choose g hg hg' using via_raw ((Sm.lens here).obj E.qp)
  refine ⟨b,hb,g,hg,fun ε hε => ?_⟩
  have aux (i : E.cofShape) :
      (Reader.geo (.ofPoints E.spec)).SmoothCube _ (Polarization.loop b i) ∧
      ∀ v : C, (S).eval (Reader.Geo (.ofPoints E.spec) (space_nice E.qp)) 1
        (g v).val (Polarization.loop b i) = E.skim here ℚ v.val i := by
    obtain ⟨p,hp,ep,tp⟩ := hb (Pi.single i 1) here
    have e : Polarization.loop b i = fun t => p (t 0) := funext fun t => (tp _).symm
    rw [e]
    refine ⟨(Sm.plots inc (E.qp.bc (algebraMap ℚ Ω)) _ _).mpr hp,fun v => ?_⟩
    rw [E.skim_apply, ← ep]
    exact hg' v _ p hp
  refine ⟨fun i => (aux i).1,fun v => ⟨(g _).deg,(g _).cycle⟩,fun v => ?_⟩
  refine (congrArg ((ε • E.luff.castInt ℚ).mulVec) (funext fun i => (aux i).2 (rep E ε v))).trans ?_
  rw [Matrix.smul_mulVec, ← E.fetch_apply,
    ← E.fetchEquiv_apply]
  change ε • (E.fetchEquiv here ℚ) (ε • (E.fetchEquiv here ℚ).symm v) = v
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_smul, hε, one_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.PairProof
