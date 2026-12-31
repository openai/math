module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ObsFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ShelfLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WireBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! # Validity of the observation frame -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open Filter ULPlan

universe u

variable {I : Type} (c : Clock I)
  {C : Ac.{u}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
  [Serre.Available.{u}] (J : Ribbon C) (hJ : Tempered J)

private theorem obs_law : (obs c J hJ).Law where
  map_congr he := by
    dsimp only [obs]
    exact map_congr_ae _ _ _ (he.mono fun _ hi => congrArg _ hi)
  map_off h m := by
    dsimp only [obs]
    rw [← (watchPlan c C).map_zero]
    apply map_congr_ae
    exact ((Ultrafilter.eventually_not (f := c.U.ultra)).mpr h).mono fun i hi =>
      shelfMap_off J i hi _
  map_id X := by
    dsimp only [obs]
    rw [← (watchPlan c C).map_aid]
    exact ULPlan.map_congr _ _ _ fun i => shelfMap_id J i X
  map_seq h _ m n := by
    dsimp only [obs]
    rw [← ULPlan.map_seq]
    exact map_congr_ae _ _ _ (h.mono fun i hi => shelfMap_seq J i hi m n)
  map_add m n := by
    dsimp only [obs]
    rw [← ULPlan.map_add]
    exact ULPlan.map_congr _ _ _ fun i => shelfMap_add J i _ _ _ _
  mul_nat h k m n := by
    dsimp only [obs, ULPlan.iso]
    rw [← map_tensor, ← ULPlan.map_seq, ← ULPlan.map_seq]
    exact map_congr_ae _ _ _ ((h.and k).mono fun i hi => shelfMul_nat J i hi.1 hi.2 m n)
  assoc X Y Z := by
    dsimp only [obs, move, ULPlan.iso]
    rw [← map_whiskerLeft, ← map_whiskerRight, ← (watchPlan c C).map_tAssoc_hom]
    simp only [← ULPlan.map_seq]
    exact ULPlan.map_congr _ _ _ fun i => shelfMul_assoc J i X Y Z
  braid X Y := by
    dsimp only [obs, move, ULPlan.iso]
    rw [← (watchPlan c C).map_tBraid_hom]
    simp only [← ULPlan.map_seq]
    exact ULPlan.map_congr _ _ _ fun i => shelfMul_braid J i X Y
  lunit X := by
    dsimp only [obs, move, ULPlan.iso]
    rw [← map_whiskerRight, ← (watchPlan c C).map_tLUnit_hom]
    simp only [← ULPlan.map_seq]
    exact ULPlan.map_congr _ _ _ fun i => shelfMul_lunit J i X
  runit X := by
    dsimp only [obs, move, ULPlan.iso]
    rw [← map_whiskerLeft, ← (watchPlan c C).map_tRUnit_hom]
    simp only [← ULPlan.map_seq]
    exact ULPlan.map_congr _ _ _ fun i => shelfMul_runit J i X

public theorem obs_valid : (obs c J hJ).Valid :=
  (obs_law c J hJ).valid fun X =>
    tendsto_nhds_unique (c.U.ranked_transfers _ _)
      (X.tendsto_mass.congr fun i => (length_shelf c J hJ X i).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
