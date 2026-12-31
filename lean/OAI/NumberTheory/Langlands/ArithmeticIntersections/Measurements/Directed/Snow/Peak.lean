module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.MountainAPI.LandAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.PlainAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
public import OAI.CategoryTheory.Langlands.SingularAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor.Push
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Fall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow.Melt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.ObsValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameRank
import OAI.NumberTheory.Langlands.AF.ScalesBasic

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open CategoryTheory.Langlands

public theorem peak [PairAPI.{0}] [KernelAPI] (duel : Junction.PlainTheorem)
    (sing : ∀ (D : Ac.{0}) [Tensor D] [Abel D] [Measured D]
      [LengthComplete D] [TensorMeasured D], SingAPI D) :
    MountainAPI where
  extract := by
    intro _ C _ _ _ _ _ E _ _ _ aur
    obtain ⟨I, c, J, h, D, td, ad, md, ld, tmd, G, e, r, ⟨g⟩⟩ := aur
    let := sing D
    refine fall g ((melt J h).push G) duel ((Frame.obs_valid c J h).push G r)
      ((melt_law J h).push G) ?_

    intro X Y he f
    have s : G.Scales 1 := ⟨e, fun X ↦ (r X).trans (one_mul _).symm, zero_le_one⟩
    simp only [Spindle.Motor.push, TFun.Tie.nor]
    erw [Length.rk_epic_seq _ (IsoA.hom_epic _),
      Length.rk_seq_monic _ _ (IsoA.inv_monic _), s.rk_eq]
    exact melt_rk J h X Y he f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
