module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BridgePeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PD
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-!
Class and pairing of the period-dual form.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing _root_.Matrix Matrix Module
open scoped BSD.Common.Analytic

namespace BSD.Common.EC
open GS

public noncomputable section

variable (E : EC ℚ) (b : ℚ →+* ℂ) (y : E.cofShape → ℤ)

lemma holds_flageta : (E.space.scene b).Holds (E.flageta b y) :=
  ⟨E.good_flageta b y,E.d_flageta b y⟩


lemma evalLoop_period_flageta (x) :
    evalLoop (E.perLoop b x) ((E.space.scene b).period (E.flageta b y)) =
      (↑(y ⬝ᵥ E.luff *ᵥ x):ℂ) := by
  refine (evalLoop_period (E.hol_expB b).smooth (E.holds_flageta b y)
    (E.smooth_bend_sheer y) (E.pull_expB_flageta b y)
    (map_zero (E.expB b)) (E.expB_perZ b x) (.mk (Path.segment _ _))).trans ?_
  rw [bend_sheer_perZ, map_zero, bend_zero,Complex.ofReal_zero,sub_zero,
    Complex.ofReal_intCast]

lemma period_flageta :
    (E.space.scene b).period (E.flageta b y) =
      E.port b ℂ (Int.castRingHom ℂ ∘ y) := by
  apply E.skim_ext b
    (Stage.period_deg _ (E.holds_flageta b y) (E.deg_flageta b y))
    (E.deg_port ..)
  ext i
  rw [skim_apply, skim_apply,evalLoop_period_flageta]
  erw [← E.bCoeff_port b (Int.castRingHom ℂ).toAddMonoidHom y,
    evalLoop_bCoeff,evalLoop_port_int]
  rfl

lemma fetch_period_flageta :
    E.fetch b ℂ ((E.space.scene b).period (E.flageta b y)) =
      Int.castRingHom ℂ ∘ y := by
  rw [period_flageta,fetch_port]


lemma integral_flageta {ω} (hω : (E.space.scene b).Holds ω) :
    (E.space.scene b).integral (ω * E.flageta b y) =
      evalLoop (E.perLoop b y) ((E.space.scene b).period ω) := by
  have dim : ∀ x, (E.space.scene b).dim x = finrank ℝ (E.LieOver ℂ) := by
    intro x
    obtain ⟨z,rfl⟩ := E.expB_surjective b x
    obtain ⟨g,hg⟩ := E.localIso_expB b z
    exact hg.toLocalIso.dim_eq.symm.trans (Stage.dim_room z)
  have : CompactSpace (E.space.pt b) := inferInstanceAs (CompactSpace (E.pt b))
  rw [Scene.integral,
    ← (E.space.scene b).orientation.classic_period dim (hω.mul (E.holds_flageta b y)),
    Stage.period_mul _ hω (E.holds_flageta b y), period_flageta]
  erw [classic_port, evalLoop_perLoop', dotProduct_comm]

lemma integral_flageta_primitive {ω} (hω : (E.space.scene b).Holds ω)
    {f} (hf : (Room (E.LieOver ℂ)).Smooth (Room ℂ) f)
    (h : (Room (E.LieOver ℂ)).pull (E.space.scene b).toStage (E.expB b) ω =
      (Room (E.LieOver ℂ)).df f) :
    (E.space.scene b).integral (ω * E.flageta b y) =
      f (E.perZ y) - f 0 := by
  rw [E.integral_flageta b y hω]
  exact evalLoop_period (E.hol_expB b).smooth hω hf h
    (map_zero (E.expB b)) (E.expB_perZ b y) (.mk (Path.segment _ _))

lemma pull_expB_ensign (ℓ : Dual ℚ E.Lie) :
    (Room (E.LieOver ℂ)).pull (E.space.scene b).toStage (E.expB b)
        ((E.bc b).ensign (E.lieDualBC b ℓ)) =
      (Room (E.LieOver ℂ)).df (E.lieDualOver ℂ ℓ) := by
  rw [Subsingleton.elim b (algebraMap ℚ ℂ), expB_algebraMap_hom]
  exact (E.bc _).pull_exp_ensign (E.lieDualOver ℂ ℓ)

lemma integral_ensign_flageta (ℓ : Dual ℚ E.Lie) :
    (E.space.scene b).integral
      ((show (E.space.scene b).Form from (E.bc b).ensign (E.lieDualBC b ℓ)) *
        E.flageta b y) =
      E.lieDualOver ℂ ℓ (E.perZ y) := by
  refine (E.integral_flageta_primitive b y
    ((E.bc b).holds_ensign _) (Scene.hol_linear _).smooth
    (E.pull_expB_ensign b ℓ)).trans ?_
  rw [map_zero, sub_zero]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
