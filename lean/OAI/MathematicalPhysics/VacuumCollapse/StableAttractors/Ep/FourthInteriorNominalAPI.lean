module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorNominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLawProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInjAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Nominal linearity on the wide wedge

A direct proof (operator formula with variable settings,
plus injection and frame jumps). See Interior.Feedback for a separate
full-cylinder forward argument, splitting off the local wave part, with
modulation, costs and causality. This wedge version is available without
any of the inversion implementation beyond readings and basic tools.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

open Fourth.I

/-- Algebraic properties of the nominal residual, without invoking any solve. -/
structure NominalLinear [Epoch] (d : SView) : Prop where
  add {u v : ℋ XState} : d.Cap 2 u → d.Cap 2 v →
    d.Null (nominal (u + v) - (nominal u + nominal v))
  smul {u : ℋ XState} {r : ℋ ℝ} : d.Cap 2 u → K.Modt r →
    d.Null (nominal (r • u) - r • nominal u)

theorem nominalLinear :
    Usually (∀ γ : ℋ ℝ, Weight γ → NominalLinear (wedS 50 γ)) := /-impl-/ by
  generic e =>
    have s := demand% sensors 1 zero_lt_one
    have fire : InjectSpec shot := demand% injectSpec
    have step : FrameSpec jump := demand% frameSpec
    have : Ground := ⟨demand% Ep.wedges⟩
    intro γ wt
    have w50 : (wed 50 γ).Sub (full 50 γ) := Ground.wedges.wed_subset at50
    constructor
    · intro u v hu hv
      have p := hu.restrict wed20_subS
      have q := hv.restrict wed20_subS
      constructor
      · refine ((s.varF_add wed20_sub hu.h hv.h u.M v.M).sub
          ((fire.add wt p q).restrict w50)).congr ?_
        evt []
        change varF (u.h+v.h) (u.M+v.M) - _ - _ = varF (u.h+v.h) (u.M+v.M) - _ - _
        rw [sub_sub_sub_comm, add_sub_add_comm]
        rfl
      · exact step.add wt p q
      · refine View.Tiny.zero.congr ?_
        evt [s.scale_add p.h q.h] with h
        change 0 = ((u.M+v.M) - scaleCoeff (u.h+v.h)) - _
        rw [h, add_sub_add_comm]
        exact (sub_self _).symm
    · intro u r hu hr
      have p := hu.restrict wed20_subS
      constructor
      · have b : (wed 50 γ).Null (shot (r • u) - r • shot u) :=
          (fire.modulate wt wt (constant_modulator γ hr) p).restrict w50
        refine b.neg.congr ?_
        evt [s.scene] with S
        change -_ = varF (r • u.h) (r • u.M) - _ - r • (varF _ _ - _)
        rw [S.varF_smul, smul_sub, sub_sub_sub_comm, sub_self, zero_sub]
      · exact step.modulate wt wt (constant_modulator γ hr) p
      · refine View.Tiny.zero.congr ?_
        evt []
        change 0 = (r • u.M - scaleCoeff (r • u.h)) - r • _
        rw [scaleCoeff_smul, ← smul_sub]
        exact (sub_self _).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
