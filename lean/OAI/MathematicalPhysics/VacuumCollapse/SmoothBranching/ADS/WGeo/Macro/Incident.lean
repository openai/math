module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.KRays
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm

/-!
# Transfer incident twistors through the phase ambiguity

Given a K label reading the point of a real family of rays (at time zero),
it reads **any** real incident twistor up to a choice of phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc Ray Pack Delay
open scoped Matrix FastInstances FastInstances.Normed

private lemma label_bound (z : Tw) : ‖z‖ ≤ rtEnergy z + 1 := by
  rw [Prod.norm_def, rtEnergy, ← rad_sq, ← rad_sq]
  refine max_le ((norm_le_rad _).trans ?_) ((norm_le_rad _).trans ?_)
  · nlinarith only [sq_nonneg (rad z.1-2), sq_nonneg (rad z.2)]
  · nlinarith only [sq_nonneg (rad z.2-2), sq_nonneg (rad z.1)]

variable [Zoom]

lemma erg_twice {z : Sp} (h : z ⬝ᵥ z = 1) :
    erg ((2 : K) • z) = 1 := by
  rw [erg, smul_dotProduct, dotProduct_smul, h]
  norm_num

/-- The unit spinor identity needed in the delay reading. -/
lemma mom_spec (n : KS2) :
    let z := (2 : K) • momUnit n
    z ≠ 0 ∧ erg z = 1 ∧ Pack.dir z = n := by
  obtain ⟨hd, h⟩ := momUnit_spec n
  exact ⟨erg_pos.mp (by rw [erg_twice h]; exact zero_lt_one), erg_twice h,
    (Pack.dir_smul (by norm_num) _).trans hd⟩

@[expose]
def labelled (Z : Zond) (p : Hy Point) : Prop :=
  KValid Z ∧ Reads (kRay Z 0) p

lemma incident_of [KRaysAPI] [RaysAPI] {Z : Zond} {p : Hy Point}
    (h : labelled Z p) {a : Hy Tw} (ha : Ev (OnRay a 0 p)) :
    ∃ c : K, Reads (twPhase c Z) a := by
  have n := krad_pos_iff.mpr (kRay_ne h.1 0)
  have g := h.2.snd.krad
  have m : Moderate ‖a‖ := by
    apply (g.moderate.add (Moderate.const 1)).of_bound
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    exact ha.mono fun f => f.energy.symm ▸ label_bound a
  obtain ⟨W, hw⟩ : ∃ W : Zond, Reads W a := m.exists_norm_value
  have wh := twHorizontal_of_reads hw (ha.mono fun f => f.valid.1)
  have we := (reads_twEnergy hw).eq g (ha.mono fun f => f.energy.symm)
  have wv : KValid W := by
    refine ⟨wh, ?_⟩
    intro e
    apply n.ne'
    rw [← we, e, twEnergy]
    simp [erg]
  have id := (reads_kRay wv hw .zero).eq h.2 (ha.mono fun f => f.eq)
  obtain ⟨c, hc⟩ := kRay_unique h.1 wv id.symm
  exact ⟨c, hc ▸ hw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro
