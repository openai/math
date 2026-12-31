module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

/-!
# Reading the power scales

These facts about the glider scales work out of the box for any
scenario. They don't need a test because the initial data of the
clock already ties the scales to the world. This also identifies
the two different price regimes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc T T.Glide

variable [Request] [Design] [Forecast] [Block] [Script] [z : Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Price weight on block exponents. -/
def magWt : ℝ := by
  classical
  exact if Desk.Late then 0 else 1

/-- The block scale at the current world. -/
def dial : Hy ℝ := fun [UIdx] => @Block.scale _ _ _ world

theorem dial_pos [UIdx] : 0 < dial :=
  (@Block.tiny _ _ _ world).pos

theorem dial_lt [UIdx] : dial < 1 :=
  (@Block.tiny _ _ _ world).lt_one

/-- Uniform bound, even at world zero. Important to get strict inequalities
after passing to K. -/
theorem dial_le [UIdx] : dial ≤ Real.exp (-1) := by
  rw [← Real.log_le_iff_le_exp dial_pos]
  apply neg_le_neg_iff.mp
  simpa [dial] using (@Block.tiny _ _ _ world).log (Nat.zero_le _)

theorem late_dial (h : Desk.Late) (t : ℝ) (p : ℝ) (hp : p < 0) :
    Ev (dial ^ t < stepR p) := by
  -- Raise both sides of a start bound to a fixed positive power.
  obtain ⟨r,hr,e⟩ : ∃ r : ℝ, 0 < r ∧ -lane.startWt * r ≤ t := by
    refine ⟨(|t|+1)/lane.startWt,div_pos (by positivity) lane.startWt_pos,?_⟩
    rw [neg_mul,mul_div_cancel₀ _ lane.startWt_pos.ne']
    exact (neg_le_neg (le_add_of_nonneg_right zero_le_one)).trans (neg_abs_le t)
  filter_upwards [h.start_lt (p/r) (div_neg_of_neg_of_pos hp hr),point_clock] with i a b
  have v : Desk.here.book.start = dial ^ (-lane.startWt) := b.start
  rw [v] at a
  refine (Real.rpow_le_rpow_of_exponent_ge dial_pos dial_lt.le e).trans_lt ?_
  rw [Real.rpow_mul dial_pos.le]
  refine (Real.rpow_lt_rpow (Real.rpow_nonneg dial_pos.le _) a hr).trans_le ?_
  rw [stepR_eq, ← Real.rpow_mul Zoom.pos.le, div_mul_cancel₀ _ hr.ne', stepR_eq]

theorem early_dial (h : ¬ Desk.Late) (t : ℝ) [i : UIdx] :
    dial ^ t = stepR t := by
  rw [stepR_eq]
  congr 1
  rw [dial, actual h, zoom h]
  rfl

theorem dial_moderate (t : ℝ) : Moderate (dial ^ t) := by
  by_cases h : Desk.Late
  · exact (moderate_stepR _).of_bound (.of_le
      (.of_forall (Real.rpow_nonneg dial_pos.le _))
      ((late_dial h t _ (by norm_num : (-1:ℝ)<0)).mono (fun v => v.le)))
  exact (moderate_stepR t).congr (.of_forall (early_dial h t).symm)

theorem mag_reads (t : ℝ) :
    Reads (mag.pow t) ((@Block.scale _ _ _ world)^t) :=
  (dial_moderate t).reads

theorem mag_reads_dial (t : ℝ) : Reads (mag.pow t) (dial ^ t) := mag_reads t

theorem early_mag_pow (h : ¬ Desk.Late) (t : ℝ) :
    mag.pow t = mon t :=
  (mag_reads_dial t).eq (.mon t) (.of_forall (early_dial h t))

theorem mag_eq (h : ¬ Desk.Late) : mag = .base :=
  congrArg Magnitude.mk (funext (early_mag_pow h))

theorem mag_price (t : ℝ) : Price (magWt * t) (mag.pow t) := by
  by_cases h : Desk.Late
  · rw [magWt,ite_eq_left h,zero_mul]
    apply (mag_reads_dial t).price_raw_iff.mpr
    intro q hq
    filter_upwards [late_dial h t q hq] with i a
    rwa [abs_of_pos (Real.rpow_pos_of_pos dial_pos _)]
  rw [magWt,ite_eq_right h,one_mul,early_mag_pow h]
  exact .mon t

theorem mag_zero : mag.pow 0 = 1 :=
  (mag_reads_dial 0).eq .one (.of_forall (Real.rpow_zero _))

theorem mag_add (t u : ℝ) : mag.pow (t+u) = mag.pow t * mag.pow u :=
  (mag_reads_dial _).eq ((mag_reads_dial t).mul (mag_reads_dial u))
    (.of_forall (Real.rpow_add dial_pos t u))

theorem mag_valid : mag.Valid magWt := by
  have ex (t : ℝ) : ExactPrice (magWt * t) (mag.pow t) := by
    refine ⟨mag_price _,fun g => ?_⟩
    have v := g.mul_price (mag_price (-t))
    rw [← mag_add,add_neg_cancel,mag_zero,mul_neg,add_neg_cancel] at v
    exact ExactPrice.one.low v
  have pos (t : ℝ) : 0 < mag.pow t :=
    ((mag_reads_dial t).nonneg (.of_forall (Real.rpow_nonneg dial_pos.le _))).lt_of_ne
      (ex t).ne_zero.symm
  refine ⟨by unfold magWt; split <;> norm_num,ex,pos,mag_zero,mag_add,?_⟩
  intro x y l
  have e : mag.pow (y-x) ≤ K.real (Real.exp (-1) ^ (y-x)) :=
    (mag_reads_dial _).le (.real _) (.of_forall
      (Real.rpow_le_rpow dial_pos.le dial_le (sub_nonneg.mpr l.le)))
  have q : mag.pow (y-x) < 1 := by
    apply e.trans_lt
    rw [← map_one K.real]
    exact K.real_strictMono (Real.rpow_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num)) (sub_pos.mpr l))
  simpa [← mag_add] using mul_lt_mul_of_pos_right q (pos x)

theorem mag_link (l : Lane) :
    (Belt.mk mag l).Link (BeltR.world world l) :=
  ⟨mag_reads,.of_forall rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
