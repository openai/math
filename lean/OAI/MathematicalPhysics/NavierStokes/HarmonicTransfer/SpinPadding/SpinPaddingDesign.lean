module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.HamiltonJacobi
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive

/-!
# Design speed and wind data for fast strips

Also used for slow strips: nominal speed, design speed, detuning and
basic bounds.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.SpinPadding

open AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

section
variable [LayoutPkt]

/-- Design speed and its reciprocal; no bias for blank trials. -/
def blank (b : Block) (i : Strip) : Wind :=
  ⟨designQ b i 0, Ring.inverse (designQ b i), 0⟩

variable [AxisymmetricTransport]

/-- Actual bed: include a far bias from taper. -/
def wind (b : Block) (i : Strip) : Wind :=
  { blank b i with bias := (blank b i).s * AxisymmetricTransport.v0 b i - 1 }

/-- Root data with masked mass. -/
def rootData (b : Block) (i : Strip) : Root :=
  (AxisymmetricTransport.Y b i, AxisymmetricTransport.shift b i, AxisymmetricTransport.masked b i)

end

namespace Design

variable {b : Block} {i : Strip}

section
variable [AxisymmetricTransport] [BedEst] (b i)

open AxisymmetricTransport

private theorem root_dt :
    -dt (shift b i) = u b i * (1 + dz (shift b i)) := by
  rw [mul_add, mul_one, neg_eq_iff_add_eq_zero]
  simpa only [add_comm (u b i), ← add_assoc] using
    eq_neg_iff_add_eq_zero.mp (BedEst.shift_eq b i)

theorem root_vel : (rootData b i).v = axial (u b i) := by
  have h : ‖1 + dz (shift b i) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    exact (BedEst.norm_dz_shift b i).trans_lt (by tfast)
  simp only [rootData, Root.v, Root.J, Root.shift, root_dt, mul_assoc,
    Ring.mul_inverse_cancel _ (near_unit h), mul_one]

private theorem dt_gap : ‖-(dt (shift b i)) - v0 b i‖ ≤ ‖P‖⁻¹ := by
  rw [root_dt, mul_add, mul_one, add_sub_right_comm]
  spend2 [norm_u b i, BedEst.norm_u_sub b i, BedEst.norm_dz_shift b i]

end

omit [Scale] in
private theorem cap_track (h : track b i = .cap) : b = .cap := by
  cases b <;> cases i <;> cases h <;> rfl

variable [Layout] {q : 𝓡}

section
variable [LayoutBounds]

private theorem ranges (hc : track b i ≠ .compact) (hq : q ∈ qBand.dom) :
    3 ≤ design b i q ∨ design b i q ≤ 0.51 ∧
      (track b i ≠ .slow → 0.4 ≤ design b i q) := by
  cases h : track b i with
  | fast => exact .inl (le_trans (by norm_num) (LayoutBounds.fast h hq))
  | cap =>
    left
    rw [cap_track h]
    exact le_trans (by tfast) (LayoutBounds.cap i hq)
  | valley => exact .inr ⟨(LayoutBounds.valley h hq).2, fun _ => (LayoutBounds.valley h hq).1⟩
  | slow => exact .inr ⟨LayoutBounds.slow h hq, fun hh => (hh rfl).elim⟩
  | compact => exact (hc h).elim

private theorem away (hc : track b i ≠ .compact)
    (hq : q ∈ qBand.dom) : design b i q ∉ Set.Icc (3 / 4) (9 / 4) := by
  intro h
  rcases ranges hc hq with high | low
  · exact not_le_of_gt (by norm_num) (high.trans h.2)
  · exact not_le_of_gt (by norm_num) (h.1.trans low.1)

private theorem fast (hc : track b i ≠ .compact) (hs : track b i ≠ .slow)
    (hq : q ∈ qBand.dom) : 1 ≤ ‖design b i q‖ := by
  have hl : 1 / 4 ≤ design b i q := by
    rcases ranges hc hq with high | low
    · exact le_trans (by norm_num) high
    · exact le_trans (by norm_num) (low.2 hs)
  exact le_trans (by tfast) (AsymptoticField.norm_mono (by norm_num) hl)

private theorem rapid (h : b = .cap ∨ (i = .pad ∧ b ≠ .outer))
    (hq : q ∈ qBand.dom) : ‖P‖ ≤ ‖design b i q‖ := by
  rcases h with rfl | ⟨rfl, h⟩
  · exact le_trans (by tfast) (AsymptoticField.norm_mono (by tfast) (LayoutBounds.cap i hq))
  · rw [LayoutBounds.pad h, norm_mul, norm_of_mem_qBand hq, mul_one]

end

private theorem rest_design [Challenge] (b i) (x q : 𝓡)
    (h : Challenge.goal = .wide ∨ ‖x‖ < ‖L0‖) :
    AxisymmetricTransport.rest b i x q = design b i q := by
  rw [AxisymmetricTransport.rest]
  split
  · rfl
  · rename_i hw
    simp [taper_eq_one (h.resolve_left hw)]

open LayoutPktLaw
open LayoutBounds (design_pos)

variable [LayoutPkt] [KPop] [DPop] [PadPop] [LayoutPktLaw]

theorem cancel_design (b i) : designQ b i * Ring.inverse (designQ b i) = 1 :=
  Ring.mul_inverse_cancel _ (design_unit b i)

theorem blank_p (b i) : (blank b i).p = designQ b i :=
  (design_profile b i).sole.single.symm

section
variable [LayoutBounds]

theorem design_norm_slow (h : track b i = .slow) : ‖designQ b i‖ ≤ 1 :=
  (design_profile b i).norm_le fun _ hq => by
    have le : design b i _ ≤ 1 := (LayoutBounds.slow h hq).trans (by norm_num)
    simpa using AsymptoticField.norm_mono (design_pos b i hq).le le

theorem design_speed (hc : track b i ≠ .compact) : InverseSweeps.Speed (designQ b i 0) where
  real := (design_profile b i).single.star_zero_eq
  dt := (design_profile b i).pd_zero rfl 0
  dz := (design_profile b i).pd_zero rfl 0
  small v hv :=
    ((Pack.norm_apply_le (pd v (designQ b i)) 0).trans (design_pd b i hv)).trans_lt (by tfast)
  nonneg x hx := by
    rw [(design_profile b i).value hx, cre_ofReal]; exact (design_pos b i hx.2).le
  away _ hx := by
    rw [(design_profile b i).value hx, cre_ofReal]; exact away hc hx.2
  lower _ hx := by
    rw [(design_profile b i).value hx, norm_algebraMap']
    exact AsymptoticField.norm_mono (cpowN_pos _).le (LayoutBounds.low b i hx.2)

theorem blank_fair (hc : track b i ≠ .compact) (hs : track b i ≠ .slow) :
    (blank b i).Fair := by
  have hp := design_profile b i
  exact {
    inv := by rw [blank_p]; exact cancel_design b i
    p := by rw [blank_p]; exact (design_profile b i).base.pale (design_norm b i)
    s := (inverse_profile b i).base.pale ((inverse_profile b i).norm_le fun q hq => by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (fast hc hs hq))
    bias := Base.zero.pale (by simp)
    speed := design_speed hc
    fast := fun x hx => by
      change 1 ≤ ‖designQ _ _ 0 x‖
      rw [hp.value hx, norm_algebraMap']
      exact fast hc hs hx.2
    static := fun x hx y hy e => by simp only [blank, hp.value hx, hp.value hy, e]
    far := same
  }

theorem blank_rapid (h : b = .cap ∨ (i = .pad ∧ b ≠ .outer)) :
    Pale .narrow (blank b i).s ‖P‖⁻¹ :=
  (inverse_profile b i).base.pale ((inverse_profile b i).norm_le fun _ hq => by
    rw [norm_inv]
    exact (inv_le_inv₀ (norm_pos_iff.mpr (design_pos b i hq).ne') (by tfast)).mpr (rapid h hq))

end

variable [AxisymmetricTransport] [BedEst] (b i)

open BedEst

theorem root_calm : (rootData b i).Calm (wind b i) := by
  have iy := (base_Y b i).toBase
  have sh := (base_shift b i).toBase
  have sp := (inverse_profile b i).base.toBase
  unfold rootData wind blank
  refine {
    area := (iy.sub (.smul .one _)).pale ?_
    sole_area := iy.sole
    dz_area := iy.dz.pale ((norm_dz_Y b i).trans (by tfast))
    time := (sp.mul iy.dt).pale (by spend2 [inverse_norm b i, norm_dt_Y b i])
    shift := sh.pale (norm_shift b i)
    sole_shift := sh.sole
    dz_shift := sh.dz.pale ((norm_dz_shift b i).trans (by tfast))
    mass := (base_masked b i).pale (norm_masked b i)
    speed := ?_
  }
  · change ‖AxisymmetricTransport.Y b i - halfQ‖ ≤ _
    rw [← dist_half]
    exact (AxisymmetricTransport.norm_two_Y_sub_one b i).trans (by tfast)
  · simp only [Root.shift, sub_sub_sub_cancel_right, ← mul_neg, ← mul_sub]
    apply (sp.mul (sh.dt.neg.sub (base_v0 b i).toBase)).pale
    spend2 [dt_gap b i, inverse_norm b i]

private theorem ratio_base : Base (Ring.inverse (designQ b i) * AxisymmetricTransport.v0 b i) :=
  (inverse_profile b i).base.toBase.mul (BedEst.base_v0 b i).toBase

variable [Challenge] [BedProfile]

theorem v0_design {x} (hx : x ∈ qSlab.dom)
    (h : Challenge.goal = .wide ∨ ‖Frame.z x‖ < ‖L0‖) :
    ev x (AxisymmetricTransport.v0 b i) = ev x (designQ b i) := by
  refine Pack.ext fun l => ?_
  simp only [ev_apply]
  rcases eq_or_ne l 0 with rfl | hl
  · simp only [BedProfile.v0_apply b i hx, rest_design _ _ _ _ h,
      (design_profile b i).value hx]
  · simp only [(BedEst.base_v0 b i).sole l hl, (design_profile b i).base.sole l hl]

private theorem bias_far {R} (h : Challenge.goal = .wide ∨ R ⊆ inland) :
    Agree R (wind b i).bias 0 := by
  have a : Agree R (AxisymmetricTransport.v0 b i) (designQ b i) :=
    .of_ev fun _ hx hr => v0_design b i hx (h.imp_right fun s => s hr)
  apply ((a.mul_left (Ring.inverse (designQ b i))).sub (Agree.refl _ 1)).trans
  rw [mul_comm, cancel_design, sub_self]

theorem bias_zero (hw : Challenge.goal = .wide) : (wind b i).bias = 0 :=
  eq_univ (bias_far b i (.inl hw))

variable [LayoutBounds]

theorem ratio_norm : ‖Ring.inverse (designQ b i) * AxisymmetricTransport.v0 b i‖ ≤ 1 := by
  refine norm_le_ev fun x hx => ?_
  rw [(ratio_base b i).sole.norm_ev, (inverse_profile b i).mul_apply _ _ hx,
    BedProfile.v0_apply b i hx, ← map_mul, norm_algebraMap']
  have low := LayoutBounds.low b i hx.2
  have p := design_pos b i hx.2
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr p.ne'), mul_one]
  apply AsymptoticField.norm_mono <;> unfold AxisymmetricTransport.rest <;> split
  · exact p.le
  · exact add_nonneg (cpowN_pos _).le (mul_nonneg (taper_nonneg _) (sub_nonneg.mpr low))
  · exact le_rfl
  · exact add_le_of_le_sub_left
      (mul_le_of_le_one_left (sub_nonneg.mpr low) (taper_le_one _))

theorem wind_fair (hc : track b i ≠ .compact) (hs : track b i ≠ .slow) :
    (wind b i).Fair :=
  { (blank_fair hc hs) with
    bias := ((ratio_base b i).sub .one).pale (by spend2 [ratio_norm b i])
    far := bias_far b i (.inr .rfl) }

end Design
end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
