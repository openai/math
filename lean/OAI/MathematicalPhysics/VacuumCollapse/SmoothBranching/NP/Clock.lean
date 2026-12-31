module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsSample
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Clock collar

For the characteristic preparation we have scaled Cartesian charts at
both ends of scri. Near scri we can also use a global spacetime collar,
with time running through ℝ and bounded width in scale units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Clock

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Real Ultra
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

/-- Slice time as a function of clock time. -/
def tick (s : ℝ) : ℝ := topTime / (1 + Real.exp (-s))

def untick (t : ℝ) : ℝ := Real.log t - Real.log (topTime - t)

/-- Local diameter (= derivative of tick). -/
def mesh (s : ℝ) : ℝ := tick s * (1 - tick s / topTime)

def slab : Set (V 4) := {z | z 0 ∈ Ioo 0 topTime}

/-- Collar coordinates to spacetime coordinates. Collar points in the
cylinder correspond to scri off vertex. -/
def cz (c : V 4) : V 4 := tx (tick (c 0)) (tick (c 0) • sp c)

/-- Inverse of cz in the slab. -/
def zc (z : V 4) : V 4 := tx (untick (z 0)) ((z 0)⁻¹ • sp z)

/-- Closed collar of width κ. -/
def tube (κ : ℝ) : Set (V 4) := {c | |rad (sp c) - 1| ≤ κ}

/-- Which exponents are in use at this part of scri. -/
def Fits (q : ℝ) (s : Hy ℝ) : Prop :=
  (Near atBot s → q = 3.8) ∧ (Near atTop s → q = 0.8)

section
open SmoothBranching.Extensions Ultra.Extensions

variable {m : ℕ∞ω} {t κ : ℝ}

lemma top_pos : 0 < topTime := by norm_num [topTime]

lemma tick_pos (s : ℝ) : 0 < tick s := div_pos top_pos (by positivity)

lemma tick_lt (s : ℝ) : tick s < topTime :=
  div_lt_self top_pos (lt_add_of_pos_right _ (exp_pos _))

lemma cd_tick : ContDiff ℝ m tick :=
  contDiff_const.div (contDiff_const.add contDiff_id.neg.exp) (by intro; dsimp; positivity)

lemma cd_mesh : ContDiff ℝ m mesh :=
  cd_tick.mul (contDiff_const.sub (cd_tick.div_const _))

lemma cd_untick (ht : t ∈ Ioo 0 topTime) : ContDiffAt ℝ m untick t :=
  (contDiffAt_id.log ht.1.ne').sub ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr ht.2).ne')

lemma mesh_pos (s : ℝ) : 0 < mesh s :=
  mul_pos (tick_pos s) (sub_pos.mpr ((div_lt_one top_pos).mpr (tick_lt s)))

lemma mesh_symm (s : ℝ) : mesh s = tick s * (topTime - tick s) / topTime := by
  unfold mesh
  have := top_pos.ne'
  field_simp

lemma tick_untick (ht : t ∈ Ioo 0 topTime) : tick (untick t) = t := by
  unfold tick untick
  rw [neg_sub, exp_sub, exp_log (sub_pos.mpr ht.2), exp_log ht.1]
  have ht0 := ht.1.ne'
  have := top_pos.ne'
  field_simp
  rw [add_sub_cancel, div_self this]

lemma d_tick (s : ℝ) : HasDerivAt tick (mesh s) s := by
  have h := (hasDerivAt_const s topTime).div
    ((hasDerivAt_id' s).neg.exp.const_add 1) (by dsimp; positivity)
  unfold mesh tick
  refine h.congr_deriv ?_
  dsimp only [Pi.neg_apply]
  have := top_pos.ne'
  field_simp
  ring

lemma d_mesh (s : ℝ) :
    HasDerivAt mesh (mesh s * (1 - 2 * tick s / topTime)) s := by
  have h := (d_tick s).mul (((d_tick s).div_const topTime).const_sub 1)
  refine h.congr_deriv ?_
  ring

lemma tick_strictMono : StrictMono tick :=
  strictMono_of_deriv_pos (fun s => (d_tick s).deriv.symm ▸ mesh_pos s)

lemma untick_tick (s : ℝ) : untick (tick s) = s :=
  tick_strictMono.injective (tick_untick ⟨tick_pos s, tick_lt s⟩)

lemma tick_bot : Tendsto tick atBot (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ _ (tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

lemma tick_top : Tendsto tick atTop (𝓝 topTime) := by
  simpa using! tendsto_const_nhds (x := topTime) |>.div
    ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add 1) (by norm_num)

/-! ## Geometry -/

variable {z c : V 4}

lemma isOpen_slab : IsOpen slab :=
  isOpen_Ioo.preimage (continuous_apply 0)

lemma cd_cz : ContDiff ℝ m cz :=
  have h := cd_tick (m := m) |>.comp (contDiff_apply ℝ ℝ (0 : Fin 4))
  h.tx (h.smul contDiff_sp)

lemma cd_zc (hz : z ∈ slab) : ContDiffAt ℝ m zc z :=
  have h := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := m)).contDiffAt (x := z)
  have k : ContDiffAt ℝ m (untick ∘ fun x : V 4 => x 0) z := (cd_untick hz).comp z h
  k.tx ((h.inv hz.1.ne').smul contDiff_sp.contDiffAt)

lemma cz_time (c) : cz c 0 = tick (c 0) := rfl
lemma sp_cz (c) : sp (cz c) = tick (c 0) • sp c := sp_tx ..

lemma cz_mem (c) : cz c ∈ slab :=
  ⟨tick_pos _, tick_lt _⟩

lemma ne_zero (hz : z ∈ slab) : z ≠ 0 :=
  fun hz' => hz.1.ne' (congrFun hz' 0)

lemma zc_cz (c) : zc (cz c) = c := by
  unfold zc
  rw [cz_time, sp_cz, untick_tick, inv_smul_smul₀ (tick_pos _).ne', tx_sp]

lemma cz_zc (hz : z ∈ slab) : cz (zc z) = z := by
  change tx (tick (untick (z 0))) (tick (untick (z 0)) • sp (tx _ _)) = z
  rw [sp_tx, tick_untick hz, smul_inv_smul₀ hz.1.ne', tx_sp]

lemma cz_mem_scri : cz c ∈ scri ↔ c ∈ cyl := by
  rw [scri, mem_ofPred, cz_time, and_iff_left (tick_lt _), sp_cz, rad_smul,
    abs_of_pos (tick_pos _), mem_cyl]
  exact mul_eq_left₀ (tick_pos _).ne'

lemma zc_mem_cyl (hz : z ∈ slab) : zc z ∈ cyl ↔ z ∈ scri := by
  rw [← cz_mem_scri, cz_zc hz]

lemma slab_of_scri (hz : z ∈ scri) (hn : z ≠ 0) : z ∈ slab := by
  have h0 : sp z ≠ 0 := by
    intro he
    apply hn
    rw [← tx_sp z, ← hz.1, he, rad_zero]
    exact tx_sp 0
  exact ⟨hz.1 ▸ rad_pos_iff.mpr h0, hz.2⟩

lemma cyl_subset_tube (hk : 0 ≤ κ) : cyl ⊆ tube κ := by
  intro c hc
  rw [tube, mem_ofPred, mem_cyl.mp hc, sub_self, abs_zero]
  exact hk

lemma tube_sp_ne (hk : κ < 1) (hc : c ∈ tube κ) : sp c ≠ 0 := by
  intro h
  rw [tube, mem_ofPred, h, rad_zero, zero_sub, abs_neg, abs_one] at hc
  exact hk.not_ge hc

lemma tube_mono {κ' : ℝ} (hk : κ ≤ κ') : tube κ ⊆ tube κ' :=
  fun _ h => le_trans h hk

lemma isClosed_tube (κ : ℝ) : IsClosed (tube κ) :=
  isClosed_le ((continuous_rad.comp continuous_sp).sub continuous_const).abs continuous_const

lemma nhds_tube {κ' : ℝ} (hk : κ < κ') (hc : c ∈ tube κ) : tube κ' ∈ 𝓝 c :=
  ((continuous_rad.comp continuous_sp).sub continuous_const).abs.continuousAt
    (ge_mem_nhds (lt_of_le_of_lt hc hk))

lemma cz_rad_test (c : V 4) :
    |rad (sp (cz c)) - cz c 0| ≤ κ * (cz c 0) ↔ c ∈ tube κ := by
  rw [cz_time, sp_cz, rad_smul, abs_of_pos (tick_pos _),
    ← mul_sub_one, abs_mul, abs_of_pos (tick_pos _), mul_comm κ,
    mul_le_mul_iff_right₀ (tick_pos _)]
  rfl

lemma mem_image_tube : z ∈ cz '' tube κ ↔ z ∈ slab ∧ zc z ∈ tube κ := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨cz_mem _, (zc_cz c).symm ▸ hc⟩
  · exact fun h => ⟨_, h.2, cz_zc h.1⟩

/-- Relative closedness through time zero, away from the vertex. -/
lemma nhds_not_tube (hn : z ≠ 0) (ht : z 0 < topTime) (hz : z ∉ cz '' tube κ) :
    ∀ᶠ y in 𝓝 z, y ∉ cz '' tube κ := by
  by_cases h : z ∈ slab
  · have h' : zc z ∉ tube κ := fun hz' => hz (mem_image_tube.mpr ⟨h, hz'⟩)
    exact ((cd_zc (m := 0) h).continuousAt.eventually
      ((isClosed_tube κ).isOpen_compl.eventually_mem h')).mono
      (fun _ he hm => he (mem_image_tube.mp hm).2)
  have h0 : z 0 ≤ 0 := le_of_not_gt (fun h' => h ⟨h', ht⟩)
  rcases h0.eq_or_lt with he | he
  · have hr : 0 < rad (sp z) := by
      refine rad_pos_iff.mpr (fun hs => hn ?_)
      rw [← tx_sp z, he, hs]
      exact tx_sp 0
    have lt : κ * z 0 < |rad (sp z) - z 0| := by simp [he, hr.ne']
    have : ∀ᶠ y in 𝓝 z, κ * y 0 < |rad (sp y) - y 0| :=
      (isOpen_lt (continuous_const.mul (continuous_apply 0))
        ((continuous_rad.comp continuous_sp).sub (continuous_apply 0)).abs).eventually_mem lt
    filter_upwards [this] with y hy
    rintro ⟨c, hc, rfl⟩
    exact hy.not_ge ((cz_rad_test c).mpr hc)
  · have : ∀ᶠ y in 𝓝 z, y 0 < 0 :=
      (isOpen_lt (continuous_apply 0) continuous_const).eventually_mem he
    exact this.mono fun _ hy hm => hy.asymm (mem_image_tube.mp hm).1.1

/-! ## Measured at an arbitrary time -/

lemma time_cases (s : Hy ℝ) : Near atBot s ∨ Near atTop s ∨ ∃ t, Near (𝓝 t) s := by
  refine or_iff_not_imp_left.mpr (fun h₁ => or_iff_not_imp_left.mpr (fun h₂ => ?_))
  have : ¬ ∀ a, Ev (s ≤ a) := fun h => h₁ (tendsto_atBot.mpr h)
  obtain ⟨a, ha⟩ := not_forall.mp this
  obtain ⟨b, hb⟩ := not_forall.mp (mt near_atTop.mpr h₂)
  have hab : Ev (s ∈ Icc a b) := by
    filter_upwards [ev_not.mpr ha, ev_not.mpr hb] with _ ha hb
    exact ⟨(lt_of_not_ge ha).le, (lt_of_not_ge hb).le⟩
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_near hab
  exact ⟨t, ht⟩

variable {s : Hy ℝ}

lemma mesh_early (h : Near atBot s) : mesh s ≺ 1 := by
  have ht := h.map tick_bot
  apply near_zero_iff.mp
  simpa only [zero_mul] using!
    ht.mul ((Near.const 1).sub (ht.div (Near.const _) top_pos.ne'))

lemma mesh_late (h : Near atTop s) : mesh s ≺ 1 := by
  have ht := h.map tick_top
  apply near_zero_iff.mp
  simpa only [div_self top_pos.ne', sub_self, mul_zero] using!
    ht.mul ((Near.const 1).sub (ht.div (Near.const _) top_pos.ne'))

lemma mesh_finite (h : Near (𝓝 t) s) : mesh s ≐ 1 :=
  (h.map_nhds (cd_mesh (m := 0)).continuous.continuousAt).orderOne (mesh_pos _).ne'

lemma Fits.finite (h : Near (𝓝 t) s) (q : ℝ) : Fits q s :=
  ⟨fun he => (mesh_early he (mesh_finite h).2).elim,
   fun he => (mesh_late he (mesh_finite h).2).elim⟩

lemma Fits.early (h : Near atBot s) : Fits 3.8 s :=
  ⟨fun _ => rfl, fun he => (top_pos.ne ((h.map tick_bot).unique (he.map tick_top))).elim⟩

lemma Fits.late (h : Near atTop s) : Fits 0.8 s :=
  ⟨fun he => (top_pos.ne ((he.map tick_bot).unique (h.map tick_top))).elim, fun _ => rfl⟩

lemma exists_fits (s : Hy ℝ) : ∃ q, Fits q s := by
  rcases time_cases s with h | h | ⟨_, h⟩
  · exact ⟨_, .early h⟩
  · exact ⟨_, .late h⟩
  · exact ⟨0, .finite h 0⟩

lemma mesh_bound (s : Hy ℝ) : mesh s ≲ 1 := by
  rcases time_cases s with h | h | ⟨_, h⟩
  · exact (mesh_early h).bound
  · exact (mesh_late h).bound
  · exact (mesh_finite h).bound

lemma jets_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Hy E) :
    AllJetAt .base 1 (fun y => y - x) x := by
  have : AllJetAt .base 1 (fun y : E => y) (-x + x) := by
    apply AllJetAt.id
    simp only [neg_add_cancel, norm_zero]
    exact .zero
  refine (this.comp_add_left (-x)).congr ?_
  exact .of_forall (.of_forall fun _ => sub_eq_neg_add ..)

lemma jets_tick_ratio (s : Hy ℝ) : AllJetAt .base 1 (fun t => tick t / tick s) s := by
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_near
    (x := tick s) (.of_forall ⟨(tick_pos _).le, (tick_lt _).le⟩)
  let f : ℝ × ℝ → ℝ := fun z => topTime / (z.1 + (topTime - z.1) * exp (-z.2))
  have hf : ContDiffAt ℝ ∞ f (a, 0) := by
    refine contDiffAt_const.div (contDiffAt_fst.add
      ((contDiffAt_const.sub contDiffAt_fst).mul contDiffAt_snd.neg.exp)) ?_
    simpa using top_pos.ne'
  have hj : AllJetAt .base 1 (fun y => (tick s, y - s)) s :=
    (AllJetAt.const (Budget.bound_base.mpr ha.boundOne_norm)).prodMk (jets_delta s)
  refine (hj.comp_left (.of_near hf ?_)).congr ?_
  · simpa only [sub_self] using ha.prodMk (Near.const 0)
  · filter_upwards with i
    refine .of_forall fun y => ?_
    have he : tick s + (topTime - tick s) * exp (-(y - s)) = tick s * (1 + exp (-y)) := by
      unfold tick
      rw [show -(y - s) = -y - -s by ring, exp_sub]
      field_simp
      ring
    dsimp only [f]
    rw [he]
    rw [mul_comm, ← div_div]
    rfl

lemma tick_neg (s : ℝ) : tick (-s) = topTime - tick s := by
  unfold tick
  rw [neg_neg, exp_neg]
  field_simp
  ring

lemma jets_tail_ratio (s : Hy ℝ) :
    AllJetAt .base 1 (fun t => (topTime - tick t) / (topTime - tick s)) s := by
  simp only [← tick_neg]
  refine (jets_tick_ratio (-s)).comp_centered (f := fun t => -t) ?_
  refine (jets_delta s).neg.congr ?_
  exact .of_forall (.of_forall fun _ => (neg_sub_neg ..).trans (neg_sub ..).symm)

lemma jets_mesh_ratio (s : Hy ℝ) : AllJetAt .base 1 (fun t => mesh t / mesh s) s := by
  have h := (jets_tick_ratio s).mul (jets_tail_ratio s)
  simp only [mul_one] at h
  refine h.congr ?_
  filter_upwards with i
  refine .of_forall fun t => ?_
  dsimp only
  rw [mesh_symm, mesh_symm, div_div_div_cancel_right₀ top_pos.ne', div_mul_div_comm]

/-! ## Weights at both ends -/

/-- A smooth weight for different powers at the two ends. -/
def weight (a b s : ℝ) : ℝ := tick s ^ a * (topTime - tick s) ^ b

lemma weight_pos (a b s : ℝ) : 0 < weight a b s :=
  mul_pos (rpow_pos_of_pos (tick_pos _) _) (rpow_pos_of_pos (sub_pos.mpr (tick_lt _)) _)

lemma d_weight (a b s : ℝ) :
    HasDerivAt (weight a b)
      (weight a b s * (a * (1 - tick s / topTime) - b * (tick s / topTime))) s := by
  have ht := (tick_pos s).ne'
  have hb := (sub_pos.mpr (tick_lt s)).ne'
  have hp := top_pos.ne'
  refine ((d_tick s).rpow_const (p := a) (.inl ht) |>.mul
    (((d_tick s).const_sub topTime).rpow_const (p := b) (.inl hb))).congr_deriv ?_
  dsimp only [weight]
  rw [rpow_sub_one ht, rpow_sub_one hb, mesh_symm]
  field_simp
  ring

lemma weight_finite (a b : ℝ) (h : Near (𝓝 t) s) : weight a b s ≐ 1 :=
  (h.map_nhds (d_weight a b t).continuousAt).orderOne (weight_pos _ _ _).ne'

lemma tick_mesh (h : Near atBot s) : tick s ≐ mesh s := by
  have hn : Near (𝓝 1) (1 - tick s / topTime) := by
    simpa only [zero_div, sub_zero] using
      (Near.const 1).sub ((h.map tick_bot).div (Near.const _) top_pos.ne')
  simpa only [mesh, mul_one] using
    (SameOrder.refl (tick s)).mul (hn.orderOne one_ne_zero).symm

lemma tail_mesh (h : Near atTop s) : topTime - tick s ≐ mesh s := by
  have hn : Near (𝓝 1) (tick s / topTime) := by
    simpa only [div_self top_pos.ne'] using (h.map tick_top).div (Near.const _) top_pos.ne'
  have he := (SameOrder.refl (topTime - tick s)).mul (hn.orderOne one_ne_zero).symm
  simpa only [mesh_symm, mul_one, ← mul_div_assoc, mul_comm (topTime - _) (tick _)] using he

lemma weight_early (a b : ℝ) (h : Near atBot s) :
    weight a b s ≐ mesh s ^ a := by
  have ht := (tick_mesh h).rpow_pos (.of_forall (tick_pos _)) (.of_forall (mesh_pos _)) a
  have htail : Near (𝓝 topTime) (topTime - tick s) := by
    simpa only [sub_zero] using (Near.const _).sub (h.map tick_bot)
  have hb : Near (𝓝 (topTime ^ b)) ((topTime - tick s) ^ b) :=
    htail.map_nhds (continuousAt_id.rpow_const (Or.inl top_pos.ne'))
  simpa only [weight, mul_one] using ht.mul (hb.orderOne (rpow_pos_of_pos top_pos _).ne')

lemma weight_late (a b : ℝ) (h : Near atTop s) :
    weight a b s ≐ mesh s ^ b := by
  have ht : Near (𝓝 (topTime ^ a)) (tick s ^ a) :=
    (h.map tick_top).map_nhds (continuousAt_id.rpow_const (Or.inl top_pos.ne'))
  have hb := (tail_mesh h).rpow_pos (.of_forall (sub_pos.mpr (tick_lt _)))
    (.of_forall (mesh_pos _)) b
  simpa only [weight, one_mul] using (ht.orderOne (rpow_pos_of_pos top_pos _).ne').mul hb

lemma Fits.weight {q : ℝ} (hq : Fits q s) : weight 3.8 0.8 s ≐ mesh s ^ q := by
  rcases time_cases s with h | h | ⟨a, h⟩
  · rw [hq.1 h]
    exact weight_early _ _ h
  · rw [hq.2 h]
    exact weight_late _ _ h
  · have he := (mesh_finite h).rpow_pos (.of_forall (mesh_pos _)) (.of_forall one_pos) q
    simp only [one_rpow] at he
    exact (weight_finite _ _ h).trans he.symm

lemma tube_shadow {c : Hy (V 4)} (hk : κ < 1) (hc : Ev (c ∈ tube κ)) :
    ∃ x, |rad x - 1| ≤ κ ∧ x ≠ 0 ∧ Near (𝓝 x) (sp c) := by
  have hn : Ev (‖sp c‖ ≤ κ + 1) := hc.mono fun hc =>
    le_trans (norm_le_rad _) (sub_le_iff_le_add.mp ((le_abs_self _).trans hc))
  obtain ⟨x, hx⟩ := exists_near_of_norm_le hn
  have he : |rad x - 1| ≤ κ :=
    (hx.map_nhds ((continuous_rad.sub continuous_const).abs.continuousAt)).le
      (Near.const κ) hc
  refine ⟨x, he, ?_, hx⟩
  rintro rfl
  simp [not_le_of_gt hk] at he

lemma jets_sp {c : Hy (V 4)} (hk : κ < 1) (hc : Ev (c ∈ tube κ)) :
    AllJetAt .base 1 sp c := by
  obtain ⟨_, _, _, hx⟩ := tube_shadow hk hc
  exact AllJetAt.of_clm (L := spCLM 3) (Budget.bound_base.mpr (.const _))
    (Budget.bound_base.mpr hx.boundOne_norm)

lemma jets_mesh_c (c : Hy (V 4)) :
    AllJetAt .base 1 (fun v => mesh (v 0) / mesh (c 0)) c :=
  (jets_mesh_ratio (c 0)).comp_centered (f := fun v : V 4 => v 0) ((jets_delta c).apply 0)

lemma jets_toCyl {c : Hy (V 4)} (hk : κ < 1) (hc : Ev (c ∈ tube κ)) :
    AllJetAt .base 1 (fun v => toCyl v - toCyl c) c := by
  obtain ⟨x, _, hn, hx⟩ := tube_shadow hk hc
  have hdir : AllJetAt .base 1 (fun v => dir (sp v)) c :=
    (jets_sp hk hc).comp_left (.of_near (contDiffAt_dir hn) hx)
  apply AllJetAt.pi
  intro i
  cases i using Fin.cases with
  | zero => exact (jets_delta c).apply 0
  | succ i =>
    simp only [Pi.sub_apply, toCyl, tx_succ, Function.comp_apply]
    exact (hdir.sub (.const hdir.val)).apply i

end

/-! ## Uniform charts in the collar -/

open scoped Matrix

/-- Transverse coordinate, dimensionless. -/
def depth (r : Rig) (c : V 4) : ℝ :=
  r.Ω0 (cz c) / mesh (c 0) ^ 2

/-- Multiplier between clock-time vector and scale gradient on scri. -/
def pace (r : Rig) (c : V 4) : ℝ :=
  ((r.g0 (cz c))⁻¹ *ᵥ grad r.Ω0 (cz c)) 0 / mesh (c 0)

/-- The geometric and analytic properties of a collar.
The forward transition `zc ∘ F ∘ (d • ·)` has bounded jets after
subtracting a center. In the other direction we give the sample point
as a function `x` with bounded jets. -/
structure Band (r : Rig) (κ : ℝ) : Prop where
  pos : 0 < κ
  lt_one : κ < 1
  maps : MapsTo cz (tube κ) r.S

  cd_depth (c) : c ∈ tube κ → ContDiffAt ℝ ∞ (depth r) c
  cd_pace (c) : c ∈ tube κ → ContDiffAt ℝ ∞ (pace r) c
  depth_zero (c) : c ∈ cyl → depth r c = 0
  depth_simple (c) : c ∈ cyl → fderiv ℝ (depth r) c (tx 0 (sp c)) ≠ 0
  pace_ne (c) : c ∈ cyl → pace r c ≠ 0
  gradient (c) : c ∈ cyl →
    (r.g0 (cz c))⁻¹ *ᵥ grad r.Ω0 (cz c) = pace r c • pd 0 cz c

  forward {q} {d : Hy ℝ} {F} {x : Hy (V 4)} : Sample r q d F x → ∀ c : Hy (V 4),
    Ev (c ∈ tube κ) → Ev (F (d • x) = cz c) →
    Fits q (c 0) ∧ d ≐ mesh (c 0) ∧
      AllJetAt .base 1 (fun y => zc (F (d • y)) - c) x

  sample (c : Hy (V 4)) : Ev (c ∈ tube κ) → ∀ q : ℝ, Fits q (c 0) →
    ∀ d : Hy ℝ, Ev (0 < d) → d ≐ mesh (c 0) →
      ∃ (F : V 4 → V 4) (x : Hy (V 4 → V 4)),
        Sample r q d F (x c) ∧ AllJetAt .base 1 x c ∧
        Ev (ContDiffAt ℝ ∞ x c ∧ ((fun c' => F (d • x c')) =ᶠ[𝓝 c] cz))

  depth_jets (c : Hy (V 4)) : Ev (c ∈ cyl) →
    AllJetAt .base 1 (depth r) c ∧ fderiv ℝ (depth r) c (tx 0 (sp c)) ≐ 1

  pace_jets (c : Hy (V 4)) : Ev (c ∈ cyl) →
    AllJetAt .base 1 (pace r) c ∧ pace r c ≐ 1

  /-- Flat asymptotics needed for the second indicial transport. -/
  ends (c : Hy (V 4)) : Ev (c ∈ cyl) → ∀ {q F} {x : Hy (V 4)},
    Sample r q (mesh (c 0)) F x → Ev (F (mesh (c 0) • x) = cz c) →
    mesh (c 0) ≺ 1 →
      Ev (bil (eta 4) x x = 0) ∧
      pace r c - (if q = 3.8 then r.coeff q else -r.coeff q) ≺ 1 ∧
      fderiv ℝ (fun y => mesh (zc (F (mesh (c 0) • y)) 0) / mesh (c 0)) x x - 1 ≺ 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Clock
