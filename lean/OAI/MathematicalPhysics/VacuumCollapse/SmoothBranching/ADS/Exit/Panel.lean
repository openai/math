module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Calculus on the exit panels

Geometric preliminaries for the construction and estimates in
the distant slab (ADd and ADS exit).

* A `Panel.Range` point is at slab scales.
* A `Panel.Light` point is additionally away from the center in
  rescaled coordinates. This covers the whole near-cone case, and a
  region of overlap with the isotropic regime.
* Conversion between panels and Cartesian coordinates is explicit.
* At a light point we can work in the panel; we prove the basic jet
  prices there. E.g., the function giving the viewpoint in lace
  coordinates has bounded jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Panel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Filter Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ### Panel coordinates -/

/-- From Cartesian to panel coordinates. -/
def out (l : Sleeve) (R U : ℝ) (p : V 4) :=
  tx (scale l p / U) (R⁻¹ • sp p)

/-- Regular region of the panel. -/
structure Clear (R U : ℝ) (y : V 4) : Prop where
  R_pos : 0 < R
  U_pos : 0 < U
  time : 0 < y 0
  space : sp y ≠ 0

section
open SmoothBranching.Extensions

variable {k : ℕ∞ω} {R U : ℝ} {p y : V 4}

theorem continuous_scale (l : Sleeve) : Continuous (scale l) :=
  (((continuous_apply 0).sub (continuous_rad.comp continuous_sp)).sub
    continuous_const).add continuous_const

theorem continuous_out (l : Sleeve) (R U : ℝ) : Continuous (out l R U) :=
  ((continuous_scale l).div_const U).tx (continuous_sp.const_smul R⁻¹)

theorem continuous_into (l : Sleeve) (R U : ℝ) : Continuous (into l R U) :=
  let h : Continuous (fun y : V 4 => R • sp y) := continuous_sp.const_smul R
  ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
    (continuous_rad.comp h)).tx h

theorem cd_scale (l : Sleeve) (hs : sp p ≠ 0) : ContDiffAt ℝ k (scale l) p :=
  (((contDiff_apply ℝ ℝ 0).contDiffAt.sub
    ((contDiffAt_rad hs).comp p contDiff_sp.contDiffAt)).sub
    contDiffAt_const).add contDiffAt_const

theorem cd_angle (hs : sp p ≠ 0) : ContDiffAt ℝ k angle p :=
  (contDiffAt_dir hs).comp p contDiff_sp.contDiffAt

theorem view_eq (l : Sleeve) (p : V 4) : l.view p = tx (scale l p)⁻¹ (angle p) :=
  rfl

theorem cd_view (l : Sleeve) (hs : sp p ≠ 0) (ht : scale l p ≠ 0) :
    ContDiffAt ℝ k l.view p :=
  ((cd_scale l hs).inv ht).tx (cd_angle hs)

theorem cd_out (l : Sleeve) (R U : ℝ) (hs : sp p ≠ 0) :
    ContDiffAt ℝ k (out l R U) p :=
  ((cd_scale l hs).div_const U).tx (contDiff_sp.contDiffAt.const_smul R⁻¹)

variable (l : Sleeve)

theorem sp_into (R U : ℝ) (y : V 4) :
    sp (into l R U y) = R • sp y := sp_tx ..

theorem angle_into (hR : 0 < R) (U : ℝ) (y : V 4) :
    angle (into l R U y) = angle y := by rw [angle, sp_into, dir_smul hR]; rfl

theorem rad_into (hR : 0 < R) (U : ℝ) (y : V 4) :
    rad (sp (into l R U y)) = R * rad (sp y) := by
  rw [sp_into, rad_smul, abs_of_pos hR]

theorem slip_into (R U : ℝ) (y : V 4) :
    slip (into l R U y) = l.early - 1 + U * y 0 := by
  rw [slip, sp_into, into, tx_zero, add_sub_cancel_right]

theorem scale_into (R U : ℝ) (y : V 4) :
    scale l (into l R U y) = U * y 0 := by
  rw [scale, slip_into]; ring

theorem view_into (hR : 0 < R) (U : ℝ) (y : V 4) :
    l.view (into l R U y) = tx (U * y 0)⁻¹ (angle y) := by
  rw [view_eq, scale_into, angle_into _ hR]

theorem out_into (hR : R ≠ 0) (hU : U ≠ 0) (y : V 4) :
    out l R U (into l R U y) = y := by
  rw [out, scale_into, sp_into, inv_smul_smul₀ hR, mul_div_cancel_left₀ _ hU, tx_sp]

theorem into_out (hR : R ≠ 0) (hU : U ≠ 0) (p : V 4) :
    into l R U (out l R U p) = p := by
  rw [into, out, sp_tx, tx_zero, mul_div_cancel₀ _ hU, smul_inv_smul₀ hR]
  refine (congrArg (fun t => tx t (sp p)) ?_).trans (tx_sp p)
  dsimp [scale, slip]
  ring

theorem into_center (hR : R ≠ 0) (p : V 4) :
    into l R (scale l p) (center R p) = p := by
  rw [into, center, sp_tx, tx_zero, mul_one, smul_inv_smul₀ hR]
  refine (congrArg (fun t => tx t (sp p)) ?_).trans (tx_sp p)
  dsimp [scale, slip]
  ring

theorem out_eq_center (R : ℝ) (ht : scale l p ≠ 0) :
    out l R (scale l p) p = center R p := by rw [out, center, div_self ht]

variable {l}

theorem Clear.eventually (h : Clear R U y) : ∀ᶠ z in 𝓝 y, Clear R U z := by
  filter_upwards [continuous_sp.continuousAt.eventually_ne h.space,
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds h.time)] with z hs ht
  exact ⟨h.R_pos, h.U_pos, ht, hs⟩

theorem clear_center (hR : 0 < R) (hs : sp p ≠ 0) (ht : 0 < scale l p) :
    Clear R (scale l p) (center R p) :=
  ⟨hR, ht, zero_lt_one, by rw [center, sp_tx]; exact smul_ne_zero (inv_ne_zero hR.ne') hs⟩

namespace Clear

variable (h : Clear R U y) (l : Sleeve)
include h

theorem space_scaled : R • sp y ≠ 0 :=
  smul_ne_zero h.R_pos.ne' h.space

theorem space_into : sp (into l R U y) ≠ 0 := by
  rw [sp_into]; exact h.space_scaled

theorem pos_into : 0 < scale l (into l R U y) := by
  rw [scale_into]; exact mul_pos h.U_pos h.time

theorem cd_into : ContDiffAt ℝ k (into l R U) y :=
  let hx : ContDiffAt ℝ k (fun y => R • sp y) y := contDiff_sp.contDiffAt.const_smul R
  ((contDiffAt_const.add (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt)).add
    ((contDiffAt_rad h.space_scaled).fun_comp y hx)).tx hx

theorem diff_into : DifferentiableAt ℝ (into l R U) y :=
  (h.cd_into l).differentiableAt one_ne_zero

end Clear

variable (l)

theorem cd_of_into {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Clear R U y) {f : V 4 → E} (hf : ContDiffAt ℝ k (f ∘ into l R U) y) :
    ContDiffAt ℝ k f (into l R U y) := by
  have hh : ContDiffAt ℝ k (f ∘ into l R U) (out l R U (into l R U y)) := by
    rwa [out_into l h.R_pos.ne' h.U_pos.ne']
  exact (hh.comp _ (cd_out l R U (h.space_into l))).congr_of_eventuallyEq
    (Eventually.of_forall fun p => (congrArg f (into_out l h.R_pos.ne' h.U_pos.ne' p)).symm)

end

/-! ### Derivatives -/

section

variable {p : V 4} (l : Sleeve) (hs : sp p ≠ 0)
include hs

theorem diff_rad : DifferentiableAt ℝ (fun q => rad (sp q)) p :=
  (differentiableAt_rad hs).comp p (differentiable_sp p)

theorem diff_slip : DifferentiableAt ℝ slip p :=
  (differentiable_apply 0 p).sub (diff_rad hs)

theorem diff_angle : DifferentiableAt ℝ angle p :=
  (differentiableAt_dir hs).comp p (differentiable_sp p)

theorem diff_scale : DifferentiableAt ℝ (scale l) p :=
  (cd_scale l hs).differentiableAt one_ne_zero

theorem pd_zero_rad : pd 0 (fun q => rad (sp q)) p = 0 := by
  rw [pd_fun_comp (differentiableAt_rad hs) (differentiable_sp p),
    pd_sp, sp_single_zero, map_zero]

theorem pd_succ_rad (i : Fin 3) :
    pd i.succ (fun q => rad (sp q)) p = angle p i := by
  rw [pd_fun_comp (differentiableAt_rad hs) (differentiable_sp p),
    pd_sp, sp_single_succ, fderiv_rad hs, dotProduct_single, mul_one]
  rfl

theorem pd_zero_angle : pd 0 angle p = 0 := by
  unfold angle
  rw [pd_fun_comp (differentiableAt_dir hs) (differentiable_sp p),
    pd_sp, sp_single_zero, map_zero]

theorem pd_succ_angle (i : Fin 3) :
    pd i.succ angle p = (rad (sp p))⁻¹ •
      (Pi.single i 1 - angle p i • angle p) := by
  unfold angle
  rw [pd_fun_comp (differentiableAt_dir hs) (differentiable_sp p),
    pd_sp, sp_single_succ, fderiv_dir hs, dotProduct_single, mul_one]

theorem pd_zero_scale : pd 0 (scale l) p = 1 := by
  unfold scale slip
  rw [pd_add_const, pd_sub_const, pd_fun_sub (differentiable_apply 0 p) (diff_rad hs),
    pd_proj, ite_eq_left rfl, pd_zero_rad hs, sub_zero]

theorem pd_succ_scale (i : Fin 3) : pd i.succ (scale l) p = -angle p i := by
  unfold scale slip
  rw [pd_add_const, pd_sub_const, pd_fun_sub (differentiable_apply 0 p) (diff_rad hs),
    pd_proj, ite_eq_right (Ne.symm (Fin.succ_ne_zero i)), pd_succ_rad hs, zero_sub]

end

section
variable {p : V 4} {f : V 4 → ℝ}

theorem pd_inv (i) (hf : DifferentiableAt ℝ f p) (hne : f p ≠ 0) :
    pd i (fun q => (f q)⁻¹) p = - ((f p)⁻¹ ^ 2) * pd i f p := by
  have d := hasFDerivAt_inv' (𝕜 := ℝ) hne
  rw [pd_fun_comp d.differentiableAt hf, d.fderiv]
  simp; ring

theorem pd_zero_view (l : Sleeve) (hs : sp p ≠ 0) (ht : scale l p ≠ 0) :
    pd 0 l.view p = (-((l.view p 0) ^ 2)) • Pi.single 0 1 := by
  change pd 0 (fun q => tx (scale l q)⁻¹ (angle q)) p = _
  rw [pd_tx ((diff_scale l hs).fun_inv ht) (diff_angle hs),
    pd_zero_angle hs, pd_inv _ (diff_scale l hs) ht, pd_zero_scale l hs]
  rw [← tx_single_zero, ← tx_smul, smul_zero]
  rfl

theorem pd_zero_comp_view {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Sleeve) (hs : sp p ≠ 0) (ht : scale l p ≠ 0)
    {g : V 4 → E} (hg : DifferentiableAt ℝ g (l.view p)) :
    pd 0 (g ∘ l.view) p = (-((l.view p 0) ^ 2)) • pd 0 g (l.view p) := by
  rw [pd_comp hg ((cd_view l hs ht).differentiableAt one_ne_zero),
    pd_zero_view l hs ht, map_smul]
  rfl

namespace Clear

variable {R U : ℝ} {y : V 4} (h : Clear R U y) (l : Sleeve)
include h

private theorem pd_into (j) :
    pd j (into l R U) y = tx
      (U * (if 0 = j then 1 else 0) + R * pd j (fun q => rad (sp q)) y)
      (R • sp (Pi.single j 1)) := by
  have eq : into l R U =
      fun q => tx (l.early - 1 + U * q 0 + R * rad (sp q)) (R • sp q) :=
    funext fun q => by rw [into, rad_smul, abs_of_pos h.R_pos]
  have d : DifferentiableAt ℝ (fun q => l.early - 1 + U * q 0) y :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul (differentiable_apply _ _))
  have dr : DifferentiableAt ℝ (fun q => R * rad (sp q)) y :=
    (differentiableAt_const _).mul (diff_rad h.space)
  have dx : DifferentiableAt ℝ (fun q => R • sp q) y :=
    (differentiable_sp y).const_smul R
  rw [eq, pd_tx (d.fun_add dr) dx, pd_fun_add d dr, pd_const_add, pd_const_mul, pd_proj,
    pd_const_mul, pd_fun_const_smul, pd_sp]

theorem pd_zero_into :
    pd 0 (into l R U) y = U • Pi.single 0 1 := by
  rw [h.pd_into, pd_zero_rad h.space, ite_eq_left rfl, mul_zero, add_zero,
    sp_single_zero, ← tx_single_zero, ← tx_smul, smul_zero, smul_zero]

theorem pd_succ_into (i : Fin 3) :
    pd i.succ (into l R U) y = R • roll (into l R U y) i := by
  rw [h.pd_into, pd_succ_rad h.space, ite_eq_right (Ne.symm (Fin.succ_ne_zero _)),
    mul_zero, zero_add, sp_single_succ, tx_smul, roll, angle_into _ h.R_pos]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V 4 → E}

theorem pd_zero_comp (hg : DifferentiableAt ℝ g (into l R U y)) :
    pd 0 (g ∘ into l R U) y = U • pd 0 g (into l R U y) := by
  rw [pd_comp hg (h.diff_into l), h.pd_zero_into, map_smul]
  rfl

theorem pd_succ_comp (hg : DifferentiableAt ℝ g (into l R U y)) (i : Fin 3) :
    pd i.succ (g ∘ into l R U) y =
      R • fderiv ℝ g (into l R U y) (roll (into l R U y) i) := by
  rw [pd_comp hg (h.diff_into l), h.pd_succ_into, map_smul]

theorem pd_zero_view_into :
    pd 0 (l.view ∘ into l R U) y =
      U • (-((l.view (into l R U y) 0) ^ 2)) • Pi.single 0 1 := by
  have hs := h.space_into l
  have ht := (h.pos_into l).ne'
  rw [h.pd_zero_comp _ ((cd_view l hs ht).differentiableAt one_ne_zero),
    pd_zero_view l hs ht]

theorem pd_succ_view_into (i : Fin 3) :
    pd i.succ (l.view ∘ into l R U) y = (rad (sp y))⁻¹ •
      tx 0 (Pi.single i 1 - angle y i • angle y) := by
  have e : l.view ∘ into l R U = fun q => tx (U * q 0)⁻¹ (angle q) :=
    funext fun q => view_into _ h.R_pos _ _
  have d : DifferentiableAt ℝ (fun q => U * q 0) y :=
    (differentiableAt_const _).mul (differentiable_apply _ _)
  have ne : U * y 0 ≠ 0 := (mul_pos h.U_pos h.time).ne'
  rw [e, pd_tx (d.fun_inv ne) (diff_angle h.space), pd_inv _ d ne, pd_const_mul,
    pd_proj, ite_eq_right (Ne.symm (Fin.succ_ne_zero _)), pd_succ_angle h.space,
    ← tx_smul, mul_zero, mul_zero, mul_zero]

end Clear

theorem roll_eq (p : V 4) (i : Fin 3) :
    roll p i = Pi.single i.succ 1 + angle p i • Pi.single 0 1 := by
  rw [roll, ← tx_single_zero, ← tx_smul, ← tx_single_succ, ← tx_add,
    zero_add, mul_one, smul_zero, add_zero]

end

/-! ### Scales -/

/-- At slab scales and above a lower retarded threshold. -/
structure Range (l : Sleeve) (R : Hy ℝ) (p : Hy (V 4)) : Prop where
  large : 1 ≺ R
  time : Ev (R ≤ p 0 ∧ p 0 ≤ 4 * R)
  low : Ev (1 / 2 ≤ scale l p)

/-- Away from the spatial center on slab scales. -/
structure Light (l : Sleeve) (R : Hy ℝ) (p : Hy (V 4)) : Prop extends Range l R p where
  outer : R ≲ rad (sp p)

variable {l : Sleeve} {R : Hy ℝ} {p : Hy (V 4)}

theorem range_of_lane {m : Model} {z : Depth} {a : ℝ} (ha : a ≤ 1 / 2)
    (hp : Ev (p ∈ m.Lane a z.R)) : Range m.sl z.R p where
  large := by ugrow [z.gap]
  time := hp.mono fun h => h.1
  low := by
    filter_upwards [hp] with i hi
    rw [scale]
    linarith only [ha, hi.2.1]

namespace Range

variable (h : Range l R p)
include h

theorem positive : Ev (0 < R) := by ugrow [h.large, h.time]

theorem nz : Ev (R ≠ 0) := h.positive.mono fun h => ne_of_gt h

theorem time_rate : p 0 ≐ R := by ugrow [h.time, h.positive]

theorem scale_pos : Ev (0 < scale l p) := by ugrow [h.low]

theorem scale_lower : 1 ≲ scale l p := by ugrow [h.low]

theorem rad_rate : rad (sp p) ≲ R := by
  have hn : Ev (0 ≤ rad (sp p)) := Eventually.of_forall fun _ => rad_nonneg _
  have hlo := h.low
  unfold scale slip at hlo
  ugrow [hlo, h.time_rate, h.large, hn]

theorem slip_rate : slip p ≲ R := by
  unfold slip
  ugrow [h.rad_rate, h.time_rate]

theorem scale_rate : scale l p ≲ R := by
  unfold scale
  ugrow [h.slip_rate, h.large]

theorem sp_rate : ‖sp p‖ ≲ R :=
  have a : Ev (‖sp p‖ ≤ rad (sp p)) := Eventually.of_forall fun _ => norm_le_rad _
  by ugrow [a, h.rad_rate]

theorem norm_rate : ‖p‖ ≲ R := by
  have a : Ev (‖p‖ ≤ ‖p 0‖ + ‖sp p‖) :=
    Eventually.of_forall fun _ =>
      calc ‖p‖ = max ‖p 0‖ ‖sp p‖ := by rw [← norm_tx, tx_sp]
           _ ≤ _ := max_le (le_add_of_nonneg_right (norm_nonneg _))
             (le_add_of_nonneg_left (norm_nonneg _))
  ugrow [a, h.time_rate, h.sp_rate]

theorem normalized : ‖R⁻¹ • p‖ ≲ 1 := by
  simp only [norm_smul]
  ugrow [h.norm_rate]

theorem light (near : slip p ≺ R) : Light l R p := by
  refine ⟨h, ?_⟩
  unfold slip at near
  ugrow [near, h.time_rate]

theorem scale_near (near : slip p ≺ R) : scale l p ≺ R := by
  unfold scale
  ugrow [near, h.large]

theorem scale_far (far : R ≲ slip p) : R ≲ scale l p := by
  unfold scale
  ugrow [far, h.large]

end Range

namespace Light

variable (h : Light l R p)
include h

theorem nonzero : Ev (sp p ≠ 0) :=
  (show Ev (rad (sp p) ≠ 0) by ugrow [h.outer, h.large]).mono fun h =>
    fun hx => h (rad_eq_zero.mpr hx)

theorem clear : Ev (Clear R (scale l p) (center R p)) := by
  filter_upwards [h.positive, h.nonzero, h.scale_pos] with i a b c
  exact clear_center a b c

end Light

/-! ### Panel jet prices -/

/-- Regular panel-parameter regime (variables of size order one). -/
def Normal (y : Hy (V 4)) : Prop :=
  ∃ a : V 4, 0 < a 0 ∧ sp a ≠ 0 ∧ Near (𝓝 a) y

variable {y : Hy (V 4)}

namespace Normal

private theorem of_bounds (hy : ‖y‖ ≲ 1) (ht : Ev (0 < y 0)) (ht' : 1 ≲ y 0)
    (hx : 1 ≲ rad (sp y)) : Normal y := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hy
  have hc : Ev (y ∈ Metric.closedBall 0 C) :=
    hC.mono fun h => Metric.mem_closedBall.mpr (by simpa using h)
  obtain ⟨a, _, ha⟩ := near_of_isCompact (isCompact_closedBall _ _) hc
  have bt : Near (𝓝 (a 0)) (y 0) := ha.map (continuous_apply 0).continuousAt
  have bx : Near (𝓝 (rad (sp a))) (rad (sp y)) :=
    ha.map ((continuous_rad.comp continuous_sp).continuousAt)
  refine ⟨a, ?_, ?_, ha⟩
  · rw [near_nhds_iff] at bt
    simp only [Real.dist_eq] at bt
    ugrow [bt, ht, ht']
  · intro he
    rw [he, rad_zero, near_zero_iff] at bx
    exact bx hx

theorem move (hy : Normal y) {y' : Hy (V 4)} (d : ‖y' - y‖ ≺ 1) :
    Normal y' := by
  obtain ⟨a, ht, hx, ha⟩ := hy
  refine ⟨a, ht, hx, near_nhds_iff.mpr ?_⟩
  have t : Ev (dist y' a ≤ ‖y' - y‖ + dist y a) :=
    Eventually.of_forall fun _ => by rw [← dist_eq_norm]; exact dist_triangle ..
  have hn : Ev (0 ≤ dist y' a) := Eventually.of_forall fun _ => dist_nonneg
  ugrow [d, t, near_nhds_iff.mp ha, hn]

theorem jet (hy : Normal y) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V 4 → E} (hF : ∀ a, 0 < a 0 → sp a ≠ 0 → ContDiffAt ℝ ∞ F a) :
    AllJetAt .base 1 F y := by
  obtain ⟨a, ht, hx, ha⟩ := hy
  exact AllJetAt.of_near (hF _ ht hx) ha

end Normal

namespace Light

variable (h : Light l R p)
include h

private theorem normal_aux : 1 ≲ rad (R⁻¹ • sp p) := by
  simp only [rad_smul]
  ugrow [h.large, h.outer]

theorem normal : Normal (center R p) := by
  refine Normal.of_bounds ?_ (Eventually.of_forall fun _ => zero_lt_one)
    (show 1 ≲ 1 from .rfl) ?_
  · simp only [center, norm_tx, norm_smul]
    have t : Ev (max ‖(1 : ℝ)‖ (‖R⁻¹‖ * ‖sp p‖) ≤ ‖(1 : ℝ)‖ + ‖R⁻¹‖ * ‖sp p‖) :=
      Eventually.of_forall fun _ =>
        max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (norm_nonneg _))
    have n : Ev (0 ≤ max ‖(1 : ℝ)‖ (‖R⁻¹‖ * ‖sp p‖)) :=
      Eventually.of_forall fun _ => by positivity
    ugrow [t, n, h.sp_rate]
  · simp only [center, sp_tx]
    exact h.normal_aux

theorem normal_body : Normal (R⁻¹ • p) := by
  refine Normal.of_bounds h.normalized ?_ ?_ h.normal_aux
  · simp only [Pi.smul_apply, smul_eq_mul]
    ugrow [h.positive, h.time]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ugrow [h.large, h.time_rate]

end Light

/-- Take a panel at slab scales, and a normal point in it. -/
structure Window (_l : Sleeve) (R U : Hy ℝ) (y : Hy (V 4)) : Prop where
  normal : Normal y
  R_pos : Ev (0 < R)
  U_pos : Ev (0 < U)
  lower : 1 ≲ U
  upper : U ≲ R

theorem Light.window (h : Light l R p) :
    Window l R (scale l p) (center R p) :=
  ⟨h.normal, h.positive, h.scale_pos, h.scale_lower, h.scale_rate⟩

namespace Window

private theorem by_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (V 4 → E)} (c : Hy ℝ) (b : AllJetAt .base 1 F y) :
    AllJetAt .base c (fun q => c • F q) y := by
  simpa only [mul_one] using (b.const_smul (c := @c) .rfl)

private theorem by_tx {f : Hy (V 4 → ℝ)} {g : Hy (V 4 → V 3)} {c : Hy ℝ}
    (hf : AllJetAt .base c f y) (hg : AllJetAt .base c g y) :
    AllJetAt .base c (fun q => tx (f q) (g q)) y :=
  (hf.prodMk hg).map (txCLE 3).toContinuousLinearMap

variable {U : Hy ℝ} (h : Window l R U y)
include h

theorem move {y' : Hy (V 4)} (d : ‖y' - y‖ ≺ 1) :
    Window l R U y' := ⟨h.normal.move d, h.R_pos, h.U_pos, h.lower, h.upper⟩

theorem clear : Ev (Clear R U y) := by
  obtain ⟨a, ht, hx, ha⟩ := h.normal
  have he : ∀ᶠ q : V 4 in 𝓝 a, 0 < q 0 ∧ sp q ≠ 0 :=
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)).and
      (continuous_sp.continuousAt.eventually_ne hx)
  filter_upwards [h.R_pos, h.U_pos, ha.tendsto.eventually he] with i a b c
  exact ⟨a, b, c.1, c.2⟩

theorem jet_scale :
    AllJetAt .base U (scale l ∘ into l R U) y := by
  refine (by_factor U (F := fun q => q 0) (h.normal.jet fun _ _ _ =>
    (contDiff_apply ℝ ℝ 0).contDiffAt)).congr ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun q => scale_into ..

theorem jet_scale_inv :
    AllJetAt .base U⁻¹ (fun q => (scale l (into l R U q))⁻¹) y := by
  refine (by_factor U⁻¹ (F := fun q => (q 0)⁻¹) (h.normal.jet fun _ ht _ =>
    (contDiff_apply ℝ ℝ 0).contDiffAt.inv ht.ne')).congr ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun q => by
    simp only [scale_into, mul_inv, smul_eq_mul]

theorem jet_angle :
    AllJetAt .base 1 (angle ∘ into l R U) y :=
  (h.normal.jet fun _ _ hs => cd_angle hs).congr
    (h.R_pos.mono fun a => Eventually.of_forall fun q => angle_into l a _ q)

theorem jet_view :
    AllJetAt .base 1 (l.view ∘ into l R U) y :=
  by_tx (h.jet_scale_inv.mono (by ugrow [h.lower])) h.jet_angle

theorem jet_roll (i : Fin 3) :
    AllJetAt .base 1 (fun q => roll (into l R U q) i) y :=
  by_tx (h.jet_angle.apply i) (AllJetAt.const (by ugrow []))

theorem jet_sp :
    AllJetAt .base R (sp ∘ into l R U) y :=
  (by_factor R (h.normal.jet fun _ _ _ =>
    (contDiff_sp (n := 3)).contDiffAt)).congr
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => sp_into ..)

theorem jet_rad :
    AllJetAt .base R (fun q => rad (sp (into l R U q))) y :=
  (by_factor R (h.normal.jet fun a _ hs =>
    (contDiffAt_rad hs).fun_comp a contDiff_sp.contDiffAt)).congr
    (h.R_pos.mono fun t => Eventually.of_forall fun q => rad_into l t _ q)

theorem jet_rad_inv :
    AllJetAt .base R⁻¹ (fun q => (rad (sp (into l R U q)))⁻¹) y :=
  (by_factor R⁻¹ (h.normal.jet fun a _ hs =>
    ((contDiffAt_rad hs).fun_comp a contDiff_sp.contDiffAt).inv
      (rad_pos_iff.mpr hs).ne')).congr
    (h.R_pos.mono fun t => Eventually.of_forall fun q => by
      simp only [rad_into l t, mul_inv, smul_eq_mul, Pi.inv_apply])

theorem jet_slip :
    AllJetAt .base U (slip ∘ into l R U) y := by
  have hc : AllJetAt .base U (fun _ => l.early - 1) y :=
    AllJetAt.const (by ugrow [h.lower])
  exact (hc.add h.jet_scale).congr (Eventually.of_forall fun _ =>
    Eventually.of_forall fun q => by dsimp only [Function.comp_apply, scale]; ring)

theorem jet_time :
    AllJetAt .base R (fun q => into l R U q 0) y :=
  ((h.jet_slip.mono (by ugrow [h.upper])).add h.jet_rad).congr
    (Eventually.of_forall fun _ => Eventually.of_forall fun q => (sub_add_cancel ..).symm)

theorem jet_into :
    AllJetAt .base R (into l R U) y :=
  (by_tx h.jet_time h.jet_sp).congr
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => (tx_sp _).symm)

/-- In the regime of overlap also with isotropic coordinates,
cost of returning to panel coordinates from these isotropic ones.
Here `y` can in particular be the body parameter point,
in the isotropic regime away from the spatial center. -/
theorem jet_out_body (body : R ≲ U) :
    AllJetAt .base 1 (fun q => out l R U (R • q)) y := by
  have a := h.normal.jet (F := slip) (fun q _ hs =>
    (contDiff_apply ℝ ℝ 0).contDiffAt.sub
      ((contDiffAt_rad hs).fun_comp q contDiff_sp.contDiffAt))
  have t : AllJetAt .base 1 (fun q => (R / U) • slip q + (1 - l.early) / U) y :=
    ((by_factor (R / U) a).mono (by ugrow [body])).add (.const (by ugrow [h.lower]))
  refine (by_tx t (h.normal.jet fun _ _ _ =>
    (contDiff_sp (n := 3)).contDiffAt)).congr ?_
  refine h.R_pos.mono fun r => Eventually.of_forall fun q => ?_
  dsimp only [out, scale, slip]
  rw [Pi.smul_apply, sp_smul, inv_smul_smul₀ r.ne', rad_smul, abs_of_pos r,
    smul_eq_mul, smul_eq_mul]
  exact congrArg (fun t => tx t (sp q)) (by ring)

end Window

namespace Light

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {n : ℕ} {A : Hy ℝ} {f : Hy (V 4 → E)} (h : Light l R p)
include h

theorem jet_body_of_into (far : R ≲ slip p)
    (hf : JetAt b n A (f ∘ into l R (scale l p)) (center R p)) :
    JetAt b n A (fun q => f (R • q)) (R⁻¹ • p) := by
  have w : Window l R (scale l p) (R⁻¹ • p) := { h.window with normal := h.normal_body }
  have j := (w.jet_out_body (h.scale_far far) n).mono_budget (Budget.base_le b)
  refine (j.comp_left (hf.congr_point ?_) (.const n)).congr ?_
  · filter_upwards [h.nz, h.scale_pos] with i a b
    rw [smul_inv_smul₀ a, out_eq_center _ _ b.ne']
  · filter_upwards [h.nz, h.scale_pos] with i a b
    exact Eventually.of_forall fun q => (congrArg _ (into_out l a b.ne' _)).symm

theorem jet_into_of_body
    (hf : JetAt b n A (fun q => f (R • q)) (R⁻¹ • p)) :
    JetAt b n A (f ∘ into l R (scale l p)) (center R p) := by
  have j := h.window.jet_into.const_smul (c := R⁻¹) .rfl
  have j' := (j.mono (B := 1) (by ugrow []) n).mono_budget (Budget.base_le b)
  refine (j'.comp_left (hf.congr_point ?_) (.const n)).congr ?_
  · filter_upwards [h.nz] with i a
    rw [into_center l a]
  · refine h.nz.mono fun a => Eventually.of_forall fun q => ?_
    simp only [smul_inv_smul₀ a, Function.comp_apply]

end Light

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Panel
