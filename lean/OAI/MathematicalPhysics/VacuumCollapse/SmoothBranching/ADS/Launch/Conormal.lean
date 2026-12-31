module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Conormal bounds on the launch slab

Consequences of `Con`, the pointwise jet bounds used to monitor profiles
across the pulse. Relative to ordinary bounds, derivatives changing
the retarded coordinate cost a factor `w⁻¹` at that point.

* `Con.of_ordinary`, `Con.ordinary`, `Con.of_front` conversions
* `Con.comp`: test on paths, controlling the retarded coordinate
  separately at the front
* `Con.fderiv`, `Con.skim`, `Con.pd`, `Con.pd_sub`: differentiating;
  `w⁻¹` need only be charged on the non-tangential part

Many of the estimates use `Here` (on slab; budget allows `r0⁻¹`).
All jets in the sense of `AllJetAt`: all *standard* orders.

For operations not listed, one can just combine estimates at the
front in chart, or away in ordinary variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Ultra Filter
open scoped ContDiff Topology Real
open scoped FastInstances FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Coordinate formulas -/

theorem fderiv_u_apply {p : V 4} (hp : sp p ≠ 0) (v : V 4) :
    fderiv ℝ u p v = du p ⬝ᵥ v := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) 0 p).sub
    ((differentiableAt_rad hp).hasFDerivAt.comp p (spCLM 3).hasFDerivAt)
  change HasFDerivAt u _ p at h
  rw [h.fderiv]
  change v 0 - fderiv ℝ rad (sp p) (sp v) = _
  rw [fderiv_rad hp, du, neg_smul]
  conv_rhs =>
    rw [dotProduct, Fin.sum_univ_succ, tx_zero, one_mul]
    simp only [tx_succ]
  change _ = _ + (-dir (sp p)) ⬝ᵥ sp v
  rw [neg_dotProduct, ← sub_eq_add_neg]

theorem pd_u {p : V 4} (hp : sp p ≠ 0) (i : Fin 4) :
    pd i u p = du p i := by
  rw [pd, fderiv_u_apply hp, dotProduct_single, mul_one]

theorem smooth_u {p : V 4} (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ u p :=
  (contDiffAt_apply _ _ 0 p).sub ((contDiffAt_rad hp).comp p contDiff_sp.contDiffAt)

/-- The tangential part of the differential. -/
def skim (f : V 4 → F) (p : V 4) : V 4 →L[ℝ] F :=
  fderiv ℝ f p - (fderiv ℝ u p).smulRight (pd 0 f p)

private def projX : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((0 : V 4 →L[ℝ] ℝ).prod (spCLM 3))

section
open SmoothBranching.Extensions
variable [Request] [Design] [Moment]

theorem continuous_chart (p : V 4) : Continuous (chart p) :=
  (((continuous_rad.comp (continuous_const.add continuous_sp)).add continuous_const).add
    (continuous_const.mul (continuous_apply 0))).tx (continuous_const.add continuous_sp)

theorem tendsto_chart_zero (p : V 4) : Tendsto (chart p) (𝓝 0) (𝓝 p) := by
  simpa only [chart_zero] using (continuous_chart p).tendsto 0

def invChart (p q : V 4) : V 4 :=
  tx ((w p)⁻¹ * (u q - u p)) (sp q - sp p)

@[simp] theorem invChart_self (p : V 4) : invChart p p = 0 := by
  rw [invChart, sub_self, sub_self, mul_zero, tx_zero_zero]

@[simp] theorem invChart_chart (p q : V 4) : invChart p (chart p q) = q := by
  rw [invChart, u_chart, sp_chart, add_sub_cancel_left, add_sub_cancel_left,
    inv_mul_cancel_left₀ (w_pos p).ne', tx_sp]

@[simp] theorem chart_invChart (p q : V 4) : chart p (invChart p q) = q := by
  simp only [chart, invChart, sp_tx, tx_zero, add_sub_cancel,
    mul_inv_cancel_left₀ (w_pos p).ne']
  rw [add_assoc, add_sub_cancel, u, add_sub_cancel, tx_sp]

private theorem skim_chart {p z : V 4} {f : V 4 → F}
    (hf : DifferentiableAt ℝ (f ∘ chart p) z) (hne : sp (chart p z) ≠ 0) :
    skim f (chart p z) = (fderiv ℝ (f ∘ chart p) z).comp projX ∧
      pd 0 f (chart p z) = (w p)⁻¹ • pd 0 (f ∘ chart p) z := by
  let q := chart p z
  let F' := fderiv ℝ (f ∘ chart p) z
  have D (v : V 4) :
      fderiv ℝ f q v = F' (tx ((w p)⁻¹ * fderiv ℝ u q v) (sp v)) := by
    have du := ((smooth_u hne).differentiableAt (by simp)).hasFDerivAt
    have hi := (txCLE 3).hasFDerivAt.comp q (
      ((du.sub_const (u p)).const_smul ((w p)⁻¹)).prodMk
        ((spCLM 3).hasFDerivAt.sub_const (sp p)))
    change HasFDerivAt (invChart p) _ q at hi
    have hz : invChart p q = z := invChart_chart ..
    have hf' : HasFDerivAt (f ∘ chart p) F' (invChart p q) := by rw [hz]; exact hf.hasFDerivAt
    have e : (f ∘ chart p) ∘ invChart p = f := by
      funext x
      rw [Function.comp_apply, Function.comp_apply, chart_invChart]
    have h := hf'.comp q hi
    rw [e] at h
    rw [h.fderiv]
    rfl
  have dt : pd 0 f q = F' (tx (w p)⁻¹ 0) := by
    rw [pd, D, ← pd, pd_u hne, du, tx_zero, mul_one, sp_single_zero]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ f q v - (fderiv ℝ u q v) • pd 0 f q = F' (tx 0 (sp v))
    rw [D, dt, ← map_smul, ← tx_smul, smul_zero, ← map_sub, ← tx_sub,
      sub_zero, mul_comm (w p)⁻¹, sub_self]
  · change pd 0 f q = _ • F' _
    rw [dt, ← tx_single_zero, ← map_smul, ← tx_smul, mul_one, smul_zero]

end

/-! ## The chart estimates -/

variable {b : Budget} {A B : Hy ℝ}

private theorem smul_unit {f : Hy (E → F)} {x : Hy E} {s : Hy ℝ}
    (hf : AllJetAt b A f x) (hs : s ≲[b] 1) :
    AllJetAt b A (fun y => s • f y) x := by
  simpa only [one_mul] using hf.const_smul hs

/-- Radius of a jet with budget-unit radius. -/
theorem radius_comp {n : ℕ} {X : Hy (E → V n)} {x : Hy E}
    (hx : AllJetAt b 1 X x) (h : rad (X x) ≐[b] 1) :
    AllJetAt b 1 (fun z => rad (X z)) x := by
  let r : Hy ℝ := rad (X x)
  have hr : Ev (0 < r) := by
    unfold r
    ugrow [h, Ev.of_forall (rad_nonneg (X x))]
  have hj : AllJetAt b 1 rad (r⁻¹ • X x) := by
    refine AllJetAt.of_compact (isCompact_rad_eq 1) (fun y hy => contDiffAt_rad ?_) ?_
    · exact rad_pos_iff.mp (one_pos.trans_eq (Eq.symm hy))
    · refine hr.mono fun h => ?_
      exact rad_dir (rad_pos_iff.mp h)
  have hj' := (smul_unit hx (show r⁻¹ ≲[b] 1 by unfold r; ugrow [h])).comp_left hj
  refine (smul_unit hj' h.1).congr (hr.mono fun h => Eventually.of_forall fun z => ?_)
  change rad (X z) = r * rad (r⁻¹ • X z)
  rw [rad_smul, abs_of_pos (inv_pos.mpr h), mul_inv_cancel_left₀ h.ne']

variable [Request] [Design]

section
variable [Moment]

private theorem small : r0 < 1 := r0_lt_h.trans (h_lt_d.trans d_lt_one)

private theorem slab_small {p : V 4} (hp : p ∈ sparkSlab) :
    ‖p‖ ≤ 2 ∧ w p ≤ 5 := by
  have ht : |p 0| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hp.1, small, r0_pos]
  have hr : rad (sp p) ≤ 2 := hp.2.trans (by linarith only [Real.pi_le_four])
  constructor
  · rw [← tx_sp p, norm_tx]
    exact max_le ht ((norm_le_rad _).trans hr)
  · have hu : |u p| ≤ 4 := by
      apply (abs_sub ..).trans
      rw [abs_of_nonneg (rad_nonneg _)]
      linarith only [ht, hr]
    rw [w, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    calc
      _ ≤ |u p|^2 + m^2 := by rw [sq_abs]
      _ ≤ 4^2 + 1^2 := by
        have hm := m_pos
        have h := ((m_lt_M.trans M_lt_h).trans h_lt_d).trans d_lt_one
        gcongr
      _ ≤ _ := by norm_num

end

variable [Scene]

/-- Conditions for free use of the chart estimates. -/
structure Here (b : Budget) (p : Hy (V 4)) : Prop where
  slab : Ev (p ∈ sparkSlab)
  rate : r0 ≐[b] 1

abbrev Front (p : Hy (V 4)) : Prop := Ev (|u p| ≤ r0 / 4)
abbrev Away (p : Hy (V 4)) : Prop := Ev (r0 / 8 ≤ |u p|)

variable {p : Hy (V 4)}

theorem away_of_not (hn : ¬ Front p) : Away p :=
  (ev_not.mpr hn).mono fun h => (show r0 / 8 ≤ r0 / 4 by
    linarith only [r0_pos]).trans (le_of_not_ge h)

namespace Here

variable (hp : Here b p)
include hp

theorem norm_bound : ‖p‖ ≲[b] 1 :=
  (Budget.Bound.of_le (Ev.of_forall (norm_nonneg p))
    (hp.slab.mono fun h => (slab_small h).1)).trans (.const 2)

theorem w_bound : w p ≲[b] 1 :=
  (Budget.Bound.of_le (Ev.of_forall (w_pos p).le)
    (hp.slab.mono fun h => (slab_small h).2)).trans (.const 5)

theorem w_away (ha : Away p) : w p ≐[b] 1 := by
  have h := ha.mono fun h => h.trans (abs_u_le_w p)
  exact ⟨hp.w_bound, hp.rate.2.trans (by ugrow [h, Ev.of_forall r0_pos])⟩

theorem front_radius (hf : Front p) :
    Ev (r0 / 2 ≤ rad (sp p) ∧ rad (sp p) ≤ 2 * r0) :=
  (hp.slab.and hf).mono fun h => by
    unfold u at h
    constructor <;> linarith only [abs_le.mp h.1.1, abs_le.mp h.2]

theorem rad_unit (hf : Front p) : rad (sp p) ≐[b] 1 := by
  ugrow [hp.rate, hp.front_radius hf, Ev.of_forall r0_pos]

theorem ne (hf : Front p) : Ev (sp p ≠ 0) :=
  (hp.front_radius hf).mono fun h => rad_pos_iff.mp ((half_pos r0_pos).trans_le h.1)

theorem id_jet : AllJetAt b 1 (fun q => q) p := AllJetAt.id hp.norm_bound
theorem rad_jet (hf : Front p) : AllJetAt b 1 (fun q => rad (sp q)) p :=
  radius_comp (hp.id_jet.map (spCLM 3)) (hp.rad_unit hf)

theorem u_jet (hf : Front p) : AllJetAt b 1 u p :=
  (hp.id_jet.apply 0).sub (hp.rad_jet hf)

theorem chart_jet (hf : Front p) : AllJetAt b 1 (chart p) 0 := by
  have hi : AllJetAt b 1 (fun q : V 4 => q) 0 := AllJetAt.id (.const _)
  have hy : AllJetAt b 1 (fun q : V 4 => sp p + sp q) 0 :=
    (AllJetAt.const (hp.id_jet.map (spCLM 3)).val).add (hi.map (spCLM 3))
  have hr : rad (sp p + sp 0) ≐[b] 1 := by
    simp only [sp_zero, add_zero]; exact hp.rad_unit hf
  have ht := ((radius_comp hy hr).add (.const (hp.u_jet hf).val)).add
    (smul_unit (hi.apply 0) hp.w_bound)
  exact (ht.prodMk hy).map (txCLE 3).toContinuousLinearMap

end Here

variable {X : Hy (E → V 4)} {x : Hy E}

theorem invChart_comp (hX : AllJetAt b 1 X x) (he : Ev (X x = p))
    (hu : AllJetAt b (w p) (u ∘ X) x) :
    AllJetAt b 1 (invChart p ∘ X) x := by
  have hp : ‖p‖ ≲[b] 1 :=
    (Budget.Bound.of_abs_le (he.mono fun h => by rw [← h])).trans hX.val
  have hup : ‖u p‖ ≲[b] w p := Budget.Bound.of_le
    (.of_forall (norm_nonneg _)) (.of_forall (abs_u_le_w p))
  have hi : (w p)⁻¹ ≲[b] (w p)⁻¹ := by ugrow []
  have ht := ((hu.sub (.const hup)).const_smul hi).mono
    (show (w p)⁻¹ * w p ≲[b] 1 by ugrow [])
  have hy := (hX.map (spCLM 3)).sub ((AllJetAt.const hp).map (spCLM 3))
  exact (ht.prodMk hy).map (txCLE 3).toContinuousLinearMap

/-! ## Conversions -/

variable {f g : Hy (V 4 → F)}

/-- Path estimate via a chart estimate. -/
theorem comp_of_chart (h : AllJetAt b A (f ∘ chart p) 0)
    (hX : AllJetAt b 1 X x) (he : Ev (X x = p))
    (hu : AllJetAt b (w p) (u ∘ X) x) :
    AllJetAt b A (f ∘ X) x := by
  have hc : Ev ((0 : V 4) = invChart p (X x)) :=
    he.mono fun h => by rw [h, invChart_self]
  refine ((invChart_comp hX he hu).comp_left (h.congr_point hc)).congr
    (Ev.of_forall (Eventually.of_forall ?_))
  intro z
  change f (X z) = f (chart p (invChart p (X z)))
  rw [chart_invChart]

namespace Con

/-- Test a conormal estimate with a path which, in case `p` is at the front,
respects the width in the retarded direction. -/
theorem comp (h : Con b A f p) (hX : AllJetAt b 1 X x) (he : Ev (X x = p))
    (hu : Front p → AllJetAt b (w p) (u ∘ X) x) :
    AllJetAt b A (f ∘ X) x := by
  by_cases hf : Front p
  · exact comp_of_chart (h.front hf) hX he (hu hf)
  · exact hX.comp_left ((h.away (away_of_not hf)).congr_point (he.mono fun h => h.symm))

theorem ordinary (h : Con b A f p) (hp : Here b p) (hw : w p ≐[b] 1) :
    AllJetAt b A f p :=
  h.comp hp.id_jet (.of_forall rfl) fun hf => (hp.u_jet hf).mono hw.2

theorem of_ordinary (hp : Here b p) (h : AllJetAt b A f p) :
    Con b A f p where
  front hf := (hp.chart_jet hf).comp_left
    (h.congr_point (.of_forall (chart_zero p).symm))
  away _ := h

theorem of_front (hp : Here b p) (hf : Front p)
    (h : AllJetAt b A (f ∘ chart p) 0) :
    Con b A f p where
  front _ := h
  away ha := comp_of_chart h hp.id_jet (.of_forall rfl)
    ((hp.u_jet hf).mono (hp.w_away ha).2)

theorem of_not_front (hn : ¬ Front p) (h : AllJetAt b A f p) :
    Con b A f p where
  front hf := (hn hf).elim
  away _ := h

/-! ## Operations -/

theorem val (h : Con b A f p) : ‖f p‖ ≲[b] A := by
  by_cases hf : Front p
  · simpa only [Function.comp_apply, chart_zero] using (h.front hf).val
  · exact (h.away (away_of_not hf)).val

theorem mono (h : Con b A f p) (hA : A ≲[b] B) :
    Con b B f p where
  front hf := (h.front hf).mono hA
  away ha := (h.away ha).mono hA

theorem mono_budget (h : Con b A f p) {c : Budget} (hb : b ≤ c) :
    Con c A f p where
  front hf := (h.front hf).mono_budget hb
  away ha := (h.away ha).mono_budget hb

theorem congr (h : Con b A f p) (he : Ev (g =ᶠ[𝓝 p] f)) :
    Con b A g p where
  front hf := (h.front hf).congr (he.mono fun e => e.comp_tendsto (tendsto_chart_zero p))
  away ha := (h.away ha).congr he

theorem zero : Con b A (fun _ => (0 : F)) p where
  front _ := .zero
  away _ := .zero

theorem add (h : Con b A f p) (g' : Con b A g p) :
    Con b A (fun z => f z + g z) p where
  front hf := (h.front hf).add (g'.front hf)
  away ha := (h.away ha).add (g'.away ha)

theorem sub (h : Con b A f p) (g' : Con b A g p) :
    Con b A (fun z => f z - g z) p where
  front hf := (h.front hf).sub (g'.front hf)
  away ha := (h.away ha).sub (g'.away ha)

theorem map (L : F →L[ℝ] E) (h : Con b A f p) :
    Con b A (fun z => L (f z)) p where
  front hf := (h.front hf).map L
  away ha := (h.away ha).map L

/-! ## Differentiation -/

end Con

open ContinuousLinearMap (compL smulRightL)

private theorem chart_jet_skim (hj : AllJetAt b A (f ∘ chart p) 0) (hne : Ev (sp p ≠ 0)) :
    AllJetAt b A (skim f ∘ chart p) 0 ∧ AllJetAt b (A / w p) (pd 0 f ∘ chart p) 0 := by
  have he : Ev (∀ᶠ z in 𝓝 0,
      skim f (chart p z) = (fderiv ℝ (f ∘ chart p) z).comp projX ∧
      pd 0 f (chart p z) = (w p)⁻¹ • pd 0 (f ∘ chart p) z) := by
    refine ((hj 1).cd.and hne).mono fun ⟨hd, hn⟩ => ?_
    have hc := (tendsto_chart_zero p).eventually
      (continuous_sp.continuousAt.eventually_ne hn)
    filter_upwards [hd.eventually (by simp), hc] with z hz zn
    exact skim_chart (hz.differentiableAt (by simp)) zn
  constructor
  · exact (hj.fderiv.map ((compL ℝ (V 4) (V 4) F).flip projX)).congr
      (he.mono fun h => h.mono fun _ hz => hz.1)
  · have hw : (w p)⁻¹ ≲[b] (w p)⁻¹ := by ugrow []
    exact (((hj.pd 0).const_smul hw).mono (by ugrow [])).congr
      (he.mono fun h => h.mono fun _ hz => hz.2)

/-- Ordinary derivative, with a loss of `(w p)⁻¹`. -/
theorem Con.fderiv (h : Con b A f p) (hp : Here b p) :
    Con b (A / w p) (fderiv ℝ f) p := by
  have hw : A ≲[b] A / w p := by ugrow [hp.w_bound, Ev.of_forall (w_pos p)]
  by_cases hf : Front p
  · obtain ⟨hs, hd⟩ := chart_jet_skim (h.front hf) (hp.ne hf)
    have hu := (hp.chart_jet hf).comp_left
      ((hp.u_jet hf).fderiv.congr_point (.of_forall (chart_zero p).symm))
    have h₀ := hu.bilinear (smulRightL ℝ (V 4) F) hd
    simp only [one_mul] at h₀
    refine Con.of_front hp hf (((hs.mono hw).add h₀).congr ?_)
    apply Ev.of_forall
    intro _
    apply Eventually.of_forall
    intro z
    exact (sub_add_cancel _ _).symm
  · exact Con.of_not_front hf ((h.away (away_of_not hf)).fderiv.mono hw)

/-- Tangential part `df - (∂₀f) du` of the derivative, with no loss. -/
theorem Con.skim (h : Con b A f p) (hp : Here b p) (hf : Front p) :
    Con b A (skim f) p :=
  Con.of_front hp hf (chart_jet_skim (h.front hf) (hp.ne hf)).1

theorem Con.pd (h : Con b A f p) (hp : Here b p) (i : Fin 4) :
    Con b (A / w p) (pd i f) p :=
  (h.fderiv hp).map (ContinuousLinearMap.apply ℝ F (Pi.single i 1))

theorem Con.pd_sub (h : Con b A f p) (hp : Here b p) (hf : Front p) (i : Fin 4) :
    Con b A (fun q => SmoothBranching.pd i f q - du q i • SmoothBranching.pd 0 f q) p := by
  have hs := (h.skim hp hf).map (ContinuousLinearMap.apply ℝ F (Pi.single i 1))
  refine hs.congr ((hp.ne hf).mono fun hn => ?_)
  filter_upwards [continuous_sp.continuousAt.eventually_ne hn] with q hq
  rw [← pd_u hq]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
