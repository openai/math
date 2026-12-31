module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DampingCycleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Spherical applications

* A stationary background criterion. When all two-sided trapping is
  on the sheet, sheet direction speed is zero, multiplier has constant
  rate κ, there is a calm bound at every rate greater than |κ|.
* Splitting across a one-way cylinder.
* Mean frequency rate on a slow swim.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

section
open scoped RealArith
open Ultra Chamber Bichar Geometry Set Filter Real
open scoped Topology FastInstances

/-! ## Stationary criterion -/

section
open Geometry.Sheet
variable {ν P κ : ℝ} {g : Met} {K : Set (V 3)} {h : Sheet}

private theorem decays {σ w : ℝ} {f : Score} {x : V 3}
    (hσ : |σ| = 1) (C : ℝ) (hw : |κ| < w)
    (hf : ∀ s t, f s x t = C * exp (κ * (t - s))) :
    DecayAt σ (f * exponential (-w * σ)) (fun _ => x) := by
  have hr : 0 < w - κ * σ := by
    rw [sub_pos]
    exact lt_of_le_of_lt (le_abs_self _) (by rwa [abs_mul, hσ, mul_one])
  refine decayAt_of_bound (C := C) ?_ hr
  rintro s y t rfl -
  simp only [Pi.mul_apply, hf, exponential]
  rw [mul_assoc, ← exp_add, neg_sub, sub_mul, mul_assoc κ σ σ]
  have hs : σ * σ = 1 := by rw [← pow_two, ← sq_abs, hσ, one_pow]
  rw [hs, mul_one, neg_mul, sub_mul, neg_mul, ← sub_eq_add_neg]

variable [RayAPI] [QuotientAPI]

private theorem gain_sheet
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hs : ∀ s x t, rad x = 1 → h.step g s x t = x)
    (hm : ∀ s x t, rad x = 1 → h.m g s x t = exp (κ * (t - s)))
    {x : V 3} (hx : rad x = 1)
    {σ w : ℝ} (hw : |κ| < w) (hσ : |σ| = 1) :
    ∃ C : ℝ, ∀ s t, 0 ≤ σ * (t - s) →
      gain g s (h.phase s x) t ≤ exp (C + w * (σ * (t - s))) := by
  have hq : h.Orbit g (fun _ => x) := ⟨fun _ => hx, fun _ _ => hs _ _ _ hx⟩
  let M := ‖fderiv ℝ angle x‖
  have hb (s t : ℝ) : h.b g s x t = M := by
    have he : (fun y => h.step g s y t) = angle := by
      funext y
      rw [← hv.canonical.step, hs _ _ _ (rad_angle y)]
    rw [Sheet.b, Sheet.jac, he]
  have hf : h.Tame g (exponential (-w * σ)) := tame_exponential _
  have hd := decayAt_phase hv hp hσ hq hf
    (decays hσ 1 hw fun s t => by rw [one_mul, hm _ _ _ hx])
    (decays hσ M hw fun s t => by
      simp only [Pi.mul_apply, hm _ _ _ hx, Sheet.a, hs _ _ _ hx, hb]
      rw [mul_comm])
    (decays (κ := 0) hσ M (by simpa using (abs_nonneg _).trans_lt hw) fun s t => by simp [hb])
  obtain ⟨C, r, hC, hr, hbd⟩ := hd.bound hσ ((hv.raw.tame_phase hp).mul hf) hq
  refine ⟨log C, fun s t ht => ?_⟩
  have hl : gain g s (h.phase s x) t * exp (-w * σ * (t - s)) ≤ C :=
    (hbd s x t rfl ht).trans (mul_le_of_le_one_right hC.le (by
      rw [exp_le_one_iff, mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ht))
  rw [mul_assoc, neg_mul, exp_neg, ← div_eq_mul_inv] at hl
  rw [exp_add, exp_log hC]
  exact (div_le_iff₀ (exp_pos _)).mp hl

private theorem of_sheet
    (hK : IsCompact K)
    (hg : ∀ z ∈ tube K, Regular g z)
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hs : ∀ s x t, rad x = 1 → h.step g s x t = x)
    (hm : ∀ s x t, rad x = 1 → h.m g s x t = exp (κ * (t - s)))
    (hk : |κ| < ν)
    (ho : h.Only g (tube K)) :
    Calm ν g K := by
  rw [calm_iff_rate]
  apply rate_of_test hK hg hp.pos hp.metric ((abs_nonneg _).trans_lt hk)
  intro s e he
  obtain ⟨x, hx, rfl⟩ : ∃ x, rad x = 1 ∧ e = h.phase s x := by
    have hd := ho s e (fun t => (he t).through)
    rw [normed_eq (he s).unit, Sheet.defect, sub_eq_zero] at hd
    exact ⟨_, rad_angle e.1, by rw [phase, ← hd, recoverPhase]⟩
  obtain ⟨w, hw, hw'⟩ := exists_between hk
  obtain ⟨A, hA⟩ := gain_sheet hv hp hs hm hx hw abs_one
  obtain ⟨B, hB⟩ := gain_sheet hv hp hs hm hx hw (show |(-1 : ℝ)|=1 by simp)
  refine ⟨w, hw', max 0 (max A B), fun d hd => charge_le.mpr ⟨?_, fun _ => ⟨?_, ?_⟩⟩⟩
  · rw [← Sheet.m, hm _ _ _ hx, log_exp, abs_mul, show s - d - s = -d by rarith,
        abs_neg, abs_of_nonneg (zero_le_one.trans hd)]
    exact (mul_le_mul_of_nonneg_right hw.le (zero_le_one.trans hd)).trans
      (le_add_of_nonneg_left (le_max_left ..))
  · refine (hB s (s - d) (by rarith [hd])).trans (exp_le_exp.mpr ?_)
    rw [show -1 * (s - d - s) = d by rarith]
    exact add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _
  · rw [hv.invariant, hs _ _ _ hx]
    refine (hA (s - d) s (by rarith [hd])).trans (exp_le_exp.mpr ?_)
    rw [one_mul, sub_sub_cancel]
    exact add_le_add_left ((le_max_left ..).trans (le_max_right ..)) _

end

/-! ## Splitting a chamber -/

section
variable {s t r R σ ν : ℝ} {f : ℝ → ℝ}

private def single (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, f x ≤ 0) ∨ (∀ x ∈ I, 0 ≤ f x)

private theorem split_pos (hst : s ≤ t)
    (hc : ∀ x ∈ Icc s t, ContinuousAt f x)
    (hd : ∀ x ∈ Icc s t, f x = 0 → ∃ d > 0, HasDerivAt f d x) :
    ∃ u ∈ Icc s t, single f (Icc s u) ∧ single f (Icc u t) := by
  let S := f ⁻¹' Ici 0
  have hc' : ContinuousOn f (Icc s t) := fun _ hx => (hc _ hx).continuousWithinAt
  have hk : IsCompact (Icc s t ∩ S) :=
    isCompact_Icc.of_isClosed_subset
      (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  by_cases hn : (Icc s t ∩ S).Nonempty
  swap
  · have hl : ∀ x ∈ Icc s t, f x ≤ 0 :=
      fun x hx => le_of_not_ge fun h => hn ⟨x, hx, h⟩
    exact ⟨s, left_mem_Icc.mpr hst,
      .inl fun x hx => hl x ⟨hx.1, hx.2.trans hst⟩, .inl hl⟩
  obtain ⟨u, ⟨hu, hm⟩, hl⟩ := hk.exists_isLeast hn
  refine ⟨u, hu, ?_, .inr ?_⟩
  · by_contra hh
    unfold single at hh
    push Not at hh
    obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := hh
    have he : x = u := hx.2.antisymm (hl ⟨⟨hx.1, hx.2.trans hu.2⟩, hx'.le⟩)
    subst x
    have hi : Icc y u ⊆ Icc s t := Icc_subset_Icc hy.1 hu.2
    obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hy.2 (hc'.mono hi) ⟨hy'.le, hx'.le⟩
    have he : z = u := hz.2.antisymm (hl ⟨hi hz, hz'.ge⟩)
    subst z
    exact hx'.ne' hz'
  · have hi : Icc u t ⊆ Icc s t := Icc_subset_Icc hu.1 le_rfl
    have he : IsClosed (S ∩ Icc u t) := by
      rw [inter_comm]; exact (hc'.mono hi).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    suffices Icc u t ⊆ S from fun _ hx => this hx
    refine he.Icc_subset_of_forall_mem_nhdsWithin hm ?_
    rintro x ⟨hx, hx'⟩
    have hx'' := hi ⟨hx'.1, hx'.2.le⟩
    rcases (show 0 ≤ f x from hx).eq_or_lt with h | h
    · obtain ⟨d, hd₀, hd⟩ := hd _ hx'' h.symm
      filter_upwards
        [(hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually (le_mem_nhds hd₀),
         self_mem_nhdsWithin] with y hy hy'
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy'), zero_mul, sub_nonneg, ← h] at hy
      exact hy
    · exact mem_nhdsWithin_of_mem_nhds ((hc _ hx'') (le_mem_nhds h))

private theorem split_sign (hst : s ≤ t)
    (hc : ∀ x ∈ Icc s t, ContinuousAt f x)
    (hd : ∀ x ∈ Icc s t, f x = 0 → ∃ d, 0 < σ * d ∧ HasDerivAt f d x) :
    ∃ u ∈ Icc s t, single f (Icc s u) ∧ single f (Icc u t) := by
  rcases le_total 0 σ with h | h
  · apply split_pos hst hc
    intro x hx he
    obtain ⟨d, hd, hder⟩ := hd x hx he
    exact ⟨d, pos_of_mul_pos_right hd h, hder⟩
  · have h' (x) (hx : x ∈ Icc s t) (he : -f x = 0) :
        ∃ d > 0, HasDerivAt (fun y => -f y) d x := by
      obtain ⟨d, hd, hder⟩ := hd x hx (neg_eq_zero.mp he)
      rw [← neg_mul_neg] at hd
      exact ⟨_, pos_of_mul_pos_right hd (neg_nonneg.mpr h), hder.neg⟩
    obtain ⟨u, hu, h₁, h₂⟩ := split_pos hst (fun _ hx => (hc _ hx).neg) h'
    simp only [single, Pi.neg_apply, neg_nonneg, neg_nonpos] at h₁ h₂
    exact ⟨u, hu, h₁.symm, h₂.symm⟩

variable {g : Met} {e : Phase}

private def dist (r : ℝ) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  rad (pRay g s e t).1 - r

private theorem split_block
    (hr : 0 < r)
    (ht : ∀ z : V 4, rad (sp z) = r →
      (Cone.ofSlice (g z)).temporal (σ • tx 0 (sp z)))
    (hst : s ≤ t) (hl : Lives g s e t) :
    ∃ u ∈ Icc s t, single (dist r g s e) (Icc s u) ∧
      single (dist r g s e) (Icc u t) := by
  have hm (x) (hx : x ∈ Icc s t) : Lives g s e x := hl.sub (mem_uIcc.mpr (.inl hx))
  apply split_sign (σ := σ) hst
  · exact fun _ hx => (continuous_rad.continuousAt.comp
      (hm _ hx).deriv.continuousAt.fst).sub continuousAt_const
  intro x hx he
  let a := (ray g s e x).1
  let v := sp (tang (g (tx x a)) (ray g s e x).2)
  have ha : rad a = r := sub_eq_zero.mp he
  have ha' := ha.symm ▸ hr
  have h := hm x hx
  have hd : HasDerivAt (fun y => (ray g s e y).1) v x := h.deriv.fst
  have hn := rad_pos_iff.mp ha'
  have hl := (differentiableAt_rad hn).hasFDerivAt.comp_hasDerivAt
    (f := fun y => (ray g s e y).1) x hd
  refine ⟨_, ?_, hl.sub_const r⟩
  have hn' : tang (g (tx x a)) (ray g s e x).2 ≠ 0 := by
    intro he; simpa [tang] using congrFun he 0
  specialize ht (tx x a) (by simpa) _
    (tang_causal h.finish.1.sliced h.finish.2) hn'
  rw [sp_tx, smul_dotProduct, smul_eq_mul, dotProduct_comm, dot_tx, mul_zero, zero_add,
    dotProduct_comm] at ht
  rw [fderiv_rad hn, dir, smul_dotProduct, smul_eq_mul, mul_left_comm]
  exact mul_pos (inv_pos.mpr ha') ht

private theorem split
    (hi : Calm ν g {x | rad x ≤ r})
    (ho : Calm ν g {x | rad x ∈ Icc r R})
    (hr : 0 < r)
    (ht : ∀ z : V 4, rad (sp z) = r →
      (Cone.ofSlice (g z)).temporal (σ • tx 0 (sp z))) :
    Calm ν g {x | rad x ≤ R} := by
  rw [calm_iff_rate] at hi ho ⊢
  have hν := hi.pos
  obtain ⟨a, ha, C, hi⟩ := hi
  obtain ⟨b, hb, D, ho⟩ := ho
  have h (s : ℝ) (e : Phase) (t : ℝ) (hst : s ≤ t) (hl : Block g {x | rad x ≤ R} s e t)
      (hs : single (dist r g s e) (Icc s t)) :
      score true g s e t ≤ max C D + max a b * (t - s) := by
    rw [← uIcc_of_le hst] at hs
    rw [← abs_of_nonneg (sub_nonneg.mpr hst)]
    rcases hs with hi'|ho'
    · refine (hi _ _ _ ⟨⟨hl.lives, fun x hx => ?_⟩, hl.unit⟩).trans
        (add_le_add (le_max_left ..)
          (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)))
      simp only [Chamber.tube, mem_ofPred, sp_tx]
      exact sub_nonpos.mp (hi' x hx)
    · refine (ho _ _ _ ⟨⟨hl.lives, fun x hx => ?_⟩, hl.unit⟩).trans
        (add_le_add (le_max_right ..)
          (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)))
      refine ⟨?_, hl.through.mem _ hx⟩
      rw [sp_tx]
      exact sub_nonneg.mp (ho' x hx)
  apply rate_of_le hν (max_lt ha.2 hb.2) (2 * max C D)
  intro s e t hst hl
  obtain ⟨u, hu, h₁, h₂⟩ := split_block hr ht hst hl.lives
  have hbl := hl.sub (mem_uIcc.mpr (.inl hu))
  have he (x) (hx : x ∈ Icc u t) :
      dist r g u (pRay g s e u) x = dist r g s e x := by
    rw [dist, hbl.lives.p_comp
      (hl.sub (mem_uIcc.mpr (.inl ⟨hu.1.trans hx.1, hx.2⟩))).lives, dist]
  have h₂' : single (dist r g u (pRay g s e u)) (Icc u t) :=
    h₂.imp (fun hf x hx => (he x hx).trans_le (hf _ hx))
      (fun hf x hx => (hf _ hx).trans_eq (he x hx).symm)
  refine (score_sub hbl.lives hl.lives).trans ((add_le_add
    (h _ _ _ hu.1 hbl h₁) (h _ _ _ hu.2 (hbl.change hl) h₂')).trans ?_)
  rarith

end

/-! ## Mean rate -/

open Sphere intervalIntegral

variable {f : ℝ → ℝ}

private def budget (f : ℝ → ℝ) (P t : ℝ) := ∫ x in (0 : ℝ)..t, f (x / P)

private theorem pay (hc : Continuous f) (hp : Function.Periodic f 1)
    {P : ℝ} (hP : 0 < P) :
    ∃ C, ∀ s t, budget f P t - budget f P s ≤ C + (∫ x in (0 : ℝ)..1, f x) * (t - s) := by
  let m := ∫ x in (0 : ℝ)..1, f x
  have hi := (hc.comp (continuous_id.div_const P)).intervalIntegrable
    (μ := MeasureTheory.volume)
  simp only [Function.comp_def, id_eq] at hi
  let rest (x : ℝ) := budget f P x - m * x
  have hcont : Continuous rest :=
    (continuous_primitive hi _).sub (continuous_const.mul continuous_id)
  have hper : Function.Periodic rest P := by
    intro t
    have hd : budget f P (t + P) - budget f P t = P * m := by
      rw [budget, budget, integral_interval_sub_left (hi _ _) (hi _ _),
        integral_comp_div f hP.ne', add_div, div_self hP.ne',
        hp.intervalIntegral_add_eq _ 0, zero_add]
      rfl
    unfold rest
    rarith [hd]
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := 0) (b := P)).exists_bound_of_continuousOn hcont.continuousOn
  have hb (x) : -C ≤ rest x ∧ rest x ≤ C := by
    obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico hP x 0).exists
    rw [zero_add] at hk
    rw [← (hper.zsmul k).sub_eq]
    exact abs_le.mp (hC _ ⟨hk.1, hk.2.le⟩)
  refine ⟨2 * C, fun s t => ?_⟩
  unfold rest m at hb
  rarith [(hb s).1, (hb t).2]

theorem makeCycleAPI [Sheet.RayAPI] [Sheet.QuotientAPI] : CycleAPI where
  of_sheet := of_sheet
  split := split
  freq {n P Q g c seed U K f} h hK hU hc hp hs := by
    simp only [freq_iff_rate] at hs ⊢
    apply rate_transfer (w := budget f Q) hK ?_ ?_
      ((h.big.ev (eventually_gt_atTop 0)).mono fun hP => pay hc hp hP)
    · exact integral_pos zero_lt_one hc.continuousOn (fun x _ => (hs x).pos.le)
        ⟨0, ⟨le_rfl, zero_le_one⟩, (hs 0).pos⟩
    · intro t
      obtain ⟨u, hu⟩ := exists_tick Q t
      refine ⟨f u, ⟨t, 0, seed u, ?_, tracks_of_lite hK (h.plus hu).toLite hU, (hs u).test⟩, ?_⟩
      · simp only [sub_self]; exact tendsto_const_nhds
      · intro s hst d hd b hb
        have hfin := bound_one_iff.mpr
          ⟨|d| + 1, hd.tendsto.abs.eventually (ge_mem_nhds (lt_add_one _))⟩
        filter_upwards [hu.integral_lower h.big hc hp hst hfin hb] with i hi
        have hci : Continuous (fun x => f (x / Q)) := hc.comp (continuous_id.div_const Q)
        rw [mul_comm, budget, budget, integral_interval_sub_left
          (hci.intervalIntegrable _ _) (hci.intervalIntegrable _ _)]
        exact hi

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Damping.makeCycleAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
