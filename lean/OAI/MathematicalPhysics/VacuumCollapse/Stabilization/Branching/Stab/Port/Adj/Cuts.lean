module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Canopy
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

/-!
# Cutoffs around the missing line

A cutoff from the tip is built from two masks, each independent of one
spatial coordinate. Estimates in polynomial budgets; estimates when dressing.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped ContDiff Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

section

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E]

lemma cb_comp {B : Budget} {f : Hy (M → E)} {g : E → F}
    {x} (hf : CB B f x 1) {s} (hg : Test g s) :
    CB B (fun y => g (f y)) x 1 :=
  hf.lift fun _ h => h.comp_left ((hg.btest.sjet _).mono_budget (Budget.base_le _))

open Metric

lemma cap_exists : ∃ f : E → ℝ, Test f (ball 0 4) ∧ ∀ x ∈ closedBall 0 2, f =ᶠ[𝓝 x] 1 :=
  exists_cutoff (isCompact_closedBall ..) fun _ hx =>
    isOpen_ball.mem_nhds (lt_of_le_of_lt (mem_closedBall.mp hx) (by norm_num))

def cap : E → ℝ := cap_exists.choose

lemma cap_test : Test (cap (E := E)) (ball 0 4) := cap_exists.choose_spec.1

lemma cap_one {x : E} (hx : ‖x‖ ≤ 2) : cap =ᶠ[𝓝 x] 1 :=
  cap_exists.choose_spec.2 _ (mem_closedBall_zero_iff.mpr hx)

lemma cap_lt {x : E} (hx : cap x ≠ 0) : ‖x‖ < 4 :=
  mem_ball_zero_iff.mp (cap_test.support (subset_tsupport _ hx))

end

namespace Canopy
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

def erase (i : Fin 4) (x : M) (j : Fin 4) : ℝ := if j = i then 0 else x j

lemma erase_norm (i : Fin 4) (x : M) : ‖erase i x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  unfold erase
  split
  · rw [norm_zero]; exact norm_nonneg _
  · exact norm_le_pi_norm x j

lemma erase_cd (i : Fin 4) : ContDiff ℝ ∞ (erase i) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases h : j = i
  · simp only [erase, ite_eq_left h]
    exact contDiff_const
  · simp only [erase, ite_eq_right h]
    exact contDiff_apply ..

variable [Cal.SiteCore] (c : Canopy b)

def mask (i : Fin 4) (δ : ℝ) (x : M) :=
  1 - cap (δ⁻¹ • erase i (c.r x))

def cut (δ : ℝ) (x : M) :=
  c.mask 1 δ x + (1 - c.mask 1 δ x) * c.mask 2 δ x

lemma mask_cd (i : Fin 4) (δ) : ContDiff ℝ ∞ (c.mask i δ) :=
  contDiff_const.sub (cap_test.cd.comp (((erase_cd i).comp c.r_cd).const_smul _))

lemma cut_cd (δ) : ContDiff ℝ ∞ (c.cut δ) :=
  (c.mask_cd ..).add ((contDiff_const.sub (c.mask_cd ..)).mul (c.mask_cd ..))

lemma cut_periodic (δ) : Function.Periodic (c.cut δ) (tx b.P 0) :=
  fun x => by simp only [cut, mask, c.r_periodic x]

lemma mask_cb (i : Fin 4) {δ : Hy ℝ} (hd : Size δ) (x) :
    CB (losses δ) (c.mask i δ) x 1 := by
  have he : Sm (fun y => erase i (c.r y)) x :=
    .of_forall fun _ => ((erase_cd i).comp c.r_cd).contDiffAt
  refine (CB.const (by rw [norm_one])).sub (cb_comp
    (CB.smul (CB.const ?_) (he.cb.mono_budget (Budget.base_le _)) |>.mul_one)
    cap_test)
  simpa only [Real.norm_eq_abs] using hd.inv.abs

lemma cut_cb {δ : Hy ℝ} (hd : Size δ) (x) :
    CB (losses δ) (c.cut δ) x 1 :=
  (c.mask_cb 1 hd x).add ((CB.const (by rw [norm_one])).sub (c.mask_cb 1 hd x)
    |>.smul (c.mask_cb 2 hd x) |>.mul_one)

lemma mask_zero (i) {δ} (hd : 0 < δ) {x} (hx : c.d x ≤ 2 * δ) :
    c.mask i δ x = 0 := by
  have e : ‖δ⁻¹ • erase i (c.r x)‖ ≤ 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd, mul_comm]
    exact (erase_norm ..).trans hx
  exact sub_eq_zero.mpr (cap_one e).self_of_nhds.symm

lemma cut_zero {δ} (hd : 0 < δ) {x} (hx : c.d x ≤ 2 * δ) :
    c.cut δ x = 0 := by
  rw [cut, c.mask_zero _ hd hx, c.mask_zero _ hd hx, mul_zero, add_zero]

lemma cut_ne {δ} (hd : 0 < δ) {x} (hx : c.cut δ x ≠ 1) :
    c.d x ≤ 4 * δ := by
  have hs i (hi : c.mask i δ x ≠ 1) : ‖erase i (c.r x)‖ ≤ 4 * δ := by
    have he := cap_lt (mt sub_eq_self.mpr hi)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_lt_iff₀ hd, mul_comm] at he
    exact he.le
  have h₁ := hs 1 (by intro h; apply hx; simp [cut, h])
  have h₂ := hs 2 (by intro h; apply hx; simp [cut, h])
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * δ)).mpr fun j => ?_
  by_cases h : j = 1
  · simpa [erase, h] using (norm_le_pi_norm _ j).trans h₂
  · simpa [erase, h] using (norm_le_pi_norm _ j).trans h₁

lemma far {δ} (hd : 0 < δ) {x} (hx : 4 * δ < c.d x) :
    c.cut δ =ᶠ[𝓝 x] 1 := by
  filter_upwards [c.continuous_d.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact by_contra fun h => (c.cut_ne hd h).not_gt hy

lemma pd_mask {i} (hi : i ≠ 0) (δ) (x) : pd i (c.mask i δ) x = 0 := by
  rw [pd, ← ((c.mask_cd i δ).differentiable (by decide) x).lineDeriv_eq_fderiv]
  have he (t : ℝ) : c.mask i δ (x + t • Pi.single i 1) = c.mask i δ x := by
    have he' : erase i (c.r (x + t • Pi.single i 1)) = erase i (c.r x) := by
      funext j
      unfold erase
      split
      · rfl
      · rename_i hj
        simp [r, Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj]
    rw [mask, mask, he']
  simp only [lineDeriv, he, deriv_const']

/-! ## Extending polynomially bounded coefficients -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma coat_jet {δ : Hy ℝ} (hd : Size δ) {f : M → E} (hf : c.Mild f)
    {x : Hy M} {z} (hx : c.Point x z) :
    AllJetAt (losses δ) 1 (fun y => c.cut (δ / 8) y • f y) x := by
  have hp : Ev (0 < δ / 8) := hd.pos.mono fun h => by positivity
  by_cases he : Ev (δ / 8 ≤ c.d x)
  · have hd' : Size (δ / 8) := ⟨hp, by ugrow [hd.bound]⟩
    have hd8 : δ ≲ δ / 8 := by ugrow []
    have hd₁ : δ ≲ c.d x := hd8.trans (.of_le (hp.mono fun h => h.le) he)
    have hm := hx.size.losses_le hd hd₁
    have hm' := hd'.losses_le hd hd8
    simpa only [mul_one] using (((c.cut_cb hd' z).jet hx.near).mono_budget hm').smul
      ((hf.jet hx).mono_budget hm)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr he, hp] with i he hp
    have he' : c.d x < 2 * (δ / 8) := by linarith
    filter_upwards [c.continuous_d.continuousAt.eventually (gt_mem_nhds he')] with y hy
    exact (smul_eq_zero.mpr (.inl (c.cut_zero hp (le_of_lt hy))))

variable [FiniteDimensional ℝ E]

/-- Dressed cutoff extension from the wedge. -/
def coat (δ : ℝ) (f : M → E) :=
  c.wrap (fun y => c.cut (δ / 8) y • f y)

variable [MoldStencilAPI] {f : M → E}

lemma coat_cd {δ : ℝ} (hd : 0 < δ) (hf : c.Mild f) : ContDiff ℝ ∞ (c.coat δ f) :=
  wrap_cd (fun hx => c.coat_jet ⟨.of_forall hd, .const _⟩ hf hx)

lemma coat_cb {δ : Hy ℝ} (hd : Size δ) (hf : c.Mild f) (x) :
    CB (losses δ) (c.coat δ f) x 1 :=
  CB.of_jet (.of_cd fun _ _ => hd.pos.mono fun h => (c.coat_cd h hf).contDiffAt)
    (.of_forall fun _ _ => wrap_jet fun hx => c.coat_jet hd hf hx)

lemma coat_eq {δ} (hd : 0 < δ) {x} (hx : x ∈ c.D) (hx' : δ ≤ c.d x) :
    c.coat δ f x = f x := by
  rw [coat, c.wrap_eq _ hx]
  have he := (c.far (δ := δ / 8) (x := x) (by positivity) (by linarith)).self_of_nhds
  rw [he, Pi.one_apply, one_smul]

/-- A clipped version bounded uniformly; use in transport through times
of absolute value at most T. -/
lemma extension (hf : c.Mild f) (T : ℝ) :
    ∃ g : ℝ → M → E,
      (∀ δ : Hy ℝ, Size δ → ∀ x, CB (losses δ) (g δ) x 1) ∧
      (∃ C, ∀ δ x, ‖g δ x‖ ≤ C) ∧
      ∀ δ : ℝ, 0 < δ → ContDiff ℝ ∞ (g δ) ∧
        ∀ x ∈ c.D, |x 0| ≤ T → δ ≤ c.d x → g δ x = f x := by
  have hc := ((isCompact_closedBall (0 : M) (max T 1)).inter_right
    (isClosed_closure (s := c.D))).image_of_continuousOn
      (fun x hx => (hf.cont hx.2).continuousWithinAt)
  obtain ⟨φ, hp, he⟩ := exists_cutoff hc (fun _ _ => univ_mem)
  let h y := φ y • y
  have ht : Test h univ := hp.smul_right fun _ _ => .of_forall fun _ => contDiffAt_id
  obtain ⟨C, hb⟩ := ht.compact.exists_bound_of_continuous ht.cd.continuous
  refine ⟨fun d => h ∘ (c.coat d f), fun _ hd x => cb_comp (c.coat_cb hd hf x) ht,
    ⟨C, fun _ _ => hb _⟩, fun _ hd =>
      ⟨ht.cd.comp (c.coat_cd hd hf), fun x hx hT hdx => ?_⟩⟩
  have hxn : ‖x‖ ≤ max T 1 := by
    rw [← tx_sp x, norm_tx]
    exact max_le_max hT ((norm_le_rad _).trans ((c.roomy.small (subset_closure hx)).trans (by norm_num)))
  have he' : φ (f x) = 1 :=
    (he _ ⟨x, ⟨mem_closedBall_zero_iff.mpr hxn, subset_closure hx⟩, rfl⟩).self_of_nhds
  simp only [Function.comp_apply, c.coat_eq hd hx hdx, h, he', one_smul]

/-! ## Errors near the puncture -/

/-- Two kinds of cutoff factors used in the annulus estimate. -/
def shard (i : Option (Fin 4)) (δ : ℝ) : M → ℝ :=
  match i with
  | none => fun x => 1 - c.cut δ x * c.cut δ x
  | some i => pd i (c.cut δ)

variable (i : Option (Fin 4))

omit [MoldStencilAPI] in
lemma shard_cd (δ : ℝ) : ContDiff ℝ ∞ (c.shard i δ) := by
  cases i with
  | none => exact contDiff_const.sub ((c.cut_cd δ).mul (c.cut_cd δ))
  | some i => exact (c.cut_cd δ).pd i (by decide)

def chip (i : Option (Fin 4)) (δ : ℝ) (f : M → E) :=
  c.wrap (fun x => c.shard i δ x • f x)

lemma chip_eq (δ : ℝ) {x} (hx : x ∈ c.D) :
    c.chip i δ f x = c.shard i δ x • f x :=
  c.wrap_eq _ hx

lemma chip_cd (δ : ℝ) (hf : c.Fading f) : ContDiff ℝ ∞ (c.chip i δ f) :=
  (hf.smul (.smooth (c.shard_cd i δ))).wrap_cd

omit [MoldStencilAPI] in
lemma shard_far {δ : ℝ} (hd : 0 < δ) {x} (hx : 4 * δ < c.d x) :
    c.shard i δ =ᶠ[𝓝 x] 0 := by
  cases i with
  | none =>
    filter_upwards [c.far hd hx] with _ h
    simp [shard, h]
  | some i =>
    apply ((c.far hd hx).pd i).trans
    exact .of_forall fun _ => by simp [pd]

lemma chip_rapid {δ : Hy ℝ} (hd : Size δ) (hf : c.Fading f)
    {x : Hy M} {z} (hx : Near (𝓝 z) x) : Rapid δ (c.chip i δ f) x := by
  refine fun p => wrap_jet (fun {y} {z} hy => ?_) hx
  by_cases he : Ev (c.d y ≤ 4 * δ)
  · have hm : c.d y ≲ δ := (Bound.of_le (hy.size.pos.mono fun h => h.le) he).trans (by ugrow [])
    refine (((hf hy).mono hm).smul hd ?_) p
    have hh := (c.cut_cb hd z).jet hy.near
    cases i with
    | none =>
      have h := hh.smul hh
      simp only [one_mul] at h
      exact (AllJetAt.const (by rw [norm_one])).sub h
    | some i => exact hh.pd i
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr he, hd.pos] with _ he hδ
    filter_upwards [c.shard_far i hδ (lt_of_not_ge he)] with _ he'
    rw [he', Pi.zero_apply, zero_smul]

end Canopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj
