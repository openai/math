module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Flag

/-!
# Cusp cutoff

Remove each cusp tail smoothly to realize the test differential with
compact support. This page treats the geometry of the cutoff and the
primitive proving it represents the correct class.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology Matrix
open scoped ContDiff ComplexConjugate


open Plate

variable {D t : ℕ} {K : Label D → ℂ → ℂ} {z : ℂ}
  {X : Type} [TopologicalSpace X] {B : Scene X}

namespace Peaks

open Sector

variable (h : Peaks K)

include h
lemma smooth (M) (hz : 0 < z.im) : ContDiffAt ℝ ∞ (K M) z :=
  (h.hol M z hz).contDiffAt.restrict_scalars ℝ

def apex (M : Label D) : ℂ := (h.top M).choose

lemma apex_int (M) : ∃ n : ℤ, (h.apex M).re = n := (h.top M).choose_spec.1

lemma tends (M) : Tendsto (K M) (comap Complex.im atTop) (𝓝 (h.apex M)) :=
  (h.top M).choose_spec.2

private lemma upper (γ : Mob) (M) (hc : γ 1 0 = 0) (hz : 0 < z.im) :
    K (tag γ M) (mz γ z) - h.apex (tag γ M) = K M z - h.apex M := by
  obtain ⟨c,-,e⟩ := h.shift γ M
  have : (comap Complex.im atTop).NeBot := by
    exact NeBot.comap_of_surj inferInstance (fun x => ⟨⟨0,x⟩,rfl⟩)
  have t : Tendsto (mz γ) (comap Complex.im atTop) (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def, mz_upper hc] using
      (tendsto_comap : Tendsto Complex.im (comap _ atTop) atTop)
  rw [e z hz, tendsto_nhds_unique ((h.tends _).comp t)
    (((h.tends M).add_const c).congr' (by
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with z hz
      exact (e z hz).symm))]
  abel

open SmoothPage in
lemma periodic (M) (hz : 0 < z.im) : K M (z + D) = K M z := by
  simpa [tag_up,mz_up] using h.upper (up D) M rfl hz

variable (N : ℕ)

def melt (M : Label D) (z : ℂ) : ℂ :=
  Real.smoothTransition (z.im - (N+3)) • (K M z - h.apex M)

abbrev On (z : ℂ) := 1 / 2 < z.im

private lemma compat (γ : Mob) (M) (hz : On z) (hy : On (mz γ z)) :
    h.melt N (tag γ M) (mz γ z) = h.melt N M z := by
  unfold On at *
  have h₀ : 0 < z.im := by linarith
  by_cases hc : γ 1 0 = 0
  · rw [melt, melt, h.upper γ M hc h₀]
    simp [mz_upper hc]
  have p : (mz γ z).im * z.im ≤ 1 := by
    have p : 1 ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    exact le_trans (le_mul_of_one_le_right
      (mul_nonneg (by linarith) h₀.le) (by rw [← sq_abs]; exact one_le_pow₀ p)) (action_bound h₀ γ)
  rw [melt,melt,Real.smoothTransition.zero_of_nonpos,Real.smoothTransition.zero_of_nonpos,
    zero_smul, zero_smul] <;> nlinarith

omit h in lemma covers (hz : 0 < z.im) : ∃ γ : Mob, On (mz γ z) := by
  obtain ⟨γ,hγ⟩ := cover hz
  exact ⟨γ,lt_trans (by norm_num) (Sector.sub hγ).2⟩

def water (M : Label D) (z : ℂ) : ℂ :=
  if hz : 0 < z.im then
    let γ := (covers hz).choose
    h.melt N (tag γ M) (mz γ z)
  else 0

private lemma pool (M) (hz : 0 < z.im) (γ : Mob) (hγ : On (mz γ z)) :
    h.water N M z = h.melt N (tag γ M) (mz γ z) := by
  let δ := (covers hz).choose
  rw [water, _root_.dite_eq_left hz]
  have e : mz (δ * γ⁻¹ : Mob) (mz γ z) = mz δ z := by
    rw [SpecialLinearGroup.coe_mul, mz_mul _ (det_pos _) (mz_pos (det_pos _) hz), mz_inv_mz _ hz]
  rw [← h.compat N (δ * γ⁻¹) _ hγ (by rw [e]; exact (covers hz).choose_spec),
    ← tag_mul, inv_mul_cancel_right, e]

lemma water_cov (γ : Mob) (M) (hz : 0 < z.im) :
    h.water N (tag γ M) (mz γ z) = h.water N M z := by
  have hy := mz_pos (det_pos γ) hz
  obtain ⟨δ,hδ⟩ := covers hy
  have e : mz (δ*γ : Mob) z = mz δ (mz γ z) := mz_mul _ (det_pos γ) hz
  rw [h.pool N _ hy δ hδ, h.pool N _ hz (δ*γ) (by rwa [e]), e, tag_mul]


/-- The primitive, apical tails made constant. -/
def firm (M : Label D) (z : ℂ) := K M z - h.water N M z

lemma firm_eq (M) (hz : 1 / 2 < z.im) :
    h.firm N M z = K M z - h.melt N M z := by
  simpa [firm] using congrArg (K M z - ·)
    (h.pool N M (by linarith) 1 (by simpa [On] using hz))

lemma firm_tip (M) (hz : N + 4 < z.im) :
    h.firm N M z = h.apex M := by
  rw [h.firm_eq N _ (by linarith), melt,
    Real.smoothTransition.one_of_one_le (by linarith), one_smul, sub_sub_cancel]

lemma firm_smooth (M) (hz : 0 < z.im) : ContDiffAt ℝ ∞ (h.firm N M) z := by
  obtain ⟨γ,hγ⟩ := covers hz
  have s := (mz_analytic (det_pos γ) hz).contDiffAt.restrict_scalars ℝ (n := ∞)
  have t : ContDiffAt ℝ ∞ (h.melt N (tag γ M)) (mz γ z) :=
    ((Real.smoothTransition.contDiff.comp (Complex.imCLM.contDiff.sub contDiff_const)).contDiffAt).smul
      ((h.smooth _ (mz_pos (det_pos γ) hz)).sub contDiffAt_const)
  refine (h.smooth _ hz).sub ((t.comp z s).congr_of_eventuallyEq ?_)
  filter_upwards [Complex.continuous_im.continuousAt (lt_mem_nhds hz),
    (Complex.continuous_im.continuousAt.comp s.continuousAt) (lt_mem_nhds hγ)] with w hw hw'
  exact h.pool N _ hw γ hw'


lemma firm_shift (γ : Mob) (M) :
    ∃ c : ℂ, (∃ n : ℤ, c.re = n) ∧ ∀ z : ℂ, 0 < z.im →
      h.firm N (tag γ M) (mz γ z) = h.firm N M z + c ∧
      K (tag γ M) (mz γ z) = K M z + c := by
  obtain ⟨c,hc,hγ⟩ := h.shift γ M
  refine ⟨c,hc,fun z hz => ⟨?_,hγ z hz⟩⟩
  rw [firm, firm, hγ z hz, h.water_cov N γ M hz]
  abel

lemma firm_stable (M) (hz : 1 / 2 < z.im) :
    ∀ᶠ n in atTop, h.firm n M =ᶠ[𝓝 z] K M := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop z.im)]
    with n (hn : z.im < n)
  filter_upwards [Complex.continuous_im.continuousAt (Ioo_mem_nhds hz hn)]
    with w ⟨(hw : 1 / 2 < w.im),(hw' : w.im < n)⟩
  rw [h.firm_eq _ _ hw, melt, Real.smoothTransition.zero_of_nonpos (by linarith),
    zero_smul, sub_zero]

structure Pass (b : Book D t B) (φ : B.Form) : Prop where
  smooth : ∀ x, B.Good φ x
  closed : B.d φ = 0
  compact : IsCompact (B.supp φ)
  chart : ∀ M (x : Plane t), 0 < x.1.im →
    b.pull M φ x = (flat t).df (h.firm N M ∘ Prod.fst) x

lemma passage [NeZero D] (b : Book D t B) : ∃ φ, h.Pass N b φ := by
  let f (M) (x : Plane t) := h.firm N M x.1
  have fs (M) {x : Plane t} (hx : 0 < x.1.im) :
      (flat t).SmoothAt (Room ℂ) (f M) x :=
    Stage.smoothAt_room_iff.mpr ((near_high hx).mono fun y hy =>
      (h.firm_smooth N M hy).comp y contDiffAt_fst)
  obtain ⟨φ,e⟩ := b.exists_form (fun M => (flat t).df (f M))
    (by
      intro γ M x hx
      obtain ⟨c,-,e⟩ := h.firm_shift N γ M
      have eq : (fun x => f (tag γ M) (move γ x)) =ᶠ[𝓝 x] f M + (fun _ => c) :=
        (near_high hx).mono fun _ hy => (e _ hy).1
      rw [(move_smoothAt γ hx).pull_df (fs _ (move_pos γ hx)),
        (flat t).df_congr eq, map_add, Stage.df_const, add_zero])
    (by
      intro M n x hx
      have periodic : (flat t).pull (flat t) (addL n) ((flat t).df (f M)) x =
          (flat t).df (f M) x :=
        (addL_smoothAt n x).pull_df (fs M hx)
      erw [Stage.pull_apply, D_addL, Blade.pull_id] at periodic
      exact periodic)
  have ag (M) {x : Plane t} (hx : 0 < x.1.im) :
      (flat t).Agree x (b.pull M φ) ((flat t).df (f M)) :=
    (near_high hx).mono fun y hy => e M y hy
  have sm : ∀ x, B.Good φ x := b.good_iff.mpr fun M _ hx =>
    (fs M hx).good_df.congr (ag M hx).symm
  refine ⟨φ,sm,b.pull_ext ?_,b.compact_iff.mpr ?_,e⟩
  · intro M x hx
    rw [b.pull_d M hx (sm _), (flat t).d_congr (ag M hx), (fs M hx).d_df, map_zero]
    rfl
  · intro M
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop ((N : ℝ)+4))]
      with z hz v
    have loc : f M =ᶠ[𝓝 (z,v)] fun _ => h.apex M := by
      filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt
        (lt_mem_nhds hz)] with w hw using h.firm_tip N M hw
    rw [e M _ (show 0 < z.im by linarith), (flat t).df_congr loc, Stage.df_const]
    rfl

end Peaks

lemma Crease.integer {F : ℝ → ℝ} (h : Crease F) (n : ℤ) :
    ∀ᶠ x in 𝓝 (n : ℝ), F x = n := by
  have ht : Tendsto (fun x : ℝ => x - n) (𝓝 (n : ℝ)) (𝓝 0) := by
    simpa using ((continuous_id'.tendsto (n : ℝ)).sub_const (n : ℝ))
  filter_upwards [ht.eventually h.near] with x (hx : F (x-n) = 0)
  simpa [hx] using h.shift n (x-n)

/-- The cutoff does not alter the compact cohomology class of the real part. -/
lemma Matches.independent [NeZero D] {β φ : B.Form} {b : Book D t B} {N : ℕ}
    (h : Matches b K β) (q : h.toPeaks.Pass N b φ) :
    ∃ g : B.Form, (∀ x, B.Good g x) ∧ IsCompact (B.supp g) ∧
      B.d g = rePart B.toStage φ - β := by
  obtain ⟨F,hf,chart⟩ := h.chart
  let f (M) (x : Plane t) : ℂ :=
    (h.toPeaks.firm N M x.1).re - (F (K M x.1).re : ℂ)
  obtain ⟨g,e⟩ := b.exists_fn f
    (by
      intro γ M x hx
      obtain ⟨c,⟨n,en⟩,s⟩ := h.toPeaks.firm_shift N γ M
      obtain ⟨ea,ek⟩ := s _ hx
      simp only [f, show (move γ x).1 = mz γ x.1 from rfl]
      rw [ea, ek, Complex.add_re, Complex.add_re, en, hf.shift]
      simp)
    (fun _ _ _ _ => rfl)
  have sm : B.Smooth (Room ℂ) g := by
    refine b.smooth_iff.mpr fun M x hx =>
      Stage.SmoothAt.congr (Stage.smoothAt_room_iff.mpr ?_)
        ((near_high hx).mono fun _ hy => (e M _ hy).symm)
    refine (near_high hx).mono fun y hy => ContDiffAt.sub ?_ ?_
    · exact (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt.comp y
        ((h.toPeaks.firm_smooth N M hy).comp y contDiffAt_fst)
    · exact ((Complex.ofRealCLM.contDiff.comp hf.smooth).comp Complex.reCLM.contDiff).contDiffAt.comp y
        ((h.toPeaks.smooth M hy).comp y contDiffAt_fst)
  refine ⟨B.fn g, fun x => (sm x).good_fn, b.compact_iff.mpr ?_, b.pull_ext ?_⟩
  · intro M
    obtain ⟨n,en⟩ := h.toPeaks.apex_int M
    have hr := Complex.continuous_re.continuousAt.tendsto.comp (h.toPeaks.tends M)
    rw [en] at hr
    filter_upwards [hr.eventually (hf.integer n),
      tendsto_comap.eventually (eventually_gt_atTop ((N:ℝ)+4))]
      with z (ez : F (K M z).re = n) hz v
    rw [b.pull_fn, Stage.fn_apply, e M _ (show 0 < z.im by linarith)]
    simp [f,h.toPeaks.firm_tip N M hz,en,ez]
  · intro M x hx
    let u : Plane t → ℂ := h.toPeaks.firm N M ∘ Prod.fst
    let v (y : Plane t) : ℂ := F (K M y.1).re
    have a : (fun x => g (b.ch M x)) =ᶠ[𝓝 x]
        (2⁻¹ : ℂ) • (u + (fun x => conj (u x))) - v := by
      refine (near_high hx).mono fun y hy => (e M y hy).trans ?_
      change ((u y).re : ℂ) - v y = 2⁻¹ * (u y + conj (u y)) - v y
      rw [Complex.add_conj]; push_cast; ring
    rw [Stage.d_fn, Book.pull, (b.smoothAt M hx).pull_df (sm _), (flat t).df_congr a,
      map_sub, map_smul, map_add, ← Stage.bar_df,
      map_sub, pull_rePart, rePart_def, ← Book.pull]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Stage.bar_apply,
      q.chart M x hx, chart M x hx]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
