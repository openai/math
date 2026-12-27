module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Impl.Iterate
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Perturbation estimate and upper semicontinuity -/

@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol Probe Probe.RAb
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

variable {f g : X ⟶ X}

namespace Impl

/-! ## Perturbation -/

private lemma co_one (f : X ⟶ X) {t : ℝ} (ht : 1 ≤ t) :
    ocost f t ≤ ocost (f - 𝟙 X) 0 := by
  have he : Real.exp 0 + Real.exp 0 ≤ Real.exp t := by
    rw [Real.exp_zero]
    linarith [Real.add_one_le_exp t]
  simpa [ocost_id _ le_rfl] using ocost_add (f - 𝟙 X) (𝟙 X) he

theorem liftCost_le_ocost [IsIso f] {t : ℝ} (ht : 1 ≤ t) :
    liftCost f t ≤ ocost (inv f - 𝟙 X) 0 := by
  rw [liftCost_iso]
  exact co_one _ ht

theorem liftCost_ne_top [IsIso f] (hf : Pivot f) {t : ℝ} (ht : 1 ≤ t) :
    liftCost f t ≠ ⊤ :=
  ne_top_of_le_ne_top (hf.inv.nuclear.ocost_ne_top _) (liftCost_le_ocost ht)

end Impl
open Impl

private lemma real_two {a b c : ℝ≥0∞} (hb : b ≠ ∞) (hc : c ≠ ∞) (ha : a ≤ b+c) :
    a.toReal ≤ b.toReal + c.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb,hc⟩) ha

theorem D_perturb_omega [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g)
    {t : ℝ} (ht : 2 ≤ t) :
    |(D g).toReal - (D f).toReal - (liftCost f t).toReal| ≤
      100 * ((omegaCost (g - f) t).toReal + 2 * (liftCost g (t-1)).toReal) := by
  let u := f ≫ inv g
  have hu : Pivot u := hf.comp hg.inv
  have h1 : liftCost f t ≤ liftCost g (t-1) + ocost (inv u - 𝟙 X) 0 := by
    rw [liftCost_iso, liftCost_iso]
    have hc : inv g ≫ inv u = inv f := by simp [u]
    refine le_trans ?_ (add_le_add le_rfl (co_one (inv u) le_rfl))
    simpa only [hc, sub_add_cancel] using ocost_comp (inv g) (inv u) (t-1) 1
  have h2 : ocost (inv u - 𝟙 X) 0 ≤ omegaCost (g-f) t + liftCost f t := by
    have he : inv u - 𝟙 X = (g-f) ≫ inv f := by simp [u, Preadditive.sub_comp]
    rw [he, ← neg_add_cancel t, liftCost_iso]
    exact (ocost_comp ..).trans (add_le_add (ocost_le_omegaCost _ _) le_rfl)
  have h3 : omegaCost (u - 𝟙 X) 0 ≤ omegaCost (g-f) t + 4 * liftCost g (t-1) := by
    have he : u - 𝟙 X = (-(g-f)) ≫ inv g := by simp [u, Preadditive.sub_comp]
    rw [he, liftCost_iso]
    refine (omegaCost_comp_le_left _ _ _ t).trans ?_
    rw [zero_add, omegaCost_neg]
    exact add_le_add le_rfl (mul_le_mul_right (ocost_mono _ (by linarith)) _)
  have he : (D f).toReal = (D u).toReal + (D g).toReal := by
    simpa [u] using D_comp_real hu hg
  have hfl := liftCost_ne_top hf (t := t) (by linarith)
  have hgl := liftCost_ne_top hg (t := t-1) (by linarith)
  have hm := (hg.sub hf).omegaCost_ne_top t
  have hc1 := real_two hgl (hu.inv.nuclear.ocost_ne_top _) h1
  have hc2 := real_two hm hfl h2
  have hc3 := real_two hm (ENNReal.mul_ne_top (by simp) hgl) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hc3
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (abs_D_add_omega hu),
    ENNReal.toReal_nonneg (a := liftCost g (t-1)), ENNReal.toReal_nonneg (a := omegaCost (g-f) t)]

/-! ## Semicontinuity -/

variable {ι : Type*} {F : ι → (X ⟶ X)} {l : Filter ι}

private lemma transfer_iso [l.NeBot]
    (hg : ∀ t, Tendsto (fun i => ocost (g-F i) t) l (𝓝 0))
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hu : ∀ᶠ i in l, IsIso (F i) ∧ liftCost (F i) 1 ≤ M) :
    IsIso g := by
  let b (n : ℕ) : ℝ := 2^(n+6)
  have claim (J : (X ⟶ X) → ℝ → ℝ → ℝ≥0∞)
      (drop : ∀ f [IsIso f] {a b : ℝ}, a ≤ b →
        J f a b + liftCost f (b+1) ≤ liftCost f (a-1))
      (slide : ∀ f a b, J g (a+1) b ≤ J f a b + ocost (g-f) (-b)) :
      ∑' n, J g (b n/4) (b n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp : (20:ℝ≥0∞) ≠ ∞) hM) ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le (fun S => ?_)
    have he : Tendsto (fun i => 20*M + ∑ n ∈ S, ocost (g - F i) (-b n)) l (𝓝 (20*M)) := by
      simpa using (tendsto_finsetSum S (fun n _ => hg (-b n))).const_add (20*M)
    refine ge_of_tendsto he ?_
    filter_upwards [hu] with i hi
    have := hi.1
    have hj : ∑' n, J (F i) (b n/4-1) (b n) ≤ 20*M := by
      have hb (n : ℕ) : 2^6 ≤ b n := pow_le_pow_right₀ (by norm_num) (by omega)
      refine telescope4 _ (fun n => liftCost (F i) (b n/4-1-1)) _
        (fun n => ?_) (fun n => (fill_mono _ _ (by linarith [hb n])).trans hi.2)
      refine (add_le_add le_rfl (fill_mono _ _ ?_)).trans
        (drop _ (by linarith [hb n]))
      have e : b (n+4) = b n * 2^4 := by unfold b; rw [add_right_comm, pow_add]
      linarith [hb n]
    refine le_trans ?_ (add_le_add ((ENNReal.sum_le_tsum S).trans hj) le_rfl)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => by simpa using slide (F i) (b n/4-1) (b n)
  refine interval_iso g 6 (claim _ lower_drop (lower_change g)) (claim _ ?_ (upper_change g))
  intro f _ a b hab
  exact (add_le_add le_rfl (fill_mono _ _ (by linarith))).trans (upper_drop _ hab)

private lemma lift_bound (hf : Pivot f) (hg : Pivot g)
    (hm : omegaCost (g - f) 0 ≤ 1)
    {a : ℝ} (ha : (a:EReal) ≤ D f) :
    IsIso f ∧ liftCost f 1 ≤
      ENNReal.ofReal (80 * (1 + (omegaCost (g - 𝟙 X) 0).toReal) - a) := by
  have hi := (D_ne_bot_iff _).mp (lt_of_lt_of_le (by simp) ha).ne'
  rw [← coe_toReal_D, EReal.coe_le_coe_iff] at ha
  have hN : omegaCost (f - 𝟙 X) 0 ≤ 2 * (1 + omegaCost (g - 𝟙 X) 0) := by
    rw [show f - 𝟙 X = -(g-f) + (g - 𝟙 X) by abel]
    refine (omegaCost_add ..).trans ?_
    rw [omegaCost_neg]
    gcongr
  have hg' := hg.nuclear.omegaCost_ne_top 0
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.mpr ⟨by simp,hg'⟩)) hN
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) hg', ENNReal.toReal_one,
    ENNReal.toReal_ofNat] at hR
  refine ⟨hi,(liftCost_le_ocost le_rfl).trans ?_⟩
  rw [← ENNReal.ofReal_toReal (hf.inv.nuclear.ocost_ne_top _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (abs_D_add_omega hf)])

private lemma toReal_of_zero {f : ι → ℝ≥0∞}
    (h : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => (f i).toReal) l (𝓝 0) := by
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h

private lemma usc_bound [l.NeBot]
    (hg : Pivot g) (hF : ∀ᶠ i in l, Pivot (F i))
    (hm : Tendsto (fun i => omegaCost (g - F i) 0) l (𝓝 0))
    {a : ℝ} (ha : ∀ᶠ i in l, (a:EReal) ≤ D (F i)) :
    (a:EReal) ≤ D g := by
  -- Non-collapse via interval costs.
  let M := 80 * (1 + (omegaCost (g - 𝟙 X) 0).toReal) - a
  have hl : ∀ᶠ i in l, IsIso (F i) ∧ liftCost (F i) 1 ≤ ENNReal.ofReal M := by
    filter_upwards [ha,hF,hm.eventually (ge_mem_nhds zero_lt_one)] with i h₁ h₂ h₃
    exact lift_bound h₂ hg h₃ h₁
  have hi := transfer_iso (tendsto_ocost_of_omegaCost hm) ENNReal.ofReal_ne_top hl
  -- Now g has small lift cost for large t, allowing perturbation.
  rw [← coe_toReal_D, EReal.coe_le_coe_iff]
  have he : Tendsto (fun t => (D g).toReal + 100 * (0 + 2 * (liftCost g t).toReal)) atTop
      (𝓝 (D g).toReal) := by
    simpa using (((toReal_of_zero (tendsto_liftCost g)).const_mul 2).const_mul 100).const_add (D g).toReal
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hu := toReal_of_zero (tendsto_omegaCost_of_zero hm (t+1))
  refine ge_of_tendsto (((hu.add_const _).const_mul _).const_add _) ?_
  filter_upwards [hl,hF,ha] with i h₁ h₂ h₃
  have := h₁.1
  rw [← coe_toReal_D, EReal.coe_le_coe_iff] at h₃
  have hp := (abs_le.mp (D_perturb_omega h₂ hg (t := t+1) (by linarith))).1
  rw [add_sub_cancel_right] at hp
  linarith [ENNReal.toReal_nonneg (a := liftCost (F i) (t+1))]

theorem D_usc_omega (hg : Pivot g) (hF : ∀ᶠ i in l, Pivot (F i))
    (hm : Tendsto (fun i => omegaCost (F i - g) 0) l (𝓝 0))
    {a : EReal} (ha : D g < a) :
    ∀ᶠ i in l, D (F i) < a := by
  by_contra! h
  obtain ⟨b,hb,hba⟩ := EReal.exists_between_coe_real ha
  let l' := l ⊓ 𝓟 {i | a ≤ D (F i)}
  have hl : l' ≤ l := inf_le_left
  have : l'.NeBot := frequently_iff_neBot.mp h
  refine hb.not_ge (usc_bound hg (hF.filter_mono hl) ?_ ?_)
  · refine (hm.mono_left hl).congr' (Eventually.of_forall (fun i => ?_))
    beta_reduce
    rw [← neg_sub (F i), omegaCost_neg]
  · exact eventually_inf_principal.mpr (Eventually.of_forall fun i hi => hba.le.trans hi)

namespace Impl

theorem D_perturb [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g)
    {t : ℝ} (ht : 2 ≤ t) :
    |(D g).toReal - (D f).toReal - (liftCost f t).toReal| ≤
      1000 * ((massCost (g - f) t).toReal + (liftCost g (t-1)).toReal) := by
  refine (D_perturb_omega hf hg ht).trans ?_
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) ((hg.sub hf).massCost_ne_top _))
    (omegaCost_le_massCost _ t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith [ENNReal.toReal_nonneg (a := massCost (g - f) t),
    ENNReal.toReal_nonneg (a := liftCost g (t-1))]

theorem D_usc (hg : Pivot g) (hF : ∀ᶠ i in l, Pivot (F i))
    (hm : Tendsto (fun i => massCost (F i - g) 0) l (𝓝 0))
    {a : EReal} (ha : D g < a) :
    ∀ᶠ i in l, D (F i) < a :=
  D_usc_omega hg hF (tendsto_omegaCost_of_massCost hm) ha

end Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
