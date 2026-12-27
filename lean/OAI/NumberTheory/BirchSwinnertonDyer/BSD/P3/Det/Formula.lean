module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Test


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter Real BSD.P3.Vol Probe Probe.RAb BSD.Bound NuclearDisk
open scoped ENNReal Topology

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z : Ban 𝕜 P}
variable {U V : X.obj.Part} {f g : X ⟶ X}

/-! ## Enlarging tests -/

lemma NuclearDisk.add (hU : NuclearDisk X U) (hV : NuclearDisk X V) :
    NuclearDisk X (U + V) := by
  obtain ⟨p,hp⟩ := hU.growth
  obtain ⟨q,hq⟩ := hV.growth
  have ht := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨hU.disk.add hV.disk, (p+q).comp (Growth.id + Growth.const (log 2)),
    fun s hs => ?_⟩
  simp only [Growth.comp_apply, Growth.add_apply, Growth.id_apply, Growth.const_apply,
    max_eq_right hs, abs_of_nonneg ht, ENNReal.ofReal_add (p.nonneg _) (q.nonneg _)]
  rw [show exp s = exp (s + log 2) / 2 by rw [exp_add, exp_log (by norm_num)]; ring,
    diskH_div _ _ (by norm_num), Ban.dilate_add]
  refine le_trans ?_ (add_le_add (hp _ (add_nonneg hs ht)) (hq _ (add_nonneg hs ht)))
  unfold diskH
  refine (h_anti_right _ ?_).trans (h_add_add_le ..)
  have h := (X.isDisk_ball 1).convex zero_le_one zero_le_one
  rw [Ban.dilate_ball _ zero_le_one, Ban.dilate_ball _ (by norm_num)] at h
  norm_num at h
  exact h

lemma NuclearDisk.larger (hU : NuclearDisk X U) (hV : NuclearDisk X V) :
    ∃ T, NuclearDisk X T ∧ U ≤ T ∧ V ≤ T :=
  ⟨_, hU.add hV, Part.le_add_l .., Part.le_add_r ..⟩

variable [P.Saturated]

/-- Arrange that e applied to an enlargement qualifies. -/
lemma NuclearDisk.larger_qualifying (hU : NuclearDisk X U) (e : X ⟶ Y) [IsIso e]
    {m : Y ⟶ Y} [IsIso m] (hm : Pivot m) :
    ∃ T, NuclearDisk X T ∧ U ≤ T ∧ Qualifies m (T.image e.hom) := by
  obtain ⟨T,hT,h₁,h₂⟩ := hU.larger (hm.canonical.image (inv e))
  refine ⟨T,hT,h₁, .of_le (hT.image e) ?_⟩
  rw [← image_inv_image e (canonicalTest m)]
  exact Part.image_mono e.hom h₂

namespace Impl

/-! ## Inverse and composition -/

theorem D_inv [IsIso f] (hf : Pivot f) : D (inv f) = -D f := by
  rw [← coe_toReal_D f, ← coe_toReal_D (inv f),
    ← hf.canonical.limit_eq hf, ← hf.canonical.inverse.limit_eq hf.inv,
    hf.canonical.limit_inverse, EReal.coe_neg]

theorem D_comp_real [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g) :
    (D (f ≫ g)).toReal = (D f).toReal + (D g).toReal := by
  obtain ⟨_,hT,h₁,h₂⟩ := hf.canonical.larger (hf.comp hg).canonical.toNuclearDisk
  obtain ⟨U,hU,hle,hgU⟩ := hT.larger_qualifying f hg
  have ha := (Qualifies.of_le hU (h₁.trans hle)).tendsto hf
  have hb := (Qualifies.of_le hU (h₂.trans hle)).tendsto (hf.comp hg)
  refine tendsto_nhds_unique hb ((ha.add (hgU.tendsto hg)).congr (fun R => ?_))
  simp only [Radius.Pair.diff, widths, Ban.comp_hom, Part.image_comp]
  abel

theorem D_comp [IsIso f] [IsIso g] (hf : Pivot f) (hg : Pivot g) :
    D (f ≫ g) = D f + D g := by
  simpa [coe_toReal_D] using congrArg (fun x : ℝ => (x : EReal)) (D_comp_real hf hg)

/-! ## Gauge invariance -/

private lemma change_le [IsIso f] {m : Y ⟶ Y} [IsIso m]
    (hf : Pivot f) (hm : Pivot m) (e : X ⟶ Y) [IsIso e] (he : f ≫ e = e ≫ m) :
    (D m).toReal ≤ (D f).toReal := by
  obtain ⟨U,hU,hle,hmU⟩ := hf.canonical.larger_qualifying e hm
  have hfU := Qualifies.of_le hU hle
  obtain ⟨_,hp⟩ := hfU.good
  obtain ⟨_,hq⟩ := hmU.good
  have hk : ((Y.ball 1).preimage e.hom).image (f - 𝟙 X).hom ≤ U.image f.hom := by
    rw [← image_image_inv e (((Y.ball 1).preimage e.hom).image _),
      ← image_image_inv e (U.image _)]
    apply Part.image_mono
    have e' : (f - 𝟙 X) ≫ e = e ≫ (m - 𝟙 Y) := by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, he]
    rw [← Part.image_comp, ← Part.image_comp U, ← Ban.comp_hom, ← Ban.comp_hom,
      e', he, Ban.comp_hom, Ban.comp_hom, Part.image_comp, Part.image_comp]
    refine le_trans (Part.image_mono _ ?_) hmU.incl
    exact Part.image_le_iff.mpr (fun _ _ h => h)
  have ht : Tendsto (fun a => (ocost e a).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp (ocost_tendsto e)
  rw [← hmU.limit_eq hm, ← hfU.limit_eq hf, ← add_zero (widths f U).limit]
  refine ge_of_tendsto (ht.const_add _) ?_
  filter_upwards [eventually_ge_atTop 0,
    (ocost_tendsto e).eventually (gt_mem_nhds ENNReal.zero_lt_top)] with a ha hfin
  exact (shear he hU hU le_rfl hk hfin.ne).limit_le hp hq (one_le_exp ha)

private lemma conj_le (hf : Pivot f) (e : X ≅ Y) :
    D (e.inv ≫ f ≫ e.hom) ≤ D f := by
  by_cases hb : D (e.inv ≫ f ≫ e.hom) = ⊥
  · simp [hb]
  have hi := (D_ne_bot_iff _).mp hb
  have : IsIso f := by
    simpa using (inferInstance : IsIso (e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv))
  rw [← coe_toReal_D f, ← coe_toReal_D (e.inv ≫ _), EReal.coe_le_coe_iff]
  exact change_le hf (hf.conjugate e) e.hom (by simp)

theorem D_conjugate (hf : Pivot f) (e : X ≅ Y) :
    D (e.inv ≫ f ≫ e.hom) = D f := by
  apply le_antisymm (conj_le hf e)
  simpa using conj_le (hf.conjugate e) e.symm

private lemma costAvg_real (g : X ⟶ Y) (R : ℝ) :
    costAvg g.real R = costAvg g R := by simp [costAvg]

theorem D_real (g : X ⟶ X) : D g.real = D g := by
  have hi : IsIso g.real ↔ IsIso g :=
    isIso_iff_of_reflects_iso g (Ban.forgetReal 𝕜 P)
  by_cases h : IsIso g
  · have he : refAvg g.real = refAvg g := by
      funext R
      unfold refAvg
      rw [← Ban.id_real, ← Ban.inv_real, ← Ban.sub_real, ← Ban.sub_real, costAvg_real, costAvg_real]
    rw [← coe_toReal_D g, ← coe_toReal_D g.real, D_toReal, D_toReal, he]
  · simp [D, hi, h]

end Impl

/-! ## Errors for images of balls; perturbation at unit scale -/

/-- For fU given as kB the error sum is ω of k at radius 16R. -/
lemma dyadic_widths (hU : NuclearDisk X U) (k : Z ⟶ X)
    (hk : U.image f.hom = (Z.ball 1).image k.hom) {R : ℝ} (hR : 1 ≤ R) :
    (widths f U).dyadic R = omegaCost k (log (16*R)) := by
  have hR' : 0 < 16*R := by linarith
  refine dyadicSum_congr (fun x hx => ?_)
  have hx' := zero_lt_one.trans_le hx
  simp only [widths, μ, max_eq_right (mul_pos hx' hR').le]
  rw [ENNReal.ofReal_toReal ((hU.image f).h_ne_top (mul_pos hx' hR').le), hk,
    diskH_image_ball _ (mul_pos hx' hR'), log_mul hx'.ne' hR'.ne', add_comm]

lemma bound_widths (hU : NuclearDisk X U) (k : Z ⟶ X)
    (hk : U.image f.hom = (Z.ball 1).image k.hom) :
    Radius.Bound (widths f U) (massCost k 0).toReal := by
  have hn := (image_ball_nuclearDisk k).mp (hk ▸ hU.image f)
  refine ⟨hU.μ_mono, (hU.image f).μ_mono, (fun _ => ENNReal.toReal_nonneg), fun r hr => ?_⟩
  have hr' := zero_lt_one.trans_le hr
  have h := massCost_le_iff.mp (le_refl (massCost k 0)) (log r) (log_nonneg hr)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hn.massCost_ne_top 0)) h
  simp only [widths, hk, μ_image_ball k hr']
  rwa [zero_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ← Radius.root_exp, exp_log hr'] at h'

lemma Qualifies.mass_error [IsIso f] (hU : Qualifies f U) (hf : Pivot f) (k : Z ⟶ X)
    (hk : U.image f.hom = (Z.ball 1).image k.hom) {R : ℝ} (hR : 1 ≤ R) :
    |(D f).toReal - (widths f U).diff R| ≤ 126 * (massCost k 0).toReal / Radius.root R :=
  (hU.error hf hR).trans ((bound_widths hU.toNuclearDisk k hk).err_le' hR)

private theorem abs_D_err [IsIso f] (hf : Pivot f) :
    |(D f).toReal + (ocost (inv f - 𝟙 X) 0).toReal| ≤ 10 * (widths f (canonicalTest f)).err 1 := by
  have hs : (widths f (canonicalTest f)).src 1 = (ocost (inv f - 𝟙 X) 0).toReal := by
    simp only [widths, canonicalTest, μ_image_ball _ zero_lt_one, log_one, neg_zero]
    rw [← neg_sub (inv f), ocost_neg]
  obtain ⟨_,hp⟩ := hf.canonical.good
  rw [← hs, ← hf.canonical.limit_eq hf]
  exact hp.at_one

theorem abs_D_add_omega [IsIso f] (hf : Pivot f) :
    |(D f).toReal + (ocost (inv f - 𝟙 X) 0).toReal| ≤
      40 * (omegaCost (f - 𝟙 X) 0).toReal := by
  refine (abs_D_err hf).trans ?_
  rw [Radius.Pair.err, dyadic_widths hf.canonical.toNuclearDisk _ (canonicalTest_image f) le_rfl,
    mul_one]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (hf.nuclear.omegaCost_ne_top _))
    (omegaCost_sixteen _ 0)
  rw [zero_add, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  linarith

theorem D_le_omega (hf : Pivot f) :
    D f ≤ ((40 * (omegaCost (f - 𝟙 X) 0).toReal : ℝ) : EReal) := by
  by_cases hb : D f = ⊥
  · simp [hb]
  have := (D_ne_bot_iff _).mp hb
  rw [← coe_toReal_D f, EReal.coe_le_coe_iff]
  exact le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) (abs_le.mp (abs_D_add_omega hf)).2

theorem D_pos_le_omega (hf : Pivot f) :
    (D f).toENNReal ≤ 40 * omegaCost (f - 𝟙 X) 0 := by
  refine (EReal.toENNReal_le_toENNReal (D_le_omega hf)).trans ?_
  rw [EReal.real_coe_toENNReal, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (hf.nuclear.omegaCost_ne_top _)]
  norm_num

namespace Impl

theorem abs_D_add [IsIso f] (hf : Pivot f) :
    |(D f).toReal + (ocost (inv f - 𝟙 X) 0).toReal| ≤
      202 * (massCost (f - 𝟙 X) 0).toReal := by
  refine (abs_D_err hf).trans ?_
  have hb := bound_widths hf.canonical.toNuclearDisk _ (canonicalTest_image f)
  have h := hb.err_le (R := 1) le_rfl
  rw [Radius.root_one] at h
  linarith [hb.nonneg_const]

theorem D_le {g : X ⟶ X} (hg : Pivot g) :
    D g ≤ ((1000 * (massCost (g - 𝟙 X) 0).toReal : ℝ) : EReal) := by
  by_cases hbot : D g = ⊥
  · simp [hbot]
  have := (D_ne_bot_iff _).mp hbot
  rw [← coe_toReal_D g, EReal.coe_le_coe_iff]
  linarith [(abs_le.mp (abs_D_add hg)).2,
    ENNReal.toReal_nonneg (a := massCost (g - 𝟙 X) 0),
    ENNReal.toReal_nonneg (a := ocost (inv g - 𝟙 X) 0)]

theorem D_pos_le {g : X ⟶ X} (hg : Pivot g) :
    (D g).toENNReal ≤ 1000 * massCost (g - 𝟙 X) 0 := by
  refine (EReal.toENNReal_le_toENNReal (D_le hg)).trans ?_
  rw [EReal.real_coe_toENNReal, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (hg.nuclear.massCost_ne_top _)]
  norm_num

end Impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
