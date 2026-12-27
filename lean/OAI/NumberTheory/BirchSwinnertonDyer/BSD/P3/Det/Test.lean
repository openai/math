module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Dilate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Radius.Radius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound
open scoped ENNReal Topology

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

open Probe Probe.RAb

/-- Width H_U(r). Defined for all r; we use this for r ≥ 0. -/
def diskH (X : Ban 𝕜 P) (U : X.obj.Part) (r : ℝ) : ℝ≥0∞ :=
  h (X.dilate r U) (X.ball 1)

/-- A nuclear test set in X. -/
structure NuclearDisk (X : Ban 𝕜 P) (U : X.obj.Part) : Prop where
  disk : X.IsDisk U
  growth : ∃ q : Growth, ∀ t : ℝ, 0 ≤ t → diskH X U (Real.exp t) ≤ ENNReal.ofReal (q t)

variable {U V : X.obj.Part} {f : X ⟶ X} {r s t v : ℝ}

lemma diskH_div (U : X.obj.Part) (r : ℝ) (hs : 0 < s) :
    diskH X U (r/s) = h (X.dilate r U) (X.ball s) := by
  rw [diskH, ← X.h_dilate _ _ hs.ne', ← Ban.dilate_mul, Ban.dilate_ball _ hs.le,
    mul_div_cancel₀ _ hs.ne', mul_one]

lemma diskH_mono (hU : X.IsDisk U) (hr : 0 ≤ r) (hrs : r ≤ s) :
    diskH X U r ≤ diskH X U s :=
  h_mono_left (hU.dilate_mono hr hrs) _

lemma NuclearDisk.h_ne_top (hU : NuclearDisk X U) (hr : 0 ≤ r) : diskH X U r ≠ ⊤ := by
  obtain ⟨q,hq⟩ := hU.growth
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    (diskH_mono hU.disk hr (by linarith [Real.add_one_le_exp r])).trans (hq r hr)

lemma NuclearDisk.image [P.Saturated] (hU : NuclearDisk X U) (g : X ⟶ Y) :
    NuclearDisk Y (U.image g.hom) := by
  obtain ⟨q,hq⟩ := hU.growth
  obtain ⟨a,ha,hg⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((ocost_tendsto g).eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one)))).exists
  refine ⟨hU.disk.image g, q.comp (Growth.id + Growth.const a) + 1, fun t ht => ?_⟩
  simp only [Growth.comp_apply, Growth.id_apply, Growth.one_apply, Growth.add_apply,
    Growth.const_apply, max_eq_right ht, abs_of_nonneg ha, ENNReal.ofReal_add (q.nonneg _) zero_le_one,
    ENNReal.ofReal_one]
  rw [show Real.exp t = Real.exp (t+a) / Real.exp a by
    rw [Real.exp_add, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']]
  rw [diskH_div _ _ (Real.exp_pos _), Ban.dilate_image, h_image]
  refine (h_triangle _ (X.ball 1) _).trans (add_le_add (hq _ (add_nonneg ht ha)) ?_)
  rwa [← Ban.ocost_preimage]

namespace NuclearDisk

def μ (X : Ban 𝕜 P) (U : X.obj.Part) (r : ℝ) : ℝ :=
  (diskH X U (max 0 r)).toReal

lemma μ_mono (hU : NuclearDisk X U) : Monotone (μ X U) :=
  fun _ _ hrs => ENNReal.toReal_mono (hU.h_ne_top (le_max_left ..))
    (diskH_mono hU.disk (le_max_left ..) (max_le_max le_rfl hrs))

private lemma μ_growth (hU : NuclearDisk X U) :
    ∃ M : ℝ, ∀ r : ℝ, 1 ≤ r → μ X U r ≤ Radius.root r * M := by
  obtain ⟨q,hq⟩ := hU.growth
  refine ⟨smooth q 0, fun r hr => ?_⟩
  have hp := zero_lt_one.trans_le hr
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq _ (Real.log_nonneg hr))
  rw [Real.exp_log hp, ENNReal.toReal_ofReal (q.nonneg _)] at h
  rw [μ, max_eq_right hp.le]
  refine h.trans ?_
  simpa [← Radius.root_exp, Real.exp_log hp] using
    smooth_spec q (show (0:ℝ) ≤ 0 by rfl) (Real.log_nonneg hr)

def widths (f : X ⟶ X) (U : X.obj.Part) : Radius.Pair where
  src := μ X U
  tgt := μ X (U.image f.hom)

/-! ## Shear -/

private def p (X : Ban 𝕜 P) (s : ℝ) : X.obj.prod X.obj ⟶ X.obj :=
  fst _ _ + snd _ _ ≫ X.scalar s

private def q (f : X ⟶ X) (s : ℝ) : X.obj.prod X.obj ⟶ X.obj :=
  p X s ≫ (f - 𝟙 X).hom ≫ X.scalar ((1/s : ℝ) : 𝕜) - snd _ _ ≫ f.hom

variable {T : P.C}

private lemma cancel (x : X.obj T) (hrs : r*s = 1) :
    X.scalar r (X.scalar s x) = x := by
  rw [← comp_apply, ← Scalars.mul, ← RCLike.ofReal_mul, hrs]
  simp

private lemma pq (f : X ⟶ X) (hs : 0 < s) (w z : X.obj T) :
    p X s (U := T) (w,z) + X.scalar s (q f s (U := T) (w,z)) = f.hom w := by
  simp only [q, sub_apply, comp_apply, snd_apply]
  rw [(X.scalar _).app_sub, cancel _ (by field_simp)]
  simp [p, f.apply_scalar]
  abel

private lemma q0 (f : X ⟶ X) (hs : 0 < s) (z : X.obj T) :
    q f s (U := T) (0,z) = -z := by
  have hz := pq f hs 0 z
  simp [p] at hz
  rw [← (X.scalar _).app_add] at hz
  have h := cancel (z + q f s (U := T) (0,z)) (show 1/s * s = 1 by field_simp)
  rw [hz] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa using h.symm

variable {e : X ⟶ Y} {g : Y ⟶ Y} {c : ℝ}

private def nb (e : X ⟶ Y) (c : ℝ) : X.obj.Part := (Y.ball c).preimage e.hom

private lemma lower (he : f ≫ e = e ≫ g)
    (U V : X.obj.Part) (t w : ℝ) (hs : 0 < s) (hc : 0 ≤ c) :
    diskH Y ((V.image e.hom).image g.hom) (w/(1+s*c)) + diskH X U t ≤
      h ((X.dilate w V).prod (X.dilate t U))
        ((nb e 1).preimage (p X s) ⊓ ((X.ball 1) ⊓ nb e c).preimage (q f s)) := by
  rw [diskH_div _ _ (by positivity), ← Part.image_comp, ← Ban.comp_hom, ← he,
    Ban.dilate_image, h_image, diskH]
  refine le_trans ?_ (h_lower ..)
  refine add_le_add (h_anti_right _ ?_) (h_anti_right _ ?_)
  · rw [Part.image_le_iff]
    rintro T ⟨w,z⟩ ⟨hp,_,hq⟩
    change Y.ball _ (e.hom (p X s (U := T) (w,z))) at hp
    change Y.ball _ (e.hom (q f s (U := T) (w,z))) at hq
    have hq' := Y.mem_dilate _ s hq
    rw [Ban.dilate_ball _ hs.le] at hq'
    have h := Y.gauge.add_mem zero_le_one (mul_nonneg hs.le hc) hp hq'
    rw [← e.apply_scalar, ← e.hom.app_add, pq f hs] at h
    exact h
  · rintro T z ⟨_,hq,_⟩
    change X.ball 1 (q f s (U := T) (0,z)) at hq
    rw [q0 f hs] at hq
    exact X.gauge.neg_mem_iff.mp hq

private lemma cover_p (hV : X.IsDisk V) (hle : U ≤ V)
    (hs : 0 < s) (ht : 0 < t) (hv : s*t < v) :
    ((X.dilate (v-s*t) V).prod (X.dilate t U)).image (p X s) ≤ X.dilate v V := by
  rw [Part.image_le_iff]
  rintro T ⟨w,z⟩ ⟨hw,hz⟩
  have hz' := X.mem_dilate _ s (X.dilate_mono t hle hz)
  rw [← Ban.dilate_mul] at hz'
  exact (show _ ≤ X.dilate v V by
    simpa using hV.convex (sub_pos.mpr hv).le (mul_nonneg hs.le ht.le)) (Part.mem_add hw hz')

private lemma cover_q (hU : X.IsDisk U)
    (hk : (nb e 1).image (f - 𝟙 X).hom ≤ U.image f.hom)
    (S : X.obj.Part) (hs : 0 < s) (ht : 0 < t) :
    (S.prod (X.dilate t U) ⊓ (nb e 1).preimage (p X s)).image (q f s) ≤
      X.dilate (t+1/s) (U.image f.hom) := by
  rw [Part.image_le_iff]
  rintro T ⟨w,z⟩ ⟨⟨_,hz⟩,hp⟩
  rw [Part.preimage_apply] at hp
  have h₁ := X.mem_dilate _ (1/s) (hk (Part.mem_image _ hp))
  have h₂ : X.dilate t (U.image f.hom) (-f.hom z) := by
    rw [← ((hU.image f).dilate t).neg, Part.neg_apply, neg_neg, Ban.dilate_image]
    exact Part.mem_image _ hz
  rw [q, sub_apply, sub_eq_add_neg, add_comm t]
  exact (hU.image f).convex (by positivity) ht.le (Part.mem_add h₁ h₂)

variable [P.Saturated]

/-- Shear inequality including the mixed-gauge variant. For the unit ball in
the hypothesis on U, use the gauge transported back along e. -/
lemma shear (he : f ≫ e = e ≫ g)
    (hU : NuclearDisk X U) (hV : NuclearDisk X V) (hle : U ≤ V)
    (hk : ((Y.ball 1).preimage e.hom).image (f - 𝟙 X).hom ≤ U.image f.hom)
    {a : ℝ} (ha : ocost e a ≠ ⊤) :
    Radius.Rel (widths f U) (widths g (V.image e.hom)) (Real.exp a) (ocost e a).toReal := by
  intro v t s hs ht hv
  have hc := (Real.exp_pos a).le
  have hu : 0 ≤ (v-s*t)/(1+s*Real.exp a) :=
    div_nonneg (sub_nonneg_of_le hv.le) (by positivity)
  have hv' := ((mul_pos hs ht).trans hv).le
  have ht' : 0 ≤ t + 1/s := by positivity
  have fin₁ := (hV.image e).h_ne_top hv'
  have fin₂ := (hU.image f).h_ne_top ht'
  have fin := ENNReal.add_ne_top.mpr ⟨fin₁,fin₂⟩
  simp only [widths, μ, max_eq_right hu, max_eq_right hv',
    max_eq_right ht.le, max_eq_right ht']
  rw [← ENNReal.toReal_add (((hV.image e).image g).h_ne_top hu) (hU.h_ne_top ht.le),
    ← ENNReal.toReal_add fin₁ fin₂, ← ENNReal.toReal_add fin ha]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ha⟩)
    ((lower he U V _ _ hs hc).trans ?_)
  refine (h_triangle_inf _ ((nb e 1).preimage (p X s)) _).trans ?_
  rw [h_inf_of_le inf_le_right, ← h_image, ← h_image, add_assoc]
  refine add_le_add ?_ ((h_mono_left (cover_q hU.disk hk _ hs ht) _).trans ?_)
  · rw [diskH, Ban.dilate_image, h_image _ e.hom]
    exact h_mono_left (cover_p hV.disk hle hs ht hv) _
  · refine (h_triangle _ (X.ball 1) _).trans ?_
    rw [h_inf_of_le le_rfl, Ban.ocost_preimage]
    exact le_rfl

private lemma rel (hU : NuclearDisk X U) (hV : NuclearDisk X V)
    (hk : (X.ball 1).image (f - 𝟙 X).hom ≤ U.image f.hom) (hle : U ≤ V) :
    Radius.Rel (widths f U) (widths f V) 1 0 := by
  simpa [ocost_id _ le_rfl] using shear (show f ≫ 𝟙 X = 𝟙 X ≫ f by simp) hU hV hle (by simpa)
    (a := 0) (by simp [ocost_id _ le_rfl])

end NuclearDisk

/-! ## Independence of test -/

open NuclearDisk

def canonicalTest (f : X ⟶ X) [IsIso f] : X.obj.Part :=
  (X.ball 1).image (𝟙 X - inv f).hom

structure Qualifies (f : X ⟶ X) (U : X.obj.Part) : Prop extends NuclearDisk X U where
  incl : (X.ball 1).image (f - 𝟙 X).hom ≤ U.image f.hom

lemma canonicalTest_image (f : X ⟶ X) [IsIso f] :
    (canonicalTest f).image f.hom = (X.ball 1).image (f - 𝟙 X).hom := by
  rw [canonicalTest, ← Part.image_comp, ← Ban.comp_hom,
    Preadditive.sub_comp, Category.id_comp, IsIso.inv_hom_id]

lemma image_image_inv (e : X ⟶ Y) [IsIso e] (U : X.obj.Part) :
    (U.image e.hom).image (inv e).hom = U := by
  rw [← Part.image_comp, ← Ban.comp_hom, IsIso.hom_inv_id, Ban.id_hom, Part.image_id]

lemma image_inv_image (e : X ⟶ Y) [IsIso e] (T : Y.obj.Part) :
    (T.image (inv e).hom).image e.hom = T := by
  rw [← Part.image_comp, ← Ban.comp_hom, IsIso.inv_hom_id, Ban.id_hom, Part.image_id]

lemma Qualifies.of_le [IsIso f] (hU : NuclearDisk X U) (hle : canonicalTest f ≤ U) :
    Qualifies f U :=
  ⟨hU, by rw [← canonicalTest_image]; exact Part.image_mono _ hle⟩

lemma Qualifies.le [IsIso f] (hU : Qualifies f U) : canonicalTest f ≤ U := by
  have h := Part.image_mono (inv f).hom hU.incl
  rwa [← canonicalTest_image, image_image_inv, image_image_inv] at h

variable [P.Saturated]

namespace Qualifies

lemma good (hU : Qualifies f U) : ∃ M, Radius.Good (widths f U) M := by
  obtain ⟨M,hM⟩ := (hU.image f).μ_growth
  exact ⟨M, ⟨hU.μ_mono, (hU.image f).μ_mono, fun _ => ENNReal.toReal_nonneg, hM⟩,
    hU.rel hU.toNuclearDisk hU.incl le_rfl⟩

private lemma limit_le (hU : Qualifies f U) (hV : Qualifies f V) (hle : U ≤ V) :
    (widths f V).limit ≤ (widths f U).limit := by
  obtain ⟨_,hp⟩ := hU.good
  obtain ⟨_,hq⟩ := hV.good
  simpa using (hU.rel hV.toNuclearDisk hU.incl hle).limit_le hp hq le_rfl

private lemma tendsto_limit (hU : Qualifies f U) :
    Tendsto (widths f U).diff atTop (𝓝 (widths f U).limit) :=
  let ⟨_,hp⟩ := hU.good
  hp.tendsto

variable [IsIso f]

lemma inverse (hU : Qualifies f U) : Qualifies (inv f) (U.image f.hom) :=
  ⟨hU.image f, by
    rw [image_image_inv, ← neg_sub (𝟙 X), Ban.neg_hom, Part.image_neg_hom, ← Part.image_neg,
      (X.isDisk_ball 1).neg]
    exact hU.le⟩

lemma limit_inverse (hU : Qualifies f U) :
    (widths (inv f) (U.image f.hom)).limit = -(widths f U).limit := by
  refine tendsto_nhds_unique hU.inverse.tendsto_limit
    (hU.tendsto_limit.neg.congr (fun R => ?_))
  simp only [Radius.Pair.diff, widths, image_image_inv, neg_sub]

lemma limit_congr (hU : Qualifies f U) (hV : Qualifies f V) (hle : U ≤ V) :
    (widths f U).limit = (widths f V).limit := by
  refine le_antisymm ?_ (hU.limit_le hV hle)
  rw [← neg_le_neg_iff, ← hU.limit_inverse, ← hV.limit_inverse]
  exact hU.inverse.limit_le hV.inverse (Part.image_mono _ hle)

end Qualifies

/-! ## Identification with D via the canonical test -/

lemma diskH_image_ball (g : X ⟶ Y) (hr : 0 < r) :
    diskH Y ((X.ball 1).image g.hom) r = ocost g (-Real.log r) := by
  rw [diskH, Ban.dilate_image, Ban.dilate_ball _ hr.le, mul_one,
    Ban.ocost_scaled _ _ hr, Real.exp_neg, Real.exp_log hr, inv_mul_cancel₀ hr.ne']

lemma μ_image_ball (g : X ⟶ Y) (hr : 0 < r) :
    μ Y ((X.ball 1).image g.hom) r = (ocost g (-Real.log r)).toReal := by
  rw [μ, max_eq_right hr.le, diskH_image_ball g hr]

lemma avg_image_ball (g : X ⟶ Y) {R : ℝ} (hR : 0 < R) :
    avg (μ Y ((X.ball 1).image g.hom)) R = costAvg g R := by
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact fun x hx => μ_image_ball g (mul_pos hR (zero_lt_one.trans_le hx.1))

lemma image_ball_nuclearDisk (g : X ⟶ Y) :
    NuclearDisk Y ((X.ball 1).image g.hom) ↔ Nuclear g := by
  have he (t : ℝ) : diskH Y ((X.ball 1).image g.hom) (Real.exp t) = ocost g (-t) := by
    rw [diskH_image_ball g (Real.exp_pos _), Real.log_exp]
  exact ⟨fun h => by simpa [Nuclear, he] using h.growth, fun h =>
    ⟨(X.isDisk_ball _).image g, by simpa [he]⟩⟩

variable [IsIso f]

lemma Pivot.canonical (hf : Pivot f) : Qualifies f (canonicalTest f) :=
  Qualifies.of_le ((image_ball_nuclearDisk _).mpr (by simpa using hf.inv.nuclear.neg)) le_rfl

lemma NuclearDisk.reference (hf : Pivot f) :
    NuclearDisk X ((X.ball 1).image (𝟙 X - inv f).hom) ∧
    (X.ball 1).image (f - 𝟙 X).hom ≤
      ((X.ball 1).image (𝟙 X - inv f).hom).image f.hom :=
  ⟨hf.canonical.toNuclearDisk, hf.canonical.incl⟩

private lemma ref_limit (hf : Pivot f) :
    Tendsto (refAvg f) atTop (𝓝 (widths f (canonicalTest f)).limit) := by
  refine hf.canonical.tendsto_limit.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp only [refAvg, Radius.Pair.diff, widths, canonicalTest_image]
  rw [avg_image_ball _ hR, canonicalTest, avg_image_ball _ hR, ← neg_sub (inv f), costAvg_neg]

theorem Impl.refAvg_tendsto (hf : Pivot f) : Tendsto (refAvg f) atTop (𝓝 (D f).toReal) := by
  rw [D_toReal, (ref_limit hf).limUnder_eq]
  exact ref_limit hf

lemma Qualifies.limit_eq (hU : Qualifies f U) (hf : Pivot f) :
    (widths f U).limit = (D f).toReal := by
  rw [D_toReal, (ref_limit hf).limUnder_eq, hf.canonical.limit_congr hU hU.le]

lemma Qualifies.tendsto (hU : Qualifies f U) (hf : Pivot f) :
    Tendsto (widths f U).diff atTop (𝓝 (D f).toReal) := by
  rw [← hU.limit_eq hf]
  exact hU.tendsto_limit

theorem Qualifies.error (hU : Qualifies f U) (hf : Pivot f) {R : ℝ} (hR : 1 ≤ R) :
    |(D f).toReal - (widths f U).diff R| ≤ 9 * (widths f U).err R / √R := by
  rw [← hU.limit_eq hf]
  obtain ⟨_,h⟩ := hU.good
  exact h.error hR

namespace NuclearDisk

omit [IsIso f] in
lemma diff_eq (hU : NuclearDisk X U) {R : ℝ} (hR : 0 ≤ R) :
    (widths f U).diff R = avg
      (fun r => (diskH X (U.image f.hom) r).toReal - (diskH X U r).toReal) R := by
  simp only [Radius.Pair.diff, widths, avg]
  rw [← intervalIntegral.integral_sub (Radius.integrable_width (hU.image f).μ_mono hR)
    (Radius.integrable_width hU.μ_mono hR)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  intro x hx
  simp only [μ, max_eq_right (mul_nonneg hR (zero_le_one.trans hx.1))]

/-- D is the limit of the radius-average of H_{fU} − H_U for any qualifying nuclear
disk; in particular, it does not depend on the choice of such a test set. -/
theorem avg_tendsto (hf : Pivot f) (hU : NuclearDisk X U)
    (hk : (X.ball 1).image (f - 𝟙 X).hom ≤ U.image f.hom) :
    Tendsto (avg (fun r => (diskH X (U.image f.hom) r).toReal - (diskH X U r).toReal))
      atTop (𝓝 (D f).toReal) :=
  (Qualifies.tendsto ⟨hU,hk⟩ hf).congr' ((eventually_ge_atTop 0).mono (fun _ => hU.diff_eq))

end NuclearDisk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
