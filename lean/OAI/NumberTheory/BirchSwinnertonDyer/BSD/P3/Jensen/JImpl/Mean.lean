module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.SmallBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen.JImpl

open Vol

open Vol.Ban Filter
open scoped ENNReal Topology

set_option autoImplicit false

variable {P : Probe}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Det Potential MeasureTheory
variable [P.Saturated] {X : Ban ℂ P} {f : Wheel X X}

/-! ## Analytic input -/

def score (f : Wheel X X) (z : ℂ) := D (val f z)

structure Good (f : Wheel X X) where
  W : Ban ℂ P
  e : W ⟶ X
  iso : IsIso e
  norm : ocost e 0 = 0
  degree : ℕ
  mark : Mark degree ((f - Wheel.const (𝟙 _)).pre e).series
  clipped (z : ℂ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ val f z = val f w

attribute [local instance] Good.iso

def L (f : Wheel X X) (z : ℂ) := (score f z).toReal

variable {Y Z : Ban ℂ P}

lemma transfer (d : X ⟶ Y) (e : Z ⟶ X) [IsIso e] (a v : ℝ) :
    ocost d (-a) ≤ ocost (inv e) v + ocost (e ≫ d) (-(a+v)) := by
  simpa [show v + -(a+v) = -a by ring] using ocost_comp (inv e) (e ≫ d) v (-(a+v))

lemma ocost_val (f : Wheel X Y) {z : ℂ} (hz : ‖z‖ ≤ 1) (a : ℝ) :
    ocost (val f z) (-a) ≤ bill f a := by
  refine (ocost_hasSum_rec (f.agrees z hz) _).trans
    (ENNReal.tsum_le_tsum fun k => ocost_smul _ _ ?_)
  rw [norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (Real.exp_le_exp.mpr (by linarith))

lemma cut_pre (f : Wheel X Y) (e : Z ⟶ X) (n : ℕ) :
    cut (f.pre e) n = mapPi (fun _ => e) ≫ cut f n := by
  simp [cut, jet_const]

namespace Good

variable (h : Good f)
include h

abbrev thin := f.pre h.e
abbrev fee := ocost (inv h.e)

lemma fee_map (n : ℕ) (a : ℝ) :
    ocost (inv (mapPi (fun _ : Fin n => h.e))) a = n * h.fee a := by rw [inv_mapPi, ocost_mapPi]; simp [fee]

lemma cheap : ∃ v, 0 ≤ v ∧ h.fee v ≤ 1 :=
  ((eventually_ge_atTop 0).and ((ocost_tendsto _).eventually (ge_mem_nhds zero_lt_one))).exists

lemma agree (k : ℕ) (hk : k ≠ 0) :
    ((f - Wheel.const (𝟙 _)).pre h.e).series k = h.thin.series k := by
  simp [thin]
  exact _root_.ite_eq_right hk

lemma edge : ∃ p, Edge h.thin p := edge_of h.mark.marked h.agree

lemma budget : ∃ p : Growth, ∃ v, ∀ a, 0 ≤ a →
    h.fee v + bill ((f - Wheel.const (𝟙 _)).pre h.e) (a+v) ≤ ENNReal.ofReal (p a) := by
  obtain ⟨v,hv,he⟩ := h.cheap
  obtain ⟨p,hp⟩ := bill_bound h.mark.marked
  refine ⟨1+p.comp (Growth.id + Growth.const v), v, fun a ha => ?_⟩
  simpa [ha, abs_of_nonneg hv, ENNReal.ofReal_add zero_le_one (p.nonneg _)] using
    add_le_add he (hp (a+v) (add_nonneg ha hv))

lemma val_bound : ∃ p : Growth, ∀ z : ℂ, ∀ a, 0 ≤ a →
    ocost (val f z - 𝟙 _) (-a) ≤ ENNReal.ofReal (p a) := by
  obtain ⟨p,v,hp⟩ := h.budget
  refine ⟨p, fun z _ ha => ?_⟩
  obtain ⟨w,hw,he⟩ := h.clipped z
  rw [he]
  exact (transfer _ h.e _ v).trans
    ((add_le_add le_rfl (ocost_val _ hw _)).trans (hp _ ha))

lemma val_pivot (z : ℂ) : Pivot (val f z) :=
  h.val_bound.imp fun _ hp ↦ hp z

lemma mass_val (z : ℂ) :
    Tendsto (fun w ↦ massCost (val f w - val f z) 0) (𝓝 z) (𝓝 0) := by
  refine tendsto_massCost_zero ?_ (tendsto_iff_ocost.mp (f.continuous.tendsto z))
  obtain ⟨p,hp⟩ := h.val_bound
  refine ⟨(p+p).comp (Growth.id + 1), .of_forall fun w t ht ↦ ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (𝟙 X), sub_eq_add_neg]
  have hshift : Real.exp (-(t+1)) + Real.exp (-(t+1)) ≤ Real.exp (-t) := by
    conv_rhs => rw [show -t = 1 + -(t+1) by ring, Real.exp_add]
    rw [← two_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  refine (ocost_add _ _ hshift).trans ?_
  rw [ocost_neg]
  simpa [ht,ENNReal.ofReal_add (p.nonneg _) (p.nonneg _)] using add_le_add
    (hp w (t+1) (by positivity)) (hp z (t+1) (by positivity))

lemma usc : UpperSemicontinuous (score f) :=
  fun z _ ↦ D_usc (h.val_pivot z) (.of_forall h.val_pivot) (h.mass_val z)

lemma meas : Measurable (L f) := h.usc.measurable.ereal_toReal

lemma cut_bound : ∃ p : Growth, ∀ n : ℕ, ∀ a : ℝ, 0 ≤ a →
    ocost (cut f n - 𝟙 _) (-a) ≤ n * ENNReal.ofReal (p a) := by
  obtain ⟨p,v,hp⟩ := h.budget
  refine ⟨p, fun n a ha ↦ ?_⟩
  refine (transfer _ (mapPi (fun _ : Fin n => h.e)) _ v).trans
    (le_trans ?_ (mul_le_mul' le_rfl (hp a ha)))
  rw [fee_map, mul_add,
    show cut f n - 𝟙 _ = cut (f - Wheel.const (𝟙 _)) n by simp [cut]; rfl,
    ← cut_pre]
  exact add_le_add le_rfl (ocost_cut _ _ _)

lemma cut_pivot (n : ℕ) : Pivot (cut f n) := by
  obtain ⟨p,hp⟩ := h.cut_bound
  exact ⟨Growth.const n * p, by simpa [ENNReal.ofReal_mul] using hp n⟩

lemma lift {k : ℕ} (hk : 2 ≤ k) (z : ℂ) [IsIso (val f z)] {t : ℝ} (ht : 2^k ≤ t) :
    liftCost (val f z) t ≤ envelope h.thin 0 k z := by
  refine le_trans ?_ (fill_le_envelope (link_zero _) hk z ht)
  rw [Wheel.zero_val,Pi.zero_apply,fill_zero,thin,Wheel.pre_val]
  rw [liftCost_iso,liftCost_iso]
  simpa [IsIso.inv_comp,h.norm] using ocost_comp (inv (h.e ≫ val f z)) h.e t 0

variable [center : IsIso (val f 0)]

/-! ## Rate limits -/

lemma cut_det (n : ℕ) : IsIso (cut f n) ∧ (D (cut f n)).toReal = n * L f 0 := by
  have hi : IsIso (val f 0) := center
  rw [show n * L f 0 = ∑ _i : Fin n, (D (val f 0)).toReal by simp; left; rfl]
  refine isIso_D_triangular (h.cut_pivot n) (fun i ↦ ?_) (fun i j hij ↦ ?_) (fun _ ↦ hi)
  · erw [ι_jet_π, toe_diag]
    exact f.head.symm
  · erw [ι_jet_π, toe_eq_zero hij]

lemma cut_fill : ∃ δ : ℝ≥0∞, δ ≠ ⊤ ∧ ∀ n, liftCost (cut f n) 1 ≤ n * δ := by
  obtain ⟨p,hp⟩ := h.cut_bound
  let B := Det.smooth p 0
  refine ⟨ENNReal.ofReal (202 * B - L f 0), ENNReal.ofReal_ne_top, fun n ↦ ?_⟩
  obtain ⟨hi, hd⟩ := h.cut_det n
  have hM := massCost_smooth (hp n) (t := 0) le_rfl
  have ht := ENNReal.toReal_mono (by finiteness) hM
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Growth.nonneg ..)] at ht
  refine (liftCost_le_ocost le_rfl).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal ((h.cut_pivot n).inv.nuclear.ocost_ne_top _)]
  have ha := le_of_abs_le (abs_D_add (h.cut_pivot n))
  rw [hd] at ha
  exact ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith)

lemma cut_thin (n : ℕ) : IsIso (cut h.thin n) := by
  have := (h.cut_det n).1
  rw [thin, cut_pre]
  infer_instance

lemma thin_fill : ∃ a, ∃ δ : ℝ≥0∞, δ ≠ ⊤ ∧ ∀ n, liftCost (cut h.thin n) a ≤ n * δ := by
  obtain ⟨v,-,hv⟩ := h.cheap
  obtain ⟨δ,hδ,hc⟩ := h.cut_fill
  refine ⟨1+v, δ+1, by finiteness, fun n => ?_⟩
  have := (h.cut_det n).1
  rw [thin, cut_pre, liftCost_iso, IsIso.inv_comp]
  refine (ocost_comp ..).trans ?_
  rw [← liftCost_iso, h.fee_map, mul_add]
  exact add_le_add (hc n) (mul_le_mul' le_rfl hv)

abbrev floor := floorQ (cut h.thin)

lemma finite : h.floor ≠ ∞ := by
  obtain ⟨a,δ,hδ,hc⟩ := h.thin_fill
  exact ne_top_of_le_ne_top hδ ((iInf_le _ a).trans (curveQ_le _ hc))

lemma law_thin : Law h.degree (cut h.thin) h.floor :=
  h.mark.law h.agree h.cut_thin h.finite

lemma law : Law h.degree (cut f) h.floor :=
  h.law_thin.change_source _ (inv h.e) fun n ↦ by
    rw [thin,cut_pre,← inv_mapPi,IsIso.inv_hom_id_assoc]

/-! ## Boundary regularity -/

lemma envelope_limit :
    Tendsto (fun k ↦ ∫⁻ z, envelope h.thin 0 k z ∂circ 0 1) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫⁻ z, envelope 0 h.thin k z ∂circ 0 1) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := h.edge
  have hq : Edge (0 : Wheel X h.W) 0 := by intro a _; simp [JImpl.edge]
  obtain ⟨a,δ,hδ,hc⟩ := h.thin_fill
  obtain ⟨k, h1, h2, hk⟩ := ((envelope_estimate hp hq (by simp) (by simp) a δ).and
    ((envelope_estimate hq hp (by simp) (by simp) a δ).and
      (tendsto_smooth.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))))).exists
  have ht : 20 * δ + smooth k < ⊤ := ENNReal.add_lt_top.mpr
    ⟨by finiteness, hk⟩
  have hcut (m) :
      fill (jetR h.thin 1 m) (jetR (0 : Wheel X h.W) 1 m) a +
      fill (jetR (0 : Wheel X h.W) 1 m) (jetR h.thin 1 m) a ≤ m * δ := by
    have := h.cut_thin m
    simp only [jetR, scale_one]
    rw [show cut (0 : Wheel X h.W) m = 0 by simp [cut]]
    rw [fill_of_mono 0 (cut h.thin m), add_zero]
    rw [fill_zero]; exact hc m
  exact ⟨envelope_tail ((h1 1 (by simp) hcut).trans_lt ht).ne,
    envelope_tail ((h2 1 (by simp) (fun m ↦ by rw [add_comm]; exact hcut m)).trans_lt ht).ne⟩

omit h [P.Saturated] in
open Probe Probe.RAb in
lemma pair_iso {d : X ⟶ Y} (a : Tendsto (fill d (0 : Y ⟶ X)) atTop (𝓝 0))
    (b : Tendsto (fill (0 : Y ⟶ X) d) atTop (𝓝 0)) : IsIso d := by
  refine isIso_of_tendsto_fill (a.congr (fun t => fill_zero d t))
    (b.congr fun _ => ?_)
  have e {U V : Ban ℂ P} (A : U.obj.Part) : A.image (0 : U ⟶ V).hom = ⊥ := by
    refine bot_unique (Part.image_le_iff_le_preimage.mpr ?_)
    intro U x _
    rw [Part.preimage_apply,Ban.zero_hom,RAb.zero_apply]
    exact Part.zero _
  rw [fill,fill,e,e]

lemma ae : ∀ᵐ z ∂circ 0 1, IsIso (val f z) := by
  have h0 : (0 : ℝ≥0∞) < ⊤ := by simp
  obtain ⟨k,hk⟩ := (h.envelope_limit.1.eventually (gt_mem_nhds h0)).exists
  obtain ⟨l,hl⟩ := (h.envelope_limit.2.eventually (gt_mem_nhds h0)).exists
  filter_upwards [ae_lt_top (envelope_meas ..) (ne_of_lt hk),
    ae_lt_top (envelope_meas ..) (ne_of_lt hl)] with z hz hz'
  have a := fill_tendsto (link_zero _) hz.ne
  have b := fill_tendsto (zero_link _) hz'.ne
  rw [Wheel.zero_val,Pi.zero_apply, thin, Wheel.pre_val] at a b
  have := pair_iso a b
  exact IsIso.of_isIso_comp_left h.e _

lemma integrable : Integrable (L f) (circ 0 1) := by
  obtain ⟨k,hk,hek⟩ := ((eventually_ge_atTop 2).and (h.envelope_limit.1.eventually
    (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤)))).exists
  obtain ⟨p,hp⟩ := h.val_bound
  let t : ℝ := 2^k + 2
  have ht : 2 ≤ t := le_add_of_nonneg_left (by positivity)
  have hme := (envelope_meas h.thin 0 k).aemeasurable (μ := circ 0 1)
  refine ((integrable_const (Det.smooth p t)).add
    (integrable_toReal_of_lintegral_ne_top hme (ne_of_lt hek)) |>.const_mul 1000).mono'
    h.meas.aestronglyMeasurable ?_
  filter_upwards [h.ae, ae_lt_top' hme (ne_of_lt hek)] with z hi he
  have hb : massCost (val f z - 𝟙 _) t ≤ ENNReal.ofReal (Det.smooth p t) := by
    apply massCost_smooth' _ (by linarith)
    exact hp z
  have hd := D_perturb Pivot.id (h.val_pivot z) ht
  rw [D_id, EReal.toReal_zero, liftCost_iso, IsIso.inv_id, ocost_id _ (by linarith),
    ENNReal.toReal_zero, sub_zero, sub_zero] at hd
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (Growth.nonneg ..)] at hb'
  exact hd.trans (mul_le_mul_of_nonneg_left (add_le_add hb'
    (ENNReal.toReal_mono he.ne (h.lift hk z (by dsimp [t]; linarith)))) (by norm_num))

/-! ## Recovering the increment -/

/-- Boundary and fee errors, at source-switch slack log n. -/
def err (p : Growth) (n : ℕ) (t : ℝ) :=
  n * (h.fee (Real.log n)).toReal + Det.smooth p (t + Real.log n)

end Good

namespace Grid
variable {n : ℕ} (S : Grid n n 1)

lemma lift_loop (a : ℝ) [IsIso (S.diag f)] :
    liftCost (S.loop f) (a + Real.log n) ≤ liftCost (S.diag f) a := by
  unfold loop
  rw [liftCost_iso, liftCost_iso, IsIso.inv_comp, IsIso.inv_comp, IsIso.Iso.inv_hom, IsIso.Iso.inv_inv]
  rw [add_comm, ← add_zero (Real.log n + a)]
  refine (ocost_comp ..).trans ?_
  rw [S.ocost_inv, add_zero]
  refine (ocost_comp ..).trans ?_
  rw [S.ocost_U, zero_add]

lemma loop_pre (f : Wheel X X) (e : Y ⟶ X) :
    S.loop (f.pre e) = mapPi (fun _ => e) ≫ S.loop f := by
  rw [loop,loop,U_natural_assoc, ← Category.assoc (mapPi ..),
    diag,diag, ← mapPi_comp, Wheel.pre_val]

lemma mass (h : Good f) {p : Growth} (hp : Edge h.thin p)
    {t : ℝ} (ht : 0 ≤ t) (hv : h.fee (Real.log n) ≠ ∞) :
    (massCost (S.loop f - cut f n) t).toReal ≤ h.err p n t := by
  rw [← ENNReal.toReal_ofReal (show 0 ≤ h.err p n t by unfold Good.err; positivity)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (massCost_le_iff.mpr fun s hs =>
    (transfer _ (mapPi (fun _ : Fin n => h.e)) _ (Real.log n)).trans ?_)
  rw [h.fee_map, Preadditive.comp_sub, ← loop_pre, ← cut_pre,
    Good.err, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hv, mul_add]
  refine add_le_add (le_mul_of_one_le_left' (by simp; positivity)) ((S.compare ..).trans ?_)
  rw [Nat.cast_one, one_mul, show t+s+Real.log n = t+Real.log n+s by ring,
    ← ENNReal.ofReal_mul (by positivity)]
  have ht' := add_nonneg ht (Real.log_natCast_nonneg n)
  exact (hp _ (add_nonneg ht' hs)).trans (ENNReal.ofReal_le_ofReal (smooth_spec p ht' hs))

/-- The finite cyclic-jet vs triangular-jet comparison. -/
lemma rate [IsIso (val f 0)] (h : Good f) {p : Growth} (hp : Edge h.thin p)
    (hv : h.fee (Real.log n) ≠ ∞)
    {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 2^k + Real.log n ≤ t-1)
    (hi : ∀ j : Fin n, IsIso (val f (sample S.u j)))
    (he : ∀ j : Fin n, envelope h.thin 0 k (sample S.u j) ≠ ⊤) :
    |(∑ j : Fin n, L f (sample S.u j)) - n * L f 0 - (liftCost (cut f n) t).toReal| ≤
      1000 * (h.err p n t +
        ∑ j : Fin n, (envelope h.thin 0 k (sample S.u j)).toReal) := by
  have ht' : 2 ≤ t := by
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k), Real.log_natCast_nonneg n]
  have : IsIso (S.diag f) := by unfold diag; infer_instance
  have : IsIso (S.loop f) := by unfold loop; infer_instance
  have hd : Pivot (S.diag f) := pivot_mapPi fun _ ↦ h.val_pivot _
  have hl : Pivot (S.loop f) := hd.conjugate (S.U _).symm
  have hd' : (D (S.loop f)).toReal = ∑ j : Fin n, L f (sample S.u j) := by
    rw [show D (S.loop f) = D (S.diag f) from D_conjugate hd (S.U _).symm]
    rw [diag, D_mapPi (fun _ ↦ h.val_pivot _), Fintype.sum_prod_type,
      Fin.sum_univ_one, D_sum_real _ (fun i _ ↦ hi i), EReal.toReal_coe]
    rfl
  obtain ⟨hc,hc'⟩ := h.cut_det n
  rw [← hd', ← hc']
  have hm' := S.mass h hp (show 0 ≤ t by linarith) hv
  refine (D_perturb (h.cut_pivot n) hl ht').trans
    (mul_le_mul_of_nonneg_left (add_le_add hm' ?_) (by norm_num))
  rw [← ENNReal.toReal_sum (fun i _ ↦ he i)]
  refine ENNReal.toReal_mono (by simp [he]) ((liftCost_mono _ ht).trans ?_)
  refine (S.lift_loop _).trans ?_
  rw [diag, liftCost_mapPi, Fintype.sum_prod_type, Fin.sum_univ_one]
  exact Finset.sum_le_sum fun _ _ ↦ h.lift hk _ le_rfl

end Grid

lemma int_push {φ : ℂ → ℂ} {μ ν : Measure ℂ} (hp : MeasurePreserving φ μ ν) {l : ℂ → ℝ}
    (hl : Measurable l) :
    ∫ u, l (φ u) ∂μ = ∫ z, l z ∂ν := by
  rw [← hp.map_eq, integral_map_of_stronglyMeasurable hp.measurable hl.stronglyMeasurable]

local notation "σ" => circ 0 1

lemma int_sample {l : ℂ → ℝ} (hl : Measurable l) (hi : Integrable l σ) (n : ℕ) :
    Integrable (fun u ↦ ∑ j : Fin n, l (sample u j)) σ ∧
    ∫ u, ∑ j : Fin n, l (sample u j) ∂σ = n * ∫ z, l z ∂σ := by
  have hs (j : Fin n) : Integrable (fun u ↦ l (sample u j)) σ :=
    ((mp_sample j).integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨integrable_finsetSum _ (fun j _ ↦ hs j), ?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ hs j)]
  simp_rw [int_push (mp_sample _) hl]
  simp

namespace Good
variable (h : Good f)
include h
variable [IsIso (val f 0)]

lemma rate {p : Growth} (hp : Edge h.thin p) {k n : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hv : h.fee (Real.log n) ≠ ∞)
    (he : ∫⁻ z, envelope h.thin 0 k z ∂σ ≠ ⊤)
    {t : ℝ} (ht : 2^k + Real.log n ≤ t-1) :
    |n * increment (score f) 0 1 - (liftCost (cut f n) t).toReal| ≤
      1000 * (h.err p n t +
        n * (∫⁻ z, envelope h.thin 0 k z ∂σ).toReal) := by
  obtain ⟨hli,hle⟩ := int_sample h.meas h.integrable n
  have hm := envelope_meas h.thin 0 k
  have hae := ae_lt_top hm he
  obtain ⟨hei,hee⟩ := int_sample hm.ennreal_toReal
    (integrable_toReal_of_lintegral_ne_top hm.aemeasurable he) n
  let A := n * L f 0
  let B := (liftCost (cut f n) t).toReal
  let K := h.err p n t
  calc
    _ = |∫ u, (∑ j : Fin n, L f (sample u j)) - A - B ∂σ| := by
      rw [integral_sub (hli.sub' (integrable_const _)) (integrable_const _),
        integral_sub hli (integrable_const _), hle, increment, mul_sub]
      simp [L, A, B]
    _ ≤ ∫ u, 1000 * (K + ∑ j : Fin n, (envelope h.thin 0 k (sample u j)).toReal) ∂σ := by
      refine abs_integral_le_integral_abs.trans
        (integral_mono_ae ((hli.sub (integrable_const A)).sub (integrable_const B)).abs
          (((integrable_const K).add hei).const_mul _) ?_)
      filter_upwards [circ_unit, ae_all_iff.mpr fun j : Fin n ↦
          (mp_sample j).quasiMeasurePreserving.ae (h.ae.and hae)] with u hu hu'
      exact Grid.rate ⟨one_mul n, hn, u, hu⟩ h hp hv hk ht (fun j ↦ (hu' j).1)
        (fun j ↦ (hu' j).2.ne)
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hei, hee,
        integral_toReal hm.aemeasurable hae]
      simp [K]

/-- First let n → ∞ at fixed envelope scale k. Then let k → ∞. -/
lemma identify : increment (score f) 0 1 = h.floor.toReal := by
  obtain ⟨p,hp⟩ := h.edge
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf := (ocost_tendsto (inv h.e)).comp hl
  have hr : Tendsto (fun n : ℕ => h.err p n (2*Real.log n) / n) atTop (𝓝 0) := by
    have hg := (ENNReal.tendsto_toReal (by simp)).comp hf
    have hs := ((Det.smooth p).comp
      (2 * Growth.id + Growth.id)).tendsto_mul_exp_neg.comp hl
    have ha := hg.add hs
    rw [ENNReal.toReal_zero, add_zero] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [err,add_div,mul_div_cancel_left₀ _ (by positivity)]
    simp [Real.log_natCast_nonneg, Real.exp_neg,
      Real.exp_log (show (0:ℝ) < n by positivity), div_eq_mul_inv]
  have he := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp h.envelope_limit.1
  have hz := (tendsto_const_nhds (x := (0:ℝ))).add he |>.const_mul 1000
  rw [ENNReal.toReal_zero, add_zero, mul_zero] at hz
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hz ?_))
  have hnot : (0:ℝ≥0∞) < ∞ := by simp
  filter_upwards [eventually_ge_atTop (2:ℕ), h.envelope_limit.1.eventually
    (gt_mem_nhds hnot)] with k hk hke
  have hq := (ENNReal.tendsto_toReal h.finite).comp (h.law.log zero_lt_two)
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hq).abs
    ((hr.add tendsto_const_nhds).const_mul 1000) ?_
  filter_upwards [hf.eventually (gt_mem_nhds hnot), eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (2^k+1))] with n hv hn hl'
  change _ ≤ Real.log n at hl'
  have hn' : (0:ℝ) < n := by positivity
  rw [Function.comp_apply,price,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ← mul_le_mul_iff_right₀ hn']
  conv_lhs =>
    lhs; rw [← abs_of_pos hn']
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hn'.ne', mul_left_comm, mul_add,
    mul_div_cancel₀ _ hn'.ne']
  exact h.rate hp hn hk hv.ne hke.ne (by linarith)

end Good

/-! ## The disk theorem -/

/-- Jensen formula for an expansion of a pivot and its log determinant,
with lifting costs on any isomorphic source. -/
structure Formula (r : ℕ) (b : Series X X) (d : ℂ → EReal) (c : ℂ) (R : ℝ) : Prop where
  leMean : LeMean (d c).toReal d (circ c R)
  law {W : Ban ℂ P} (g : W ⟶ X) [IsIso g] :
    Law r (X := W) (Y := X) (fun n ↦ mapPi (fun _ ↦ g) ≫ (jet n).map b)
      (ENNReal.ofReal (increment d c R))

lemma Good.formula (h : Good f) {d : ℂ → EReal} {c : ℂ} {R : ℝ}
    (hr : 0 < R) (he : ∀ z : ℂ, ‖z‖ ≤ 1 → score f z = d (c + R*z)) (hc : d c ≠ ⊥) :
    Formula h.degree f.series d c R := by
  have center : score f 0 = d c := by simpa using he 0 (by simp)
  have : IsIso (val f 0) := (D_ne_bot_iff _).mp (center.trans_ne hc)
  let φ (z : ℂ) := c + R*z
  have push : (σ).map φ = circ c R := by
    simpa [abs_of_pos hr] using (circ_affine c R).map_eq
  have emb : MeasurableEmbedding φ := by
    have ne : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact Continuous.measurableEmbedding (by unfold φ; fun_prop)
      (fun _ _ h => mul_left_cancel₀ ne (add_left_cancel h))
  have ae : L f =ᵐ[σ] fun z => (d (φ z)).toReal :=
    circ_unit.mono fun z hz => congrArg EReal.toReal (he z hz.le)
  have inc : increment d c R = increment (score f) 0 1 := by
    rw [increment,increment,center,← push,emb.integral_map,← integral_congr_ae ae]
    rfl
  refine ⟨⟨?_,?_,?_⟩, fun g _ => ?_⟩
  · rw [← push,emb.ae_map_iff]
    filter_upwards [h.ae,circ_unit] with z hz hzr
    rw [← he z hzr.le]
    exact ⟨D_ne_top _, (D_ne_bot_iff _).mpr hz⟩
  · rw [← push,emb.integrable_map_iff]
    exact h.integrable.congr ae
  · apply sub_nonneg.mp
    rw [← increment,inc]
    rw [h.identify]
    exact ENNReal.toReal_nonneg
  · rw [inc,h.identify,ENNReal.ofReal_toReal h.finite,
      show (fun n ↦ mapPi (fun _ ↦ g) ≫ (jet n).map f.series) = cut (f.pre g)
        by funext n; exact (cut_pre ..).symm]
    exact h.law.change_source _ g fun _ ↦ cut_pre ..

open ArcCat

def pivotValue (a : Series X X) (z : ℂ) := 𝟙 X + ∑' k, z^k • a k

structure DiskIdentity (r : ℕ) (a : Series X X) : Prop where
  summable (z : ℂ) (hz : ‖z‖ ≤ 1) : Summable (fun k ↦ z^k • a k)
  pivot (z : ℂ) (hz : ‖z‖ ≤ 1) : Pivot (pivotValue a z)
  usc : UpperSemicontinuousOn (fun z ↦ D (pivotValue a z)) {z | ‖z‖ ≤ 1}
  formula {d : ℂ → EReal} {c : ℂ} {R : ℝ} (hr : 0 < R)
    (he : ∀ z : ℂ, ‖z‖ ≤ 1 → D (pivotValue a z) = d (c + R*z))
    (hc : d c ≠ ⊥) : Formula r (𝟙 _ + a) d c R

/-- The single disk theorem with either original or smaller source ball. -/
theorem disk_identity {W : Ban ℂ P} {r : ℕ} (a : Series X X)
    (e : W ⟶ X) [IsIso e] (he : ocost e 0 = 0)
    (ha : Mark r (X := W) (Y := X) (fun k ↦ e ≫ a k)) : DiskIdentity r a := by
  have ht : Thin a := ⟨W,asIso e,ha.marked.recurs⟩
  let ρ (z : ℂ) := z / ↑(max 1 ‖z‖)
  have bound (z) : ‖ρ z‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (le_max_right ..)
  have cont : Continuous ρ := by
    have h (z : ℂ) : (↑(max 1 ‖z‖) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < max 1 ‖z‖ by positivity).ne'
    fun_prop (disch := exact h)
  have inside (z : ℂ) (hz : ‖z‖ ≤ 1) : ρ z = z := by simp [ρ,max_eq_left hz]
  let f : Wheel X X :=
    { series := 𝟙 _ + a
      val z := pivotValue a (ρ z)
      continuous := continuous_const.add (ht.continuousOn.comp_continuous cont bound)
      agrees z hz := by
        rw [inside z hz]
        simpa [smul_add,pivotValue] using ((Wheel.const (𝟙 X)).agrees z hz).add
          ((ht.scale hz).summable.hasSum) }
  let h : Good f := ⟨W,e,inferInstance,he,r, by
    convert ha using 1
    exact Formal.ext fun k ↦ by simp [f],
    fun z ↦ ⟨ρ z,bound z,by simp [f,inside _ (bound z)]⟩⟩
  have eq (z : ℂ) (hz : ‖z‖ ≤ 1) : pivotValue a z = val f z := by simp [f,inside z hz]
  refine ⟨fun _ hz ↦ (ht.scale hz).summable, fun z hz ↦ ?_, ?_, fun hr he hc ↦ ?_⟩
  · rw [eq z hz]
    exact h.val_pivot z
  · intro z hz b hb
    dsimp only at hb ⊢
    rw [eq z hz] at hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.usc z b hb)]
      with w hw hw'
    rw [eq w hw]
    exact hw'
  · exact h.formula hr (fun z hz ↦ (congrArg D (eq z hz)).symm.trans (he z hz)) hc

/-! ## Application to Arc disks -/

open TopologicalSpace Germ

namespace Local

variable {U : Opens ℂ} {A : ArcCat U P}

lemma pivot {f : A ⟶ A} (hf : NColumn (f - 𝟙 _)) (z : ℂ) (hz : z ∈ U) :
    Pivot ((eval z hz).map f) := by
  have := hf.nuclear_eval z hz
  rw [Functor.map_sub,CategoryTheory.Functor.map_id] at this
  exact this

lemma uscAt {f : A ⟶ A} (hf : NColumn (f - 𝟙 _)) {z : ℂ} (hz : z ∈ U) :
    UpperSemicontinuousAt (fun w => D (value f w)) z := by
  have p (w) (hw : w ∈ U) : Pivot (value f w) := by
    rw [value_mem f hw]
    exact pivot hf w hw
  have m := U.isOpen.mem_nhds hz
  intro a ha
  refine D_usc (p z hz) (eventually_of_mem m p) ?_ ha
  refine (hf.tendsto_massCost_value hz 0).congr' ?_
  filter_upwards [m] with w hw
  rw [value_sub,value_sub,value_id _ hw,value_id _ hz,sub_sub_sub_cancel_right]

lemma usc {f : A ⟶ A} (hf : NColumn (f - 𝟙 _)) {p : ℂ → ℂ}
    (hp : Continuous p) (hm : ∀ z, p z ∈ U) :
    UpperSemicontinuous fun z => D ((eval _ (hm z)).map f) := by
  intro z a ha
  have eq (w) := value_mem f (hm w)
  simpa only [eq] using (hp.tendsto z).eventually (uscAt hf (hm z) a (by simpa [eq]))

lemma exists_formula {f : A ⟶ A} (hf : NColumn (f - 𝟙 _)) {d : ℂ → EReal}
    (he : ∀ z (hz : z ∈ U), D ((eval z hz).map f) = d z)
    (B : Disk) (hb : B.set ⊆ U) (hr : 0 < B.r) (hc : d B.c ≠ ⊥) :
    ∃ r, Formula r ((expands B hb).map f) d B.c B.r := by
  obtain ⟨W,e,hi,he',h⟩ := hf.smallBound B hb
  obtain ⟨r,h⟩ := exists_mark (a := fun k ↦ e ≫ _) h
  refine ⟨r, ?_⟩
  let a := (expands B hb).map (f - 𝟙 _)
  rw [show (expands B hb).map f = 𝟙 _ + a by simp [a]]
  refine (disk_identity a e he' h).formula hr (fun z hz ↦ ?_) hc
  have hz' := hb (mem_disk B hz)
  rw [← he _ hz', ← value_mem f hz',pivotValue,(hf.column.hasSum_value _ _ hz).tsum_eq,
    value_sub,value_id _ hz',add_sub_cancel]

/-- The single-disk submean and lift-cost identity. -/
lemma disk {f : A ⟶ A} (hf : NColumn (f - 𝟙 _)) {d : ℂ → EReal}
    (he : ∀ z (hz : z ∈ U), D ((eval z hz).map f) = d z)
    (B : Disk) (hb : B.set ⊆ U) (hr : 0 < B.r) (hc : d B.c ≠ ⊥) :
    LeMean (d B.c).toReal d (circ B.c B.r) ∧
    ∀ {W : Ban ℂ P} (g : W ⟶ A.base) [IsIso g], ocost g 0 = 0 →
      Tendsto (fun n ↦ liftCost (mapPi (fun _ ↦ g) ≫
          (jet n).map ((expands B hb).map f)) (3 * Real.log n) / n)
        atTop (𝓝 (ENNReal.ofReal (increment d B.c B.r))) := by
  obtain ⟨r,h⟩ := exists_formula hf he B hb hr hc
  exact ⟨h.leMean,fun g _ _ ↦ (h.law g).log (by norm_num)⟩

lemma global {A : ArcCat ⊤ P} {f : A ⟶ A} (hf : NColumn (f - 𝟙 _)) :
    Subharmonic fun z => D ((PV.atPt z).map f) where
  ne_top _ := D_ne_top _
  usc := usc hf continuous_id (fun z => Set.mem_univ z)
  leMean_circ {z} hz {r} hr := (disk hf (d := fun z => D ((PV.atPt z).map f)) (fun _ _ => rfl)
    ⟨z,r,hr.le⟩ (PV.on_top _) hr hz).1

lemma global_add {A : ArcCat ⊤ P} (b : A ⟶ A) (hb : NColumn b) :
    Subharmonic (fun z => D (𝟙 _ + (PV.atPt z).map b)) := by
  have := global (f := 𝟙 _ + b) (by simpa)
  convert this using 1
  funext z
  rw [Functor.map_add,CategoryTheory.Functor.map_id]

end Local

section
variable {X : Entire (Ban ℂ P)} {f : X ⟶ X} {c : ℂ} {r : ℝ}

lemma column (h : NSeries (f - 𝟙 _)) : NColumn ((ofEntire ⊤).map f - 𝟙 _) := by
  simpa using h.nColumn ⊤

lemma subharmonic (h : NSeries (f - 𝟙 _)) : Subharmonic (ld f) := by
  simpa [PV.atPt,eval_ofEntire,ld] using! Local.global (column h)

theorem jensen_small (h : NSeries (f - 𝟙 _))
    (hc : ld f c ≠ ⊥) (hr : 0 < r)
    {W : Ban ℂ P} (g : W ⟶ X.base) [IsIso g] (hg : ocost g 0 = 0) :
    Tendsto (fun n ↦ liftCost (mapPi (fun _ ↦ g) ≫
        (jet n).map (((Entire.center c r).map f).series)) (3 * Real.log n) / n)
      atTop (𝓝 (ENNReal.ofReal (increment (ld f) c r))) := by
  let B : Disk := ⟨c,r,hr.le⟩
  have := (Local.disk (column h) (d := ld f) (fun z hz => by rw [eval_ofEntire]; rfl)
    B (PV.on_top B) hr hc).2 g hg
  rw [expands_ofEntire] at this
  exact this

end
end BSD.P3.Jensen.JImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
