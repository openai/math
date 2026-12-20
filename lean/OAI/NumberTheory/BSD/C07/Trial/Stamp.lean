module
public import OAI.NumberTheory.BSD.C07.Trial.Stain
public import OAI.NumberTheory.BSD.C07.Payload.Moment
public import OAI.NumberTheory.BSD.C06.Poly.Pair
import OAI.NumberTheory.BSD.C07.Payload.Residual

/-!
# Final calibration step: a probability reading of a PSD form

Hypotheses (`Stamp`): pooled laws for all stains, with one trial on
two axes. PSD with prescribed diagonal values; trial reads mixed
entry. This is all for masks on measurable events over each stained
phase law.

Then if threshold deep enough, the phase has unit norm a.e. Such
unitarity transfers between readings (in particular, permanent
and temporary trials) via their common stained laws. Given
unitarity, calibration is exact (no extra depth needed).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.Reading

open MeasureTheory HeckeWeil.AR
open scoped Quaternion RealInnerProductSpace

variable {B : Box} {L : Type 1} [RankLat L] {C : Ctx B L}

structure Pooling (O : Reading C) (ρ : ℝ) (G : Stain → LayerLaw ⊤) : Prop where
  pos : 0 < ρ
  eqn (p : Stain) : O.pool p = ENNReal.ofReal ρ • (G p).μ.restrict (B.region ⊤)

variable {O : Reading C} {ρ : ℝ} {G : Stain → LayerLaw ⊤}

namespace Pooling

variable (h : O.Pooling ρ G)
include h

variable {L' : Type 1} [RankLat L']

lemma augment [Probability] {f : L → L'} {d : Dial} {hit : ℝ → Sig → L'}
    (O' : Reading (C.augment f d hit)) {r : ℝ} (hr : 0 < r) (hs : Scales f r)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y) :
    O'.Pooling (r * ρ) G where
  pos := mul_pos hr h.pos
  eqn p := by rw [O.pool_augment p O' hr.le hs hi, h.eqn, smul_smul, ENNReal.ofReal_mul hr.le]

private lemma unit_iff {p : Stain} {F : Set (Z ⊤)} (hF : MeasurableSet F)
    (he : p.paint ⁻¹' F = {w | ‖w.2‖ = 1}) :
    O.IsUnit ↔ ∀ᵐ x ∂(G p).μ.restrict (B.region ⊤), x.1 ∈ F := by
  change (∀ᵐ a ∂O.D.mass, O.phase a ∈ {w | ‖w.2‖ = 1}) ↔ _
  rw [← he]
  change (∀ᵐ a ∂O.D.mass, (O.film p a).1 ∈ F) ↔ _
  rw [← ae_map_iff (O.measurable_film p).aemeasurable (measurable_fst hF), ← pool, h.eqn,
    ae_iff, ae_iff, Measure.smul_apply, smul_eq_mul,
    mul_eq_zero_iff_left (ENNReal.ofReal_pos.mpr h.pos).ne']

lemma transfer {C' : Ctx B L'} {O' : Reading C'} {ρ' : ℝ}
    (h' : O'.Pooling ρ' G) : O.IsUnit ↔ O'.IsUnit := by
  obtain ⟨p,F,hF,he⟩ := Stain.exists_mark (s := {w | ‖w.2‖ = 1})
    (measurableSet_eq_fun measurable_snd.norm measurable_const)
  rw [h.unit_iff hF he, h'.unit_iff hF he]

lemma moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Stain) {f : Z ⊤ → E} (hf : StronglyMeasurable f)
    {F : Set (Z ⊤)} (hF : MeasurableSet F) (d : Dial) (e : ℝ) :
    ∫ a in O.phase ⁻¹' (p.paint ⁻¹' F),
        O.weight d e a • f (p.paint (O.phase a)) ∂O.D.mass =
      ρ • ∫ z in F, f z ∂(G p).coneMoment B d.ell e := by
  rw [(G p).setIntegral_coneMoment B d.ell e hf hF,
    ← Measure.restrict_restrict (measurable_fst hF),
    ← ENNReal.toReal_ofReal h.pos.le, ← integral_smul_measure,
    ← Measure.restrict_smul, ← h.eqn, pool, Measure.restrict_map (O.measurable_film p)
      (measurable_fst hF), integral_map_of_stronglyMeasurable (O.measurable_film p)]
  · rfl
  exact (show Continuous (fun x : Z ⊤ × ℝ => coneWeight d.ell e x.1.t x.2) from
    by fun_prop).stronglyMeasurable.smul (hf.comp_measurable measurable_fst)

end Pooling

/-- The trial at the given index presents entries of the form. -/
structure Stamp (O : Reading C) (G : Stain → LayerLaw ⊤)
    (i : C.I) (d : Dial) (e K : ℝ) (y z : Axis)
    (H : Stain → Set (Z ⊤) → QPair) : Prop where
  pooling : O.Pooling (64 * d.a * d.c * K) G
  dial : C.dial i = d
  good : d.Good B e
  psd (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) (q : ℍ) :
    0 ≤ (H p F).diag (y.qrow - q • z.qrow)
  yy (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    (H p F).diag y.qrow =
      K * ∫ z in F, z.freq ∂(G p).coneMoment B d.ell e
  zz (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    (H p F).diag z.qrow = K * ((G p).coneMoment B d.ell e).real F
  mix (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) (q : Fin 4) :
    ∑ σ, sign σ * len (O.pick p F ⊓ C.hit i e (q,σ)) =
      4 * (δ : ℝ)^2 * d.r * d.s * ⟪qb q, (H p F).entry y z⟫

namespace Stamp

private lemma coef (d : Dial) (t : ℝ) :
    4 * (δ : ℝ)^2 * d.r * d.s * t / (4 * d.b) = (64 * d.a * d.c) * t := by
  rw [Dial.b, d.a_eq, d.c_eq]
  have hr := d.r_pos
  have hs := d.s_pos
  have hδ := δ_pos
  field_simp

private lemma pos (d : Dial) : 0 < 64 * d.a * d.c :=
  mul_pos (mul_pos (by norm_num) d.a_pos) d.c_pos

variable {i : C.I} {d : Dial} {e K : ℝ} {y z : Axis}
    {H : Stain → Set (Z ⊤) → QPair}
variable (h : Stamp O G i d e K y z H)
include h

lemma mix_read (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    O.contrast i e (p.paint ⁻¹' F) = (64 * d.a * d.c) • (H p F).entry y z := by
  rw [contrast, ← pick, h.dial]
  simp_rw [h.mix p hF, coef, mul_smul, ← Finset.smul_sum]
  rw [qb.sum_repr']

lemma yy_read (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    ∫ a in O.phase ⁻¹' (p.paint ⁻¹' F),
        O.nu a * O.weight d e a ∂O.D.mass =
      (64 * d.a * d.c) * (H p F).diag y.qrow := by
  simp_rw [mul_comm (O.nu _)]
  rw [h.yy p hF, ← mul_assoc _ K]
  exact h.pooling.moment p Z.continuous_freq.stronglyMeasurable hF d e

lemma zz_read (p : Stain) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    ∫ a in O.phase ⁻¹' (p.paint ⁻¹' F), O.weight d e a ∂O.D.mass =
      (64 * d.a * d.c) * (H p F).diag z.qrow := by
  rw [h.zz p hF, ← mul_assoc _ K]
  simpa using h.pooling.moment p (f := fun _ => (1 : ℝ)) stronglyMeasurable_const hF d e

lemma positive : O.Positive i e := by
  intro s hs v
  obtain ⟨p,F,hF,rfl⟩ := Stain.exists_mark hs
  rw [h.dial,h.mix_read p hF,h.yy_read p hF,h.zz_read p hF, real_inner_smul_right,
    mul_left_comm 2, mul_left_comm (‖v‖ ^ 2), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos d).le
  have hn := h.psd p hF v
  rw [MaskMoments.expand] at hn
  linarith only [hn]

lemma dial_good : (C.dial i).Good B e := h.dial ▸ h.good

variable [Probability]

lemma unit (hd : d.ell * B.h < e) : O.IsUnit :=
  Probability.unit h.dial_good h.positive (by rwa [h.dial])

lemma result (hu : O.IsUnit) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    (H .finish F).entry y z =
      K • ∫ z in F, z.mark ∂(G .finish).coneMoment B d.ell e := by
  refine smul_right_injective ℍ (pos d).ne' ?_
  dsimp only
  rw [← h.mix_read _ hF,
    Probability.contrast h.dial_good h.positive (Stain.finish.measurable_paint hF),
    h.dial, smul_smul,
    ← h.pooling.moment _ Z.continuous_mark.stronglyMeasurable hF]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hu.coe_z] with a ha
  rw [← ha]
  change _ = _ • (O.z a).mark
  rw [Z.mark, Z.rho_eq_sqrt]
  rfl

end Stamp
end OAI.NumberTheory.BSD.C07.Trial.Reading
