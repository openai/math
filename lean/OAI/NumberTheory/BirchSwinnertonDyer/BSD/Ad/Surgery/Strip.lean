module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert

/-! # Vertical strip inequalities

Dirichlet mass dominates one half the squared vertical derivative.
Two applications of AC on lines:
* lower bound from the change in value across a strip;
* Hardy inequality controlling area integral in terms of mass.

For upper bounds there is also a sharp elementary calculation of
the cost of a ramp (or a contraction thereof).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology MeasureTheory
open RS CAT
open scoped ENNReal NNReal

def strip (a : ℝ) : Set ℂ := {z | a < z.im ∧ z.re ∈ Ico 0 6}

def slab (a b : ℝ) : Set ℂ := {z | z.im ∈ Ioc a b ∧ z.re ∈ Ico 0 6}

variable {X : Type*} [MetricSpace X]
variable {a b : ℝ}

lemma mstrip (a : ℝ) : MeasurableSet (strip a) :=
  (Complex.continuous_im.measurable measurableSet_Ioi).inter
    (Complex.continuous_re.measurable measurableSet_Ico)

lemma mslab (a b : ℝ) : MeasurableSet (slab a b) :=
  (Complex.continuous_im.measurable measurableSet_Ioc).inter
    (Complex.continuous_re.measurable measurableSet_Ico)

lemma slab_strip (a b : ℝ) : slab a b ⊆ strip a := fun _ hz => ⟨hz.1.1, hz.2⟩

private lemma box (a b : ℝ) :
    MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Ico 0 6)).prod (volume.restrict (Ioc a b)))
      (volume.restrict (slab a b)) := by
  rw [Measure.prod_restrict]
  have := Complex.volume_preserving_equiv_real_prod.symm _
  have h : (Complex.measurableEquivRealProd.symm ⁻¹' slab a b) =
      (Ico 0 6 ×ˢ Ioc a b) :=
    ext (fun _ => and_comm)
  rw [← h]
  exact this.restrict_preimage (mslab a b)

/-- One-sided Fubini for a slab, with an auxiliary integrable majorizer. -/
private lemma integrate {f g : ℂ → ℝ} (hf : IntegrableOn f (slab a b))
    (hg : IntegrableOn g (slab a b))
    {c : ℝ} (h : ∀ x, IntegrableOn (fun y => g ⟨x,y⟩) (Ioc a b) →
      c ≤ ∫ y in Ioc a b, f ⟨x,y⟩) :
    6 * c ≤ ∫ z in slab a b, f z := by
  rw [← (box a b).integral_comp' f]
  have hf' := (box a b).integrable_comp_of_integrable hf
  have hg' := (box a b).integrable_comp_of_integrable hg
  simp only [Function.comp_def] at hf'
  rw [integral_prod _ hf']
  have H : (∫ _ : ℝ in Ico 0 6, c) = 6 * c := by norm_num [smul_eq_mul]
  rw [← H]
  exact integral_mono_ae (integrable_const c) hf'.integral_prod_left
    (hg'.prod_right_ae.mono fun x hx => h x hx)

private def twice (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  speed u z 1 ^ 2 + speed u z Complex.I ^ 2

private lemma twice_integral {u : ℂ → ℝ} (hu : ∀ z : ℂ, a ≤ z.im → LipAt u z)
    (hf : (dir ℝ).mass u (strip a) < ∞) (b : ℝ) :
    IntegrableOn (twice u) (slab a b) ∧
      (∫ z in slab a b, twice u z) ≤ 2 * ((dir ℝ).mass u).real (strip a) := by
  have hu' : ∀ z ∈ slab a b, LipAt u z := fun z hz => hu _ hz.1.1.le
  have hb := (measure_mono (slab_strip a b)).trans_lt hf
  refine ⟨(integrable_speed_sq (mslab a b) hu' hb 1).add
    (integrable_speed_sq (mslab a b) hu' hb _), ?_⟩
  have hm := measureReal_mono (slab_strip a b) hf.ne
  rw [dir_mass_real_trace (mslab a b) hu', integral_div] at hm
  unfold twice
  linarith

private lemma line_ac {u : ℂ → ℝ} (hu : ∀ z : ℂ, a ≤ z.im → LipAt u z)
    (hab : a ≤ b) (x : ℝ) :
    AbsolutelyContinuousOnInterval (fun y => u ⟨x,y⟩) a b := by
  have : ∀ y ∈ uIcc a b, LipAt (fun y => u ⟨x,y⟩) y := by
    rw [uIcc_of_le hab]
    intro y hy
    exact (hu _ hy.1).comp (ACL.isometry_vertical x).lipschitzWith.lipAt
  obtain ⟨_, h⟩ := lipschitz_compact isCompact_uIcc this
  exact h.absolutelyContinuousOnInterval

private lemma diametric (u : ℂ → ℝ) (x y : ℝ) :
    deriv (fun y => u ⟨x,y⟩) y ^ 2 ≤ twice u ⟨x,y⟩ :=
  (ACL.deriv_le_vertical u x y).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma strip_lower {u : ℂ → ℝ} (hu : ∀ z : ℂ, a ≤ z.im → LipAt u z)
    (hf : (dir ℝ).mass u (strip a) < ∞) (hab : a < b)
    {d : ℝ} (h : ∀ x : ℝ, d ≤ (u ⟨x,b⟩ - u ⟨x,a⟩)^2) :
    3 * d / (b-a) ≤ ((dir ℝ).mass u).real (strip a) := by
  obtain ⟨hi, he⟩ := twice_integral hu hf b
  have : 6 * (d / (b-a)) ≤ 2 * ((dir ℝ).mass u).real (strip a) := by
    refine LE.le.trans (integrate hi hi ?_) he
    intro x hx
    rw [div_le_iff₀' (sub_pos.mpr hab), ← intervalIntegral.integral_of_le hab.le]
    exact (h x).trans (ACL.ac_bound hab.le (line_ac hu hab.le x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hx)
      (fun y _ => diametric u x y))
  rw [mul_div_assoc]
  linarith

private lemma line_hardy {f g : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntegrableOn g (Ioc a b)) (hd : ∀ y, deriv f y ^ 2 ≤ g y) :
    -(2 * (f a ^ 2 / a)) ≤ ∫ y in Ioc a b, 4 * g y - f y ^ 2 / y ^ 2 := by
  let F := fun y => f y ^ 2 / y
  have pos : ∀ y ∈ uIcc a b, 0 < y := by
    rw [uIcc_of_le hab]
    exact fun y hy => ha.trans_le hy.1
  have hF : AbsolutelyContinuousOnInterval F a b := by
    simp only [F, sq, div_eq_mul_inv]
    exact (hf.mul hf).mul
      (contDiffOn_id.inv (fun y hy => (pos y hy).ne')).absolutelyContinuousOnInterval
  have hi : IntegrableOn (deriv F) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF.intervalIntegrable_deriv
  have hi' : IntegrableOn (fun y => f y ^ 2 / y ^ 2) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((hf.continuousOn.pow _).div (continuousOn_id.pow _)
        (fun y hy => pow_ne_zero _ (pos y hy).ne')).intervalIntegrable
  apply le_trans (b:= ∫ y in Ioc a b, 2 * deriv F y)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
      hF.integral_deriv_eq_sub]
    have : 0 ≤ F b := div_nonneg (sq_nonneg _) (ha.le.trans hab)
    change -(2 * F a) ≤ _
    linarith
  refine integral_mono_ae (hi.const_mul _) ((hg.const_mul _).sub hi') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf.ae_differentiableAt] with y hy hf
  have hy' : y ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hy
  have hdF := (((hf hy').hasDerivAt.pow 2).div (hasDerivAt_id' y) (pos y hy').ne').deriv
  change deriv F y = _ at hdF
  change 2 * deriv F y ≤ _
  rw [hdF, Pi.pow_apply]
  have := pos y hy'
  field_simp
  linear_combination 4 * y^2 * hd y + sq_nonneg (2 * y * deriv f y - f y)

lemma strip_hardy {u : ℂ → ℝ} (hu : ∀ z : ℂ, a ≤ z.im → LipAt u z)
    (hf : (dir ℝ).mass u (strip a) < ∞)
    (ha : 0 < a) {D : ℝ} (hD : ∀ x, u ⟨x,a⟩ ^ 2 ≤ D) :
    (∫⁻ z in strip a, ENNReal.ofReal (u z ^ 2 / z.im ^ 2)) ≤
      ENNReal.ofReal (12 * (D/a) + 8 * ((dir ℝ).mass u).real (strip a)) := by
  have hm : Monotone (fun n : ℕ => slab a (a+n)) :=
    fun _ _ h _ hz => ⟨Ioc_subset_Ioc_right
      (add_le_add_right (by exact_mod_cast h) _) hz.1, hz.2⟩
  have he : strip a = ⋃ n : ℕ, slab a (a+n) := by
    refine le_antisymm (fun z hz => ?_) (iUnion_subset fun _ => slab_strip ..)
    obtain ⟨n,hn⟩ := exists_nat_gt (z.im - a)
    exact mem_iUnion.mpr ⟨n,⟨hz.1, by linarith⟩,hz.2⟩
  rw [← withDensity_apply _ (mstrip _)]
  conv_lhs => rw [he, hm.measure_iUnion]
  refine iSup_le fun n => ?_
  let b := a+n
  have hab : a ≤ b := by simp [b]
  obtain ⟨hi, he⟩ := twice_integral hu hf b
  let f := fun z => u z ^ 2 / z.im ^ 2
  have hf : IntegrableOn f (slab a b) := by
    have hk : IsCompact (Complex.reProdIm (Icc 0 6) (Icc a b)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hc : ContinuousOn f (Complex.reProdIm (Icc 0 6) (Icc a b)) := by
      intro z hz
      exact (((hu z hz.2.1).continuousAt.pow _).div
        (Complex.continuous_im.continuousAt.pow _)
        (pow_ne_zero _ (ha.trans_le hz.2.1).ne')).continuousWithinAt
    exact (hc.integrableOn_compact hk).mono_set (fun z hz =>
      ⟨Ico_subset_Icc_self hz.2, Ioc_subset_Icc_self hz.1⟩)
  rw [withDensity_apply _ (mslab a b),
    ← ofReal_integral_eq_lintegral_ofReal hf
      (Eventually.of_forall fun z => show 0 ≤ f z by unfold f; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 6 * (-(2 * (D/a))) ≤ ∫ z in slab a b, 4 * twice u z - f z := by
    refine integrate ((hi.const_mul _).sub hf) hi (fun x hx => ?_)
    apply le_trans _ (line_hardy ha hab (line_ac hu hab x) hx (diametric u x))
    gcongr
    exact hD x
  rw [integral_sub (hi.const_mul _) hf, integral_const_mul] at hb
  linarith

private lemma im_mass :
    (dir ℝ).mass Complex.im (slab a b) = ENNReal.ofReal (3 * (b-a)) := by
  have hv : volume (slab a b) = ENNReal.ofReal (6 * (b-a)) := by
    have h := (box a b).measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa [Measure.prod_restrict, Real.volume_Ico, Real.volume_Ioc, ENNReal.ofReal_mul] using h.symm
  have hd : dirDensity Complex.im = fun _ => 1/2 := by
    funext z
    have h : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
    rw [h.hasSpeed.trace, h.speed_eq, h.speed_eq]
    simp
  have hl : ∀ z ∈ slab a b, LipAt Complex.im z :=
    fun _ _ => Complex.imCLM.lipschitzWith.lipAt
  rw [dir_mass (mslab ..) hl, hd, setLIntegral_const, hv,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- No mass paid on a measurable piece on which values coincide. -/
lemma mass_inside {E : Type} [TopologicalSpace E] [Surface E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : E → X} (q : X) (h : ∀ z ∈ s, z ∉ t → f z = q) :
    (dir X).mass f s = (dir X).mass f (s ∩ t) := by
  have hz : (dir X).mass f (s \ t) = 0 := by
    have : (dir X).mass f (s \ t) ≤ (dir X).mass (fun _ : E => q) (s \ t) :=
      dir_le' (hs.diff ht) (fun _ _ => niceAt_const)
        (fun z hz w hw => by rw [h z hz.1 hz.2, h w hw.1 hw.2])
    simpa [dir_const] using this
  rw [← measure_inter_add_sdiff s ht, hz, add_zero]

lemma strip_upper {f : ℂ → X} (hab : a < b)
    (q : X) (hq : ∀ z : ℂ, b < z.im → f z = q)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ z : ℂ, a < z.im → ∀ w : ℂ, a < w.im →
      dist (f z) (f w) ≤ d / (b-a) * dist z.im w.im) :
    ((dir X).mass f).real (strip a) ≤ 3 * d^2 / (b-a) := by
  have hb : 0 < b-a := sub_pos.mpr hab
  let k : ℝ≥0 := ⟨d / (b-a), by positivity⟩
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [mass_inside (mstrip a) (mslab a b) q (by
      intro z hz hn
      exact hq z (not_le.mp fun hz' => hn ⟨⟨hz.1,hz'⟩,hz.2⟩)),
    inter_eq_self_of_subset_right (slab_strip ..)]
  have hl : ∀ z ∈ slab a b, NiceAt Complex.im z :=
    fun _ _ => niceAt_iff_lipAt.mpr Complex.imCLM.lipschitzWith.lipAt
  refine (dir_le (k:=k) (mslab ..) hl (fun z hz w hw => h z hz.1.1 w hw.1.1)).trans ?_
  rw [im_mass, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (k:ℝ) = d / (b-a) from rfl]
  field_simp
  exact le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
