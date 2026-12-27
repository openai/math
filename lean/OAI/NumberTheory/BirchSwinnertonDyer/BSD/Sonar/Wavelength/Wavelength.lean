module
public import OAI.NumberTheory.BirchSwinnertonDyer.Audio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Track.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Reflection

/-!
# The explicit formula

* Using the global partial fraction expansion
* Applying the factorization theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

namespace Wavelength

open BSDSpec.Track BSDSpec.P5 Line

variable {A : Points K} {b : A.Coeff} {D : EulerProduct K}
variable {v m : ℂ → ℝ}

/-! ## Inserting the partial fraction expansion -/

section

variable {φ : ℝ → ℂ}

/-- Fold the affine correction into the term at zero. -/
def kernel (m : ℂ → ℝ) (a b w z : ℂ) : ℂ :=
  if w = 0 then a + b*z + m 0 / z else dTerm m 2 w z

lemma gap {w : ℂ} (hw : w.re ≤ 1/2) (y) :
    1/2 ≤ ‖Z y - w‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,re]
  linarith

lemma kernel_integrates (h : Test φ) (hx : tsupport φ ⊆ Ioi 0)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 1/2)
    (a b w : ℂ) :
    Integrates φ (kernel m a b w) (m w * lap φ w) := by
  by_cases hw : w = 0
  · subst w
    unfold kernel
    simpa [div_eq_mul_inv] using! (h.affine hx a b).add
      ((h.pole hx (by norm_num : (0:ℂ).re < 1)).const_mul (m 0))
  by_cases hm : m w = 0
  · rw [hm,Complex.ofReal_zero,zero_mul]
    exact integrates_zero.congr (by simp [kernel,dTerm,hw,hm])
  have hl := left w hm
  have se := ((h.pole hx (by linarith : w.re < 1)).add
    (h.affine hx (1/w) (1/w^2))).const_mul (m w)
  rw [add_zero] at se
  refine se.congr fun y => ?_
  simp only [kernel,dTerm,ite_eq_right hw]
  have : Z y - w ≠ 0 := norm_pos_iff.mp (by linarith [gap hl y])
  field_simp
  ring

lemma kernel_bound (left : ∀ z, m z ≠ 0 → z.re ≤ 1/2)
    (a b w : ℂ) (y : ℝ) :
    ‖kernel m a b w (Z y)‖ ≤
      ((if w = 0 then ‖a‖ + ‖b‖ + |m 0| else 0)
        + 3 * (|m w| / ‖w‖^3)) * ‖Z y‖^3 := by
  have hn := Line.one_le y
  have ht : 1 ≤ ‖Z y‖^3 := one_le_pow₀ hn
  by_cases hw : w = 0
  · subst w
    simp [kernel]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_mul, norm_div,Complex.norm_real,Real.norm_eq_abs]
    refine add_le_add ((norm_add_le _ _).trans ?_)
      ((div_le_self (by positivity) hn).trans (le_mul_of_one_le_right (abs_nonneg _) ht))
    rw [norm_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) ht)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) (norm_nonneg _))
  simp only [kernel, dTerm,ite_eq_right hw,zero_add,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,norm_pow]
  by_cases hm : m w = 0
  · simp [hm]
  have hw' := norm_pos_iff.mpr hw
  have hg := gap (left w hm) y
  have hg' : 0 < ‖Z y - w‖ := by linarith
  have hle : ‖w‖ ≤ 3 * ‖Z y‖ * ‖Z y - w‖ := by
    have he := norm_sub_le (Z y) (Z y - w)
    rw [sub_sub_cancel] at he
    nlinarith
  field_simp
  linarith

open Polynomial in
lemma spectral (h : Test φ) (hx : tsupport φ ⊆ Ioi 0)
    (left : ∀ z, m z ≠ 0 → z.re ≤ 1/2)
    {Q : ℂ → ℂ} (hs : AtSlope v m Q 2) :
    HasSum (fun w => m w * lap φ w)
      (∫ y, Q (Z y) * Line.H φ y) := by
  have hmom := hs.moment 3 (by norm_num)
  simp only [Real.rpow_ofNat] at hmom
  obtain ⟨-,hd,P,-,hp,-,-,he⟩ : Factorizes v m Q 2 := by
    simpa using hs.factorization
  obtain ⟨b,a,hab⟩ := exists_eq_X_add_C_of_natDegree_le_one
    ((natDegree_derivative_le P).trans (by omega))
  refine h.series (f := kernel m a b) (kernel_integrates h hx left a b) ?_
    (kernel_bound left a b) (fun y => ?_)
  · exact (hasSum_ite_eq _ _).summable.add (hmom.mul_left _)
  · have hz : m (Z y) = 0 := by
      by_contra hn
      have := left _ hn
      norm_num [re] at this
    obtain ⟨u,hsu,hu⟩ := hd.1 {Z y} isCompact_singleton
      (singleton_subset_iff.mpr (by simpa))
    have ht : Summable (fun w => dTerm m 2 w (Z y)) :=
      hsu.of_norm_bounded (fun w => hu _ _ rfl)
    rw [he _ hz,hab]
    simp only [eval_add,eval_mul,eval_C,eval_X]
    rw [add_comm _ a]
    convert (hasSum_ite_eq 0 _).add ht.hasSum using 1
    funext w
    by_cases hw : w = 0 <;> simp [kernel,dTerm,hw]

lemma arithmetic (h : Test φ) (hc : Carrier q (tones D)) (hp : Played D)
    {Q : ℂ → ℂ} (he : EqOn Q (logDeriv (centered D)) initial) :
    ∑ᶠ i, atom q (tones D) i * φ (time q i) =
      ∫ y, Q (Z y) * Line.H φ y := by
  rw [← tsum_eq_finsum (L := .unconditional _) (hc.finite_response h.compact _)]
  apply HasSum.tsum_eq
  refine h.series (fun i => (h.wave _).const_mul _)
    (hc.summable_atom (by norm_num : (1:ℝ)/2 < 1)) ?_ ?_
  · intro i y
    simp [Complex.norm_exp, re]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Line.one_le _))
  · intro y
    have hy : 1/2 < (Z y).re := by norm_num [re]
    rw [he hy]
    exact hp.derivative hc _ hy

end


variable {d : ℕ}

lemma marked (hd : Eligible D d) :
    ∃ v m, Profile (logModulus (centered D)) v m ∧
      EqOn (dLog v m) (logDeriv (centered D)) initial ∧ Marks D m := by
  obtain ⟨-,hu,hs⟩ := factorization.starts hd
  obtain ⟨v,m,hp⟩ := factorization.exists_profile _ hs
  have hf := factorization.facts hs hp
  have he := hf.dlog _ hu hp.2
  exact ⟨v,m,hp,he,_,hf.geometry.meromorphic,he,hf.geometry.residue⟩

lemma tuned_radio (hd : Eligible D d)
    {e : ℕ} (ht : ∀ v, WellTuned (D v) (q v) e) (hm : Marks D m) :
    Radio q (tones D) m := by
  have hc := (band K).carrier ht
  obtain ⟨v,m',hp,he,hm'⟩ := marked hd
  obtain rfl := hm.unique hm'
  have hf := factorization.facts (factorization.starts hd).2.2 hp
  have left : ∀ z, m z ≠ 0 → z.re ≤ 1/2 :=
    fun z hz => not_lt.mp fun h => hz (hf.geometry.initial_zero z h)
  refine ⟨hc, ?_, left, ?_, ?_⟩
  · intro E hE
    obtain ⟨R,hR⟩ := hE.isBounded.subset_closedBall 0
    exact (hf.geometry.flecks.finite R).subset (inter_subset_inter_left _ hR)
  · obtain ⟨C,n,F,hC,-,hle⟩ := hf.geometry.fractions
    refine ⟨n,2*C,by linarith,?_⟩
    intro y R hR
    have u := abs_nonneg y
    have l := Real.log_nonneg (show 1 ≤ 2 + |y| by linarith)
    have hH : 1 ≤ Track.H y := by
      rw [Track.H, M]
      linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log (2 + |y|) by linarith)]
    have hR' : C * Track.H y ^ n ≤ R := by
      refine le_trans ?_ hR
      have : 0 ≤ Track.H y := by linarith
      have : 0 ≤ 2*C := by linarith
      gcongr
      · linarith
      · rw [Track.H,M]
        gcongr
        linarith
    have hr := (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hH)).trans hR'
    have r0 : 0 ≤ R := by linarith
    refine le_trans (le_trans (le_add_of_nonneg_right ?_) (hle y R hr (.inr hR')).1) ?_
    · exact div_nonneg (integral_nonneg fun _ => by positivity) (by positivity)
    · rw [M, show 2*C*R*(R+Real.log (2+|y|)) = C*(2*(R+Real.log (2+|y|)))*R by ring]
      have : 0 ≤ C := by linarith
      gcongr
      linarith
  · intro φ hφ hcmp hsup hdec
    have h : Test φ := ⟨hφ,hcmp,hdec⟩
    rw [arithmetic h hc (played ht) he]
    exact spectral h hsup left (hf.slope _ (by norm_num) hf.geometry.quadratic)

lemma resonant_of_radio (hd : Eligible D d)
    (hr : ∀ m, Marks D m → Radio q (tones D) m) :
    Resonant D := by
  obtain ⟨_,m,-,-,hm⟩ := marked hd
  exact ⟨(band K).finite_time, ⟨m,hm,fun _ h => h.unique hm⟩,
    fun m h => ⟨(hr m h).finite,(hr m h).pulse⟩⟩

lemma symmetry (ht : ∀ v, WellTuned (D v) (q v) d)
    (hc : ∀ v j, conj (tones D v j) = tones D v j)
    (hm : Marks D m) : Marks D (m ∘ conj) := by
  obtain ⟨Q,hq,he,hr⟩ := hm
  refine ⟨fun z => conj (Q (conj z)), ?_, ?_, ?_⟩
  · intro z
    obtain ⟨n,hn⟩ := hq (conj z)
    exact ⟨n, by simpa [Function.comp_def] using P1.MFunc.analytic_conjugate hn⟩
  · intro z (hz : 1/2 < z.re)
    have he' : 1/2 < (conj z).re := by simpa using hz
    dsimp only
    rw [he he']
    have hs := (played ht).derivative ((band K).carrier ht)
    apply HasSum.unique _ (hs z hz)
    have h := (hs _ he').map conj Complex.continuous_conj
    simpa only [Function.comp_def,atom,map_mul,map_div₀,map_neg,map_natCast,Complex.conj_ofReal,
      hc,← Complex.exp_conj,starRingEnd_self_apply] using h
  · intro z
    have ht' : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) :=
      Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin
        (fun _ hw he => hw ((starRingEnd ℂ).injective he))
    simpa [Function.comp_def] using
      (Complex.continuous_conj.tendsto _).comp ((hr _).comp ht')

private lemma eq_canonical (ha : A.IsAV) (hd : IsEuler A D) :
    D = A.euler := by
  have h := (factorization.choices A ha).1.euler
  exact h.unique hd (Classical.epsilon_spec h.exists)

private lemma tuned (ha : A.IsAV) (hd : IsEuler A D) (v : FinitePrime K) :
    WellTuned (D v) (q v) (2 * A.dim) := by
  rw [eq_canonical ha hd]
  exact ha.wellTuned v

theorem radio (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) :
    Radio q (tones D) m := by
  exact tuned_radio (.av A D ha hd) (tuned ha hd) hm

theorem radio_proj (ha : A.IsAV) (hb : IsIdempotentElem b)
    (hd : IsProj A b D) (hm : Marks D m) :
    Radio q (tones D) m := by
  obtain ⟨_,he⟩ := Eligible.of_proj ha hb hd
  have hu (v : FinitePrime K) : WellTuned (D v) (q v) (2 * A.dim) := by
    exact ha.wellTuned_proj hb hd v
  exact tuned_radio he hu hm

theorem explicit_formula : Explicit := by
  intro K _ _ A ha
  obtain ⟨ok,-,ok'⟩ := factorization.choices A ha
  exact ⟨⟨ok,fun D hd => resonant_of_radio (.av A D ha hd) (fun _ => radio ha hd)⟩,
    fun b hb => ⟨ok' b hb, fun _ hd =>
      let ⟨_,he⟩ := Eligible.of_proj ha hb hd
      resonant_of_radio he (fun _ => radio_proj ha hb hd)⟩⟩

theorem marks_conj (ha : A.IsAV) (hd : IsEuler A D) (hm : Marks D m) (z : ℂ) :
    m (conj z) = m z := by
  have hc v j : conj (tones D v j) = tones D v j := by
    rw [eq_canonical ha hd]
    exact ha.conj_tones v j
  exact congrFun ((symmetry (tuned ha hd) hc hm).unique hm) z

end Wavelength

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
