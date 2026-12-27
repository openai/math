module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Normal

/-!
# A conditional Gaussian comparison on small probes

Compare hit-and-probe-event probability to hit probability times
the probe-event probability in tilted law. On the part of hit mass
where the common scalar component is near its tilted mean, we get a
*multiplicative* lower bound, working directly per certified tape.

Proof by scalar density comparison after orthogonal projection;
independent of tape dimension.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory ProbabilityTheory Real Set

namespace BSD.H.Restrict.Prob

set_option maxHeartbeats 50000

namespace Conditioning

section

variable {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

private lemma iter {x : Ω → E} {y : Ω → F} (hind : IndepFun x y μ)
    (hx : Measurable x) (hy : Measurable y) {A : Set (E × F)} (ha : MeasurableSet A) :
    Integrable (fun u => μ.real {v | (x u, y v) ∈ A}) μ ∧
    μ.real {u | (x u, y u) ∈ A} = ∫ u, μ.real {v | (x u, y v) ∈ A} ∂μ := by
  have eq (u) : μ {v | (x u, y v) ∈ A} = (μ.map y) (Prod.mk (x u) ⁻¹' A) :=
    (Measure.map_apply hy (ha.preimage (by fun_prop))).symm
  have meas : Measurable fun u => μ {v | (x u, y v) ∈ A} := by
    simp only [eq]
    exact (measurable_measure_prodMk_left ha).comp hx
  constructor
  · refine Integrable.of_bound meas.ennreal_toReal.aestronglyMeasurable (μ.real univ)
      (.of_forall fun _ => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  · change μ.real ((fun u => (x u, y u)) ⁻¹' A) = _
    unfold Measure.real
    rw [← Measure.map_apply (by fun_prop) ha,
      hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
      Measure.prod_apply ha,
      lintegral_map (measurable_measure_prodMk_left ha) hx,
      integral_toReal meas.aemeasurable (.of_forall fun _ => measure_lt_top ..)]
    simp only [eq]

end

section

variable {T N v β y : ℝ} (hN : 10 ≤ N) (hv : v ∈ Icc (1/2) 1)
  (hp : 0 ≤ β) (hb : β ≤ 1/N^5) (hy : |y - T*β| ≤ 1/N^5)

private lemma pdf (m : ℝ) {w : ℝ} (hw : 0 < w) (A) :
    (gaussianReal m w.toNNReal).real A = ∫ z in A, gaussianPDFReal m w.toNNReal z := by
  rw [Measure.real,gaussianReal_apply_eq_integral m (toNNReal_pos.mpr hw).ne',
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]

include hN

private lemma room : 100 ≤ N^2 ∧ 1/N^5 ≤ 1/4 := by
  have p : 0 < N := by linarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (4:ℝ) ≤ 10^5).trans (by gcongr))⟩

include hv hb

private lemma positive : 1/4 ≤ v - β := by linarith only [hv.1,hb,room hN]

private lemma error {a d : ℝ} (ha : |a| ≤ N) (hd : |d| ≤ 1/N^5) :
    (v*(a-d)^2 - (v-β)*a^2)/(2*v*(v-β)) ≤ 1/N := by
  have den : 1/4 ≤ 2*v*(v-β) := calc
    _ = 2*(1/2)*(1/4:ℝ) := by norm_num
    _ ≤ _ := by
      have := hv.1
      have := positive hN hv hb
      gcongr
  have pn : 1 < N := by linarith only [hN]
  have pv : 0 < v := by linarith only [hv.1]
  have hd' : |-2*a+d| ≤ 3*N := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha, abs_le.mp hd, (room hN).2,hN]
  rw [div_le_iff₀ (by linarith only [den])]
  calc
    _ = β*|a|^2 + v*((-2*a+d)*d) := by rw [sq_abs]; ring
    _ ≤ 1/N^5*N^2 + v*(|-2*a+d| * |d|) := by
      apply add_le_add
      · gcongr
      · rw [← abs_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) pv.le
    _ ≤ 1/N^5*N^2 + 1*(3*N^2*(1/N^5)) := by
      have hd'' : |-2*a+d| ≤ 3*N^2 := by nlinarith only [hd',pn]
      have := hv.2
      gcongr
    _ ≤ 1/N*(1/4) := by
      have p : 0 < N := by linarith only [pn]
      field_simp
      linarith only [(room hN).1]
    _ ≤ _ := by gcongr

include hp hy

private lemma density (z : ℝ) (hz : |z-v*T| ≤ N) :
    gaussianPDFReal 0 v.toNNReal z * exp (T*y - T^2*β/2 - 1/N) ≤
      gaussianPDFReal y (v-β).toNNReal z := by
  have pv : 0 < v := by linarith only [hv.1]
  have pw : 0 < v-β := by linarith only [positive hN hv hb]
  rw [gaussianPDFReal, gaussianPDFReal, coe_toNNReal _ pv.le,
    coe_toNNReal _ pw.le, sub_zero, mul_assoc, ← exp_add]
  have ident :
      -(z^2)/(2*v) + (T*y - T^2*β/2) - (-(z-y)^2/(2*(v-β))) =
        (v*((z-v*T)-(y-T*β))^2 - (v-β)*(z-v*T)^2)/(2*v*(v-β)) := by
    field_simp
    ring
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have := sub_le_self v hp
    gcongr
  · apply exp_le_exp.mpr
    rw [← add_sub_assoc, sub_le_comm, ident]
    exact error hN hv hb hz hy

private lemma minor {A} (ha : MeasurableSet A) :
    (gaussianReal 0 v.toNNReal).real (A ∩ {z | |z-v*T| ≤ N}) * exp (T*y - T^2*β/2 - 1/N) ≤
      (gaussianReal y (v-β).toNNReal).real A := by
  refine le_trans ?_ (measureReal_mono (inter_subset_left (t := {z | |z-v*T| ≤ N})))
  have core : MeasurableSet {z | |z-v*T| ≤ N} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [pdf _ (by linarith only [hv.1]),pdf _ (by linarith only [positive hN hv hb]),
    ← integral_mul_const]
  exact setIntegral_mono_on ((integrable_gaussianPDFReal ..).mul_const _).integrableOn
    (integrable_gaussianPDFReal ..).integrableOn (ha.inter core)
    fun z hz => density hN hv hp hb hy z hz.2

end

variable {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable [Fintype I] [Fintype J]
variable (μ : Measure E) [IsGaussian μ]

private lemma independent (X : I → StrongDual ℝ E) (Y : J → StrongDual ℝ E)
    (h : ∀ i j, cvs μ (X i) (Y j) = 0) :
    IndepFun (listen X) (listen Y) μ := by
  refine HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun i => X i) (Y := fun j => Y j) ?_ ?_
  · exact IsGaussian.hasGaussianLaw_id.map_of_measurable
      ((listen X).prod (listen Y)) (by fun_prop)
  · intro i j
    rw [← cvs_eq,h]

private lemma scalar (X : I → StrongDual ℝ E) (Z : StrongDual ℝ E)
    (h : ∀ i, cvs μ (X i) Z = 0) :
    IndepFun (listen X) Z μ :=
  (independent μ X (fun _ : Unit => Z) (fun i _ => h i)).comp
    measurable_id (measurable_pi_apply ())

variable {μ} {X : I → StrongDual ℝ E} {Y Z : StrongDual ℝ E} {T N v β : ℝ}

private lemma compare
    (hc : ∀ s, avg μ s = 0)
    (hX : ∀ i, cvs μ (X i) Z = v)
    (hz : cvs μ Z Z = v)
    (hy : cvs μ Z Y = β)
    (hx : ∀ i, cvs μ (X i) Y = β)
    (hb : cvs μ Y Y = β)
    (hv : v ∈ Icc (1/2) 1) (hN : 10 ≤ N)
    (small : β ≤ 1/N^5)
    {H} (meas : MeasurableSet H)
    {y : ℝ} (good : |y - T*β| ≤ 1/N^5) :
    μ.real {x | listen X x ∈ H ∧ |Z x-v*T| ≤ N} * exp (T*y - T^2*β/2 - 1/N) ≤
      μ.real {x | (fun i => (X i - Y) x + y) ∈ H} := by
  let R := listen fun i => X i - Z
  have core : MeasurableSet {z | |z-v*T| ≤ N} :=
    measurableSet_le (by fun_prop) measurable_const
  let A := {p : (I → ℝ) × ℝ | (fun i => p.1 i + p.2) ∈ H}
  have ma : MeasurableSet A := meas.preimage (by fun_prop)
  let W := Z - Y
  have indep₁ : IndepFun R Z μ := scalar μ _ Z (fun i => by
    rw [map_sub,sub_apply,hX,hz,sub_self])
  have indep₂ : IndepFun R (fun x => W x + y) μ := by
    have h : IndepFun R W μ := scalar μ _ W (fun i => by
      simp [W,hX,hz,hx,hy])
    exact h.comp measurable_id (measurable_id.add_const y)
  obtain ⟨int₁,eq₁⟩ := iter μ indep₁ (by fun_prop) (by fun_prop)
    (ma.inter (core.preimage measurable_snd))
  obtain ⟨int₂,eq₂⟩ := iter μ indep₂ (by fun_prop) (by fun_prop) ma
  let B := A ∩ Prod.snd ⁻¹' {z | |z-v*T| ≤ N}
  have e₁ : {x | listen X x ∈ H ∧ |Z x-v*T| ≤ N} = {x | (R x,Z x) ∈ B} := by
    ext x
    change listen X x ∈ H ∧ _ ↔ (fun i => X i x - Z x + Z x) ∈ H ∧ _
    simp only [sub_add_cancel]; rfl
  have e₂ : {x | (fun i => (X i - Y) x + y) ∈ H} = {x | (R x,W x + y) ∈ A} := by
    ext x
    have : (fun i => (X i - Y) x + y) = fun i => R x i + (W x + y) := by
      funext i
      change X i x - Y x + y = X i x - Z x + (Z x - Y x + y)
      ring
    simp only [_root_.Set.mem_ofPred,this]
    rfl
  rw [e₁,e₂,eq₁,eq₂,← integral_mul_const]
  refine integral_mono (int₁.mul_const _) int₂ fun x => ?_
  have var : cvs μ W W = v - β := by
    have yy : cvs μ Y Z = β := (cvs_comm ..).trans hy
    simp [W,hz,hb,hy,yy]
  have mw : μ.map (fun x => W x + y) = gaussianReal y (v-β).toNNReal := by
    rw [← Function.comp_def (f := (· + y)), ← Measure.map_map (by fun_prop) (by fun_prop),
      map_normal,hc,var,gaussianReal_map_add_const,zero_add]
  have mz : μ.map Z = gaussianReal 0 v.toNNReal := by rw [map_normal,hc,hz]
  have mp : MeasurableSet (Prod.mk (R x) ⁻¹' A) := ma.preimage (by fun_prop)
  have h := minor hN hv (hb ▸ cvs_nonneg μ Y) small good mp
  rw [← mw,← mz,map_measureReal_apply (by fun_prop) (mp.inter core),
    map_measureReal_apply (by fun_prop) mp] at h
  exact h

/-- Conditionally on the probe packet U, the center packet X has
a law representable by changing only the scalar component: use a
Gaussian of reduced variance and mean Y in place of Z. On the tight
region its density relative to the unconditional scalar Gaussian
is at least the probe tilt likelihood times exp(-1/N). -/
lemma probe
    {U : J → StrongDual ℝ E} {j : J}
    (hc : ∀ s, avg μ s = 0)
    (hX : ∀ i, cvs μ (X i) Z = v)
    (hz : cvs μ Z Z = v)
    (read : U j = Y)
    (proj : ∀ k i, cvs μ (U k) (X i) = cvs μ (U k) Y)
    (hy : cvs μ Z Y = β)
    (hb : cvs μ Y Y = β)
    (hv : v ∈ Icc (1/2) 1) (hN : 10 ≤ N)
    {H} (mh : MeasurableSet H) {A} (ma : MeasurableSet A)
    (good : ∀ x, listen U x ∈ A → β ≤ 1/N^5 ∧ |Y x - T*β| ≤ 1/N^5) :
    μ.real {x | listen X x ∈ H ∧ |Z x-v*T| ≤ N} * exp (-(1/N)) *
      (shift μ (T • Y)).real (listen U ⁻¹' A) ≤
        μ.real ((listen X ⁻¹' H) ∩ (listen U ⁻¹' A)) := by
  have hx (i) : cvs μ (X i) Y = β := by
    have := proj j i
    rw [read,hb] at this
    exact (cvs_comm ..).trans this
  let D := listen fun i => X i - Y
  have ind : IndepFun (listen U) D μ :=
    independent μ _ _ (fun k i => by rw [map_sub,proj,sub_self])
  let B := {p : (J → ℝ) × (I → ℝ) | (fun i => p.2 i + p.1 j) ∈ H ∧ p.1 ∈ A}
  have mb : MeasurableSet B :=
    (mh.preimage (by fun_prop)).inter (ma.preimage measurable_fst)
  obtain ⟨int,eq⟩ := iter μ ind (by fun_prop) (by fun_prop) mb
  have e : (listen X ⁻¹' H) ∩ (listen U ⁻¹' A) = {x | (listen U x, D x) ∈ B} := by
    ext x
    change listen X x ∈ H ∧ _ ↔ (fun i => X i x - Y x + U j x) ∈ H ∧ _
    simp only [read,sub_add_cancel]; rfl
  have meas := ma.preimage (listen U).continuous.measurable
  rw [e,eq,real_shift _ _ meas,← integral_const_mul,← integral_indicator meas]
  refine integral_mono (((integrable_density μ _).const_mul _).indicator meas) int fun x => ?_
  by_cases ha : x ∈ listen U ⁻¹' A
  · rw [indicator_of_mem ha,mul_assoc,← exp_add]
    have f : -(1/N) + ((T • Y) x - cg μ (T • Y)) =
        T*Y x - T^2*β/2 - 1/N := by
      simp [cg,hc,hb]
      ring
    rw [f]
    obtain ⟨small,near⟩ := good x ha
    refine (compare hc hX hz hy hx hb hv hN small mh near).trans ?_
    refine measureReal_mono fun u hu => ⟨?_,ha⟩
    change (fun i => D u i + U j x) ∈ H
    rw [read]
    exact hu
  · rw [indicator_of_notMem ha]
    exact measureReal_nonneg

end Conditioning
end BSD.H.Restrict.Prob

end OAI.NumberTheory.BirchSwinnertonDyer
