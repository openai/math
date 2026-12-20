module

public import OAI.NumberTheory.BSD.C07.Trial.Reading
public import OAI.NumberTheory.BSD.C07.Trial.Prob.Average

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

open HeckeWeil.AR
open scoped Quaternion

variable {B : Box} {L : Type*} [RankLat L] {C : Ctx B L} (O : Meter C)

section Coefficients

def S (z : ℝ × ℝ) := Real.sqrt (Real.exp z.1)
def W (d : Dial) (e : ℝ) (z : ℝ × ℝ) := d.D e z.1 z.2
def K (d : Dial) (e : ℝ) (z : ℝ × ℝ) := S z * W d e z
def A (d : Dial) (e : ℝ) (z : ℝ × ℝ) := d.A e z.1 z.2

lemma cS : Continuous S := continuous_fst.rexp.sqrt

lemma sq_S (z : ℝ × ℝ) : S z ^ 2 = Real.exp z.1 :=
  Real.sq_sqrt (Real.exp_pos _).le

variable (d : Dial) (e : ℝ)

lemma cW : Continuous (W d e) :=
  ((continuous_const.sub (continuous_const.mul continuous_snd)).max continuous_const).div
    continuous_fst.rexp fun _ ↦ Real.exp_ne_zero _

lemma cK : Continuous (K d e) := cS.mul (cW _ _)

lemma cA : Continuous (A d e) :=
  (((cW d e).mul continuous_const).mul (continuous_const.add
    (continuous_fst.rexp.mul continuous_const))).div_const _

/-- Strict positivity on deep trials. -/
lemma pos_W {z : ℝ × ℝ} (h : d.Good B e) (dp : d.ell * B.h < e)
    (hz : z.2 ≤ B.h) : 0 < W d e z :=
  div_pos ((sub_pos.mpr ((mul_le_mul_of_nonneg_left hz
    (B.band.upper_pos.le.trans h.slope)).trans_lt dp)).trans_le (le_max_left _ _))
    (Real.exp_pos _)

lemma rv_base : BRV O.D.mass O.base :=
  ⟨O.measurable_base.stronglyMeasurable,
    Icc B.band.lo B.band.hi ×ˢ Icc 0 B.h, isCompact_Icc.prod isCompact_Icc,
    O.ae_base.mono fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩⟩

end Coefficients

lemma cont_mul {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ f z * g z) := hf.mul hg

section Box

lemma int_box {b} (hb : b ≤ B) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p in O.base ⁻¹' b.Ioc, f (O.base p) ∂O.D.mass = total L / B.m * ∫ z, f z ∂b.vol := by
  rw [← setIntegral_map b.measurableSet_Ioc_box hf.aestronglyMeasurable O.measurable_base.aemeasurable,
    O.law, Measure.restrict_smul, Box.vol_restrict hb, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (total_nonneg _) B.m_pos.le)]

/-- Equality of subbox integrals promotes to equality on continuous tests. -/
lemma promote {X Y : O.D.Ω → ℝ} (hx : BRV O.D.mass X) (hy : BRV O.D.mass Y)
    (he : ∀ b ≤ B, ∫ p in O.base ⁻¹' b.Ioc, X p ∂O.D.mass = ∫ p in O.base ⁻¹' b.Ioc, Y p ∂O.D.mass)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p, f (O.base p) * X p ∂O.D.mass = ∫ p, f (O.base p) * Y p ∂O.D.mass := by
  let m p := min (X p) (Y p)
  have hm : BRV O.D.mass m := (hx.prod hy).map (continuous_fst.min continuous_snd)
  let law (Z : O.D.Ω → ℝ) :=
    (O.D.mass.withDensity fun p ↦ ENNReal.ofReal (Z p - m p)).map O.base
  have hs (Z) : ∀ᵐ z ∂law Z, z ∈ B.Ioc :=
    (ae_map_iff O.measurable_base.aemeasurable B.measurableSet_Ioc_box).mpr
      ((withDensity_absolutelyContinuous _ _).ae_le O.ae_base)
  have ha {Z} (hz : BRV O.D.mass Z) (hn : m ≤ Z) {s} (hs : MeasurableSet s) :
      law Z s = ENNReal.ofReal ((∫ p in O.base ⁻¹' s, Z p ∂O.D.mass) -
        ∫ p in O.base ⁻¹' s, m p ∂O.D.mass) := by
    unfold law
    rw [Measure.map_apply O.measurable_base hs,
      withDensity_apply _ (hs.preimage O.measurable_base),
      ← integral_sub hz.int.integrableOn hm.int.integrableOn,
      ofReal_integral_eq_lintegral_ofReal (hz.sub hm).int.integrableOn
        (.of_forall fun p ↦ sub_nonneg.mpr (hn p))]
  have hmx : m ≤ X := fun _ ↦ min_le_left _ _
  have hmy : m ≤ Y := fun _ ↦ min_le_right _ _
  have eq : law X = law Y := by
    have : IsFiniteMeasure (law X) := ⟨by
      rw [ha hx hmx MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
    refine Box.measure_ext (hs _) (hs _) fun b hb ↦ ?_
    rw [ha hx hmx b.measurableSet_Ioc_box, ha hy hmy b.measurableSet_Ioc_box, he b hb]
  have hr := (rv_base O).map hf
  have hi {Z} (hz : BRV O.D.mass Z) (hn : m ≤ Z) :
      (∫ p, f (O.base p) * Z p ∂O.D.mass) - (∫ p, f (O.base p) * m p ∂O.D.mass) =
        ∫ z, f z ∂law Z := by
    unfold law
    rw [integral_map O.measurable_base.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (hz.sub hm).meas.measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_sub (hr.mul hz).int (hr.mul hm).int]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [← mul_sub, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hn p)), mul_comm]
  exact sub_left_inj.mp (by rw [hi hx hmx, hi hy hmy, eq])

end Box

variable (i : C.I) (e : ℝ) (q : Fin 4)

lemma bound_I (k : Sig) (p) : ‖O.I i e k p‖ ≤ 1 :=
  (norm_indicator_le_norm_self (1 : O.D.Ω → ℝ) _).trans (norm_one (α := ℝ)).le

lemma rv_I (k : Sig) : BRV O.D.mass (O.I i e k) :=
  BRV.of_bound (O.measurable_I i e k).stronglyMeasurable
    ⟨1, .of_forall (bound_I O i e k)⟩

/-- Common two-label statistic. -/
def stat (f : Bool → ℝ) (r : ℝ) (p : O.D.Ω) : ℝ :=
  (∑ σ, f σ * O.I i e (q, σ) p) / r

variable (f : Bool → ℝ) (r : ℝ)

lemma rv_stat : BRV O.D.mass (stat O i e q f r) :=
  (BRV.sum (fun σ ↦ (BRV.const (f σ)).mul (rv_I O i e (q, σ))) _).div_const r

lemma bound_stat (p) : ‖stat O i e q f r p‖ ≤ (∑ σ, ‖f σ‖) / ‖r‖ := by
  rw [stat, norm_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
    (norm_nonneg _)
  intro σ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bound_I O i e _ p)

/-- Matrix coefficient against a second statistic by integration against each label. -/
lemma int_stat_mul (s) {X} (hX : BRV O.D.mass X) :
    ∫ p in s, stat O i e q f r p * X p ∂O.D.mass =
    (∑ σ, f σ * ∫ p in s ∩ O.D.truth (C.hit i e (q, σ)), X p ∂O.D.mass) / r := by
  simp_rw [stat, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
  rw [integral_div, integral_finsetSum]
  · have hi (t : Set O.D.Ω) (p) : t.indicator 1 p * X p = t.indicator X p := by
      by_cases hp : p ∈ t <;> simp [hp]
    simp_rw [integral_const_mul, Meter.I, hi, setIntegral_indicator (O.D.truth_meas _)]
  · exact fun σ _ ↦ ((BRV.const (f σ)).mul ((rv_I O i e _).mul hX)).int.integrableOn

lemma int_stat (h : (C.dial i).Good B e) {x : L} {s} (hs : O.D.Represents x s) :
    ∫ p in s, stat O i e q f r p ∂O.D.mass =
      (∑ σ, f σ * len (x ⊓ C.hit i e (q, σ))) / r := by
  have mass (k) := (hs.inf (O.D.represents_truth (O.hit_mem h k))).len_eq
  simpa only [mul_one, setIntegral_one_eq_measureReal, mass] using
    int_stat_mul O i e q f r s (BRV.const 1)

/-- The same formula with simultaneous labels on two trials. -/
lemma int_stat_pair (j) (e') (r') (h : (C.dial i).Good B e) (h' : (C.dial j).Good B e')
    {x : L} {s} (hs : O.D.Represents x s) :
    ∫ p in s, stat O i e q f r p * stat O j e' q f r' p ∂O.D.mass =
      (∑ σ, ∑ σ', f σ * f σ' * len (x ⊓ (C.hit i e (q, σ) ⊓ C.hit j e' (q, σ')))) /
        (r * r') := by
  rw [int_stat_mul O i e q f r s (rv_stat ..)]
  have step (σ) := int_stat O j e' q f r' h'
    (hs.inf (O.D.represents_truth (O.hit_mem h (q, σ))))
  simp_rw [step, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, mul_assoc, inf_assoc]
  rw [div_div, mul_comm r']

section Unsigned

lemma J_eq : O.J i e q = stat O i e q (fun _ ↦ 1) 2 := by
  funext p
  simp only [Meter.J, stat, one_mul]

lemma rv_J : BRV O.D.mass (O.J i e q) := J_eq O i e q ▸ rv_stat ..

lemma bound_J (p) : ‖O.J i e q p‖ ≤ 1 := by
  rw [J_eq]
  exact (bound_stat ..).trans (by norm_num)

lemma test_J (h : (C.dial i).Good B e) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ p, g (O.base p) * O.J i e q p ∂O.D.mass =
      ∫ p, g (O.base p) * A (C.dial i) e (O.base p) ∂O.D.mass := by
  refine promote O (rv_J ..) ((rv_base O).map (cA _ _)) ?_ hg
  intro b hb
  rw [int_box O hb (cA _ _), J_eq, int_stat _ _ _ _ _ _ h (O.rep_base hb)]
  simp_rw [one_mul]
  unfold A
  rw [O.ok.J₁ h hb q]
  ring

lemma moment_J {j} (hne : i ≠ j) (h : (C.dial i).Good B e) (h' : (C.dial j).Good B e) :
    ∫ p, O.J i e q p * O.J j e q p ∂O.D.mass =
      ∫ p, A (C.dial i) e (O.base p) * A (C.dial j) e (O.base p) ∂O.D.mass := by
  rw [← Measure.restrict_eq_self_of_ae_mem
    (s := O.base ⁻¹' B.Ioc) O.ae_base]
  rw [int_box O le_rfl (cont_mul (cA (C.dial i) e) (cA (C.dial j) e)),
    J_eq, J_eq, int_stat_pair _ _ _ _ _ _ _ _ _ h h' (O.rep_base le_rfl)]
  simp_rw [one_mul]
  unfold A
  rw [(O.ok.pair hne h h' le_rfl).J]
  ring

end Unsigned

section Signed

def coeff (p : O.D.Ω) := stat O i e q sign (4 * (C.dial i).b) p

lemma V_eq (p) : O.V i e p = ∑ q, coeff O i e q p • qb q := rfl

lemma rv_coeff : BRV O.D.mass (coeff O i e q) := rv_stat ..

lemma rv_V : BRV O.D.mass (O.V i e) :=
  BRV.sum (fun q ↦ (rv_coeff O i e q).smul (BRV.const (qb q))) Finset.univ

lemma coord_V (p) : ⟪qb q, O.V i e p⟫ = coeff O i e q p := by
  rw [V_eq, inner_sum]
  simp [real_inner_smul_right, qb.inner_eq_ite]

def boundV (d : Dial) := ∑ _q : Fin 4, (∑ σ, ‖sign σ‖) / ‖4 * d.b‖

lemma bound_V (p) : ‖O.V i e p‖ ≤ boundV (C.dial i) := by
  rw [V_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_smul, qb.norm_eq_one, mul_one]
  exact bound_stat ..

/-- Turn the contrast rank formula into integration against V. -/
lemma int_V (h : (C.dial i).Good B e) {x : L} {s} (hs : O.D.Represents x s) :
    ∫ p in s, O.V i e p ∂O.D.mass =
      ∑ q, ((∑ σ, sign σ * len (x ⊓ C.hit i e (q, σ))) / (4 * (C.dial i).b)) • qb q := by
  simp_rw [V_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_smul_const]
    exact congrArg (· • qb q) (int_stat O i e q sign _ h hs)
  · exact fun q _ ↦ ((rv_coeff O i e q).smul (BRV.const (qb q))).int.integrableOn

lemma int_V_pair {j} {e'} (hne : i ≠ j) (h : (C.dial i).Good B e)
    (h' : (C.dial j).Good B e') {b} (hb : b ≤ B) :
    ∫ p in O.base ⁻¹' b.Ioc, ⟪O.V i e p, O.V j e' p⟫ ∂O.D.mass =
      (total L / B.m) * ∫ z, K (C.dial i) e z * K (C.dial j) e' z ∂b.vol := by
  have pair (p) : ⟪O.V i e p, O.V j e' p⟫ =
      ∑ q, coeff O i e q p * coeff O j e' q p := by
    rw [V_eq, sum_inner]
    simp_rw [real_inner_smul_left, coord_V]
  simp_rw [pair]
  rw [integral_finsetSum _ (fun q _ ↦ ((rv_coeff O i e q).mul
    (rv_coeff O j e' q)).int.integrableOn)]
  have ic (q) := int_stat_pair O i e q sign (4 * (C.dial i).b) j e'
    (4 * (C.dial j).b) h h' (O.rep_base hb)
  simp_rw [coeff, ic, ← Finset.sum_div]
  rw [(O.ok.pair hne h h' hb).V]
  have kk (z) : K (C.dial i) e z * K (C.dial j) e' z =
      Real.exp z.1 * (C.dial i).D e z.1 z.2 * (C.dial j).D e' z.1 z.2 := by
    rw [← sq_S]
    unfold K W
    ring
  have hb₁ := (C.dial i).b_pos
  have hb₂ := (C.dial j).b_pos
  simp_rw [kk]
  rw [div_eq_iff (by positivity)]
  ring

lemma test_V {j} {e'} (hne : i ≠ j) (h : (C.dial i).Good B e)
    (h' : (C.dial j).Good B e') {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ p, g (O.base p) * ⟪O.V i e p, O.V j e' p⟫ ∂O.D.mass =
      ∫ p, g (O.base p) * (K (C.dial i) e (O.base p) * K (C.dial j) e' (O.base p)) ∂O.D.mass := by
  have c := cont_mul (cK (C.dial i) e) (cK (C.dial j) e')
  refine promote O ((rv_V ..).inner (rv_V ..)) ((rv_base O).map c) ?_ hg
  intro b hb
  rw [int_V_pair O i e hne h h' hb, int_box O hb c]

lemma I_eq (σ : Bool) (p) :
    O.I i e (q, σ) p = O.J i e q p + (sign σ * (2 * (C.dial i).b)) * ⟪qb q, O.V i e p⟫ := by
  have hb := (C.dial i).b_pos
  rw [coord_V]
  unfold coeff stat Meter.J
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases σ <;> rw [sign_true, sign_false] <;> field_simp <;> ring

end Signed

variable {d : Dial} {e : ℝ}

omit [RankLat L] in
lemma goodBatch {w : ℕ → C.I} (wd : ∀ n, C.dial (w n) = d) (h : d.Good B e) (n) :
    (C.dial (w n)).Good B e := (wd n).symm ▸ h

lemma avg_J {w : ℕ → C.I} (hw : Function.Injective w)
    (wd : ∀ n, C.dial (w n) = d) (h : d.Good B e) :
    TendstoInMeasure O.D.mass (av (fun n ↦ O.J (w n) e q)) atTop
      (fun p ↦ A d e (O.base p)) := by
  have wg := goodBatch wd h
  refine Batch.tendsto ?_ ((rv_base O).map (cA d e)) rfl ?_
  · refine ⟨fun _ ↦ rv_J .., ⟨1, .of_forall fun _ _ ↦ bound_J ..⟩, ?_⟩
    intro n m hne
    simp_rw [Real.inner_apply]
    rw [moment_J O _ e q (hw.ne hne) (wg n) (wg m), wd, wd]
  · intro n
    simp_rw [Real.inner_apply]
    rw [test_J O _ e q (wg n) (cA ..), wd]

lemma batch_V {w : ℕ → C.I} (hw : Function.Injective w)
    (wd : ∀ n, C.dial (w n) = d) (h : d.Good B e) :
    Batch O.D.mass (fun n ↦ O.V (w n) e)
      (∫ p, K d e (O.base p) * K d e (O.base p) ∂O.D.mass) := by
  refine ⟨fun _ ↦ rv_V .., ⟨boundV d, .of_forall fun p n ↦ ?_⟩, ?_⟩
  · rw [← wd n]; exact bound_V ..
  · intro n m hne
    simpa only [wd, one_mul] using test_V O _ e (hw.ne hne) (goodBatch wd h n)
      (goodBatch wd h m) (continuous_const (y := (1 : ℝ)))

structure Moments (γ : O.D.Ω → ℍ) : Prop where
  rv : BRV O.D.mass γ
  self {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ p, g (O.base p) * ⟪γ p, γ p⟫ ∂O.D.mass = ∫ p, g (O.base p) ∂O.D.mass
  pair (i : C.I) (e : ℝ) (h : (C.dial i).Good B e) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ p, g (O.base p) * ⟪γ p, O.V i e p⟫ ∂O.D.mass =
      ∫ p, g (O.base p) * K (C.dial i) e (O.base p) ∂O.D.mass

lemma exists_moments {w : ℕ → C.I} (hw : Function.Injective w)
    (wd : ∀ n, C.dial (w n) = d) (h : d.Good B e) (dp : d.ell * B.h < e) :
    ∃ γ, Moments O γ := by
  obtain ⟨η, hη, _, lim⟩ := (batch_V O hw wd h).limit
  -- Continuous inverse on the box.
  let trunc (z : ℝ × ℝ) := (z.1, min z.2 B.h)
  let R z := (K d e (trunc z))⁻¹
  have kp (z) : K d e (trunc z) ≠ 0 :=
    (mul_pos (Real.sqrt_pos.mpr (Real.exp_pos _)) (pos_W _ _ h dp (min_le_right _ _))).ne'
  have cR : Continuous R :=
    ((cK _ _).comp (continuous_fst.prodMk (continuous_snd.min continuous_const))).inv₀ kp
  have rk (z) (hz : z ∈ B.Ioc) : R z * K d e z = 1 := by
    have eq : trunc z = z := Prod.ext rfl (min_eq_left hz.2.2)
    simpa only [R, eq] using inv_mul_cancel₀ (kp z)
  let γ p := R (O.base p) • η p
  have rv := ((rv_base O).map cR).smul hη
  -- One pass lemma for both identities; factor 1/K on the test variable.
  have pass (X : O.D.Ω → ℍ) (hx : BRV O.D.mass X) (k : ℝ × ℝ → ℝ)
      (hoff : ∀ f : ℝ × ℝ → ℝ, Continuous f → ∀ᶠ n in atTop,
        ∫ p, f (O.base p) * ⟪X p, O.V (w n) e p⟫ ∂O.D.mass =
          ∫ p, f (O.base p) * (k (O.base p) * K d e (O.base p)) ∂O.D.mass)
      {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
      ∫ p, g (O.base p) * ⟪γ p, X p⟫ ∂O.D.mass =
        ∫ p, g (O.base p) * k (O.base p) ∂O.D.mass := by
    have eq (p) : g (O.base p) * ⟪γ p, X p⟫ =
        ⟪(g (O.base p) * R (O.base p)) • X p, η p⟫ := by
      rw [real_inner_comm]
      unfold γ
      rw [real_inner_smul_right, real_inner_smul_left, mul_assoc]
    simp_rw [eq]
    refine lim (((rv_base O).map (cont_mul hg cR)).smul hx) ?_
    simp_rw [real_inner_smul_left]
    filter_upwards [hoff _ (cont_mul hg cR)] with n hn
    rw [hn]
    refine integral_congr_ae (O.ae_base.mono fun p hp ↦ ?_)
    dsimp only
    rw [mul_mul_mul_comm, rk _ hp, mul_one]
  have pair (j e') (hj : (C.dial j).Good B e') {g : ℝ × ℝ → ℝ} (hg : Continuous g) :=
    pass (O.V j e') (rv_V ..) (K (C.dial j) e') (by
      intro f hf
      rw [← Nat.cofinite_eq_atTop]
      filter_upwards [hw.tendsto_cofinite.eventually (eventually_cofinite_ne j)] with n hn
      rw [test_V O _ _ hn.symm hj (goodBatch wd h n) hf, wd]) hg
  refine ⟨γ, rv, ?_, pair⟩
  intro g hg
  simpa only [mul_one] using pass γ rv (fun _ ↦ 1) (fun _ hf ↦ .of_forall fun n ↦ by
    rw [pair _ _ (goodBatch wd h n) hf, wd]
    simp_rw [one_mul]) hg

namespace Moments

variable {O} {γ : O.D.Ω → ℍ} (M : Moments O γ)

include M

lemma residual {i : C.I} (h : (C.dial i).Good B e) :
    ∫ p, O.loss i e (Real.sqrt (O.nu p) • γ p) p ∂O.D.mass = 0 := by
  have c := cont_mul cS (cK (C.dial i) e)
  have sr := (rv_base O).map c
  have vr := ((rv_base O).map cS).mul (M.rv.inner (rv_V O i e))
  have eq (p) : O.loss i e (Real.sqrt (O.nu p) • γ p) p =
      S (O.base p) * K (C.dial i) e (O.base p) +
      S (O.base p) * K (C.dial i) e (O.base p) * ⟪γ p, γ p⟫ -
      2 * (S (O.base p) * ⟪γ p, O.V i e p⟫) := by
    rw [Meter.loss, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, show Real.sqrt (O.nu p) = S (O.base p) from rfl,
      show O.nu p = _ from (sq_S (O.base p)).symm,
      show O.weight _ _ p = W (C.dial i) e (O.base p) from rfl, K]
    ring
  have sr' := sr.mul (M.rv.inner M.rv)
  simp_rw [eq]
  rw [integral_sub (sr.add sr').int ((BRV.const 2).mul vr).int,
    integral_add sr.int sr'.int, integral_const_mul, M.self c, M.pair i e h cS]
  ring

lemma avg_V {w : ℕ → C.I} (hw : Function.Injective w)
    (wd : ∀ n, C.dial (w n) = d) (h : d.Good B e) :
    TendstoInMeasure O.D.mass (av (fun n ↦ O.V (w n) e)) atTop
      (fun p ↦ K d e (O.base p) • γ p) := by
  refine (batch_V O hw wd h).tendsto (((rv_base O).map (cK d e)).smul M.rv) ?_ ?_
  · simp_rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact M.self (cont_mul (cK ..) (cK ..))
  · intro n
    simp_rw [real_inner_smul_left]
    rw [M.pair _ _ (goodBatch wd h n) (cK ..), wd]

lemma rates (h : d.Good B e) (k : Sig) (w : ℕ → C.I) (hw : Function.Injective w)
    (wd : ∀ n, C.dial (w n) = d) :
    TendstoInMeasure O.D.mass (av (fun n ↦ O.I (w n) e k)) atTop
      (fun p ↦ d.rate e k (O.t p) (O.u p) (γ p)) := by
  rcases k with ⟨q, σ⟩
  refine (exists_seq_tendstoInMeasure_atTop_iff ?_).mpr ?_
  · intro n
    unfold av avg
    exact ((measurable_const (a := (n : ℝ)⁻¹)).smul (Finset.measurable_fun_sum _ fun _ _ ↦
      O.measurable_I _ _ _)).aestronglyMeasurable
  intro φ hφ
  obtain ⟨ψ, hψ, hj, hv⟩ := joint_subseq ((avg_J O q hw wd h).comp hφ.tendsto_atTop)
    ((M.avg_V hw wd h).comp hφ.tendsto_atTop)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hj, hv] with p hj hv
  have rate : d.rate e (q, σ) (O.t p) (O.u p) (γ p) =
      A d e (O.base p) + sign σ * (2 * d.b) * ⟪qb q, K d e (O.base p) • γ p⟫ := by
    simp only [Dial.rate, A, K, S, W, Meter.base, real_inner_smul_right]
    ring
  rw [rate]
  refine (hj.add (tendsto_const_nhds.mul (tendsto_const_nhds.inner hv))).congr fun i ↦ ?_
  simp only [Function.comp_apply, av, inner_avg]
  simp only [avg, I_eq, wd, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]
  ring

end Moments

/-- One deep dial is enough; nothing requires that the same Cesàro subsequence
work on all trials. -/
lemma exists_reading_of_deep (O : Meter C) (hd : d.Rational) (h : d.Good B e)
    (dp : d.ell * B.h < e) : Nonempty (Reading C) := by
  have hw : Function.Injective (fun n ↦ C.batch (index d hd n)) :=
    fun _ _ heq ↦ congrArg Prod.snd (O.ok.batch_inj heq)
  obtain ⟨γ, M⟩ := exists_moments O hw (O.ok.dial_index hd) h dp
  exact ⟨O, γ, M.rv.meas.measurable, M.rv.bound, M.residual, M.rates⟩

end OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof
