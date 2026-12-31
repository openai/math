module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic.Tail
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open scoped ENNReal NNReal RealInnerProductSpace

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Geometry

section Normalization

variable {X : Type} [PseudoMetricSpace X]
  {E : Type} [NormedAddCommGroup E]

def br (x : E) : ℝ := √(1 + ‖x‖ ^ 2)

lemma br_sq (x : E) : br x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

private lemma br_one (x : E) : 1 ≤ br x :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

lemma br_pos (x : E) : 0 < br x := zero_lt_one.trans_le (br_one x)

lemma norm_le_br (x : E) : ‖x‖ ≤ br x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

private lemma uc_br : UniformContinuous (@br E _) := by
  apply LipschitzWith.uniformContinuous (K := 1)
  refine LipschitzWith.of_le_add_mul _ fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_comm, dist_eq_norm]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (br_pos y).le (norm_nonneg _), ?_⟩
  calc
    1 + ‖x‖ ^ 2 ≤ 1 + (‖y‖ + ‖y - x‖) ^ 2 :=
      add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub y x) _) _
    _ ≤ _ := by
      rw [add_sq, add_sq, br_sq, ← add_assoc, ← add_assoc]
      exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_le_br y) zero_le_two) (norm_nonneg _)) _) _

variable [NormedSpace ℝ E]

private lemma bounded {r : ℝ} (hr : 0 < r) {u : E} (hu : ‖u‖ ≤ r) : ‖r⁻¹ • u‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_one₀ hr]
  exact hu

private lemma uc_normalize {r : X → ℝ} {u : X → E}
    (hr : UniformContinuous r) (hu : UniformContinuous u)
    (h : ∀ x, 1 ≤ r x) (hb : ∀ x, ‖u x‖ ≤ r x) :
    UniformContinuous fun x => (r x)⁻¹ • u x := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have hur := hu.prodMk hr
  obtain ⟨δ, hδ, hxy⟩ := Metric.uniformContinuous_iff.mp hur _ (half_pos hε)
  refine ⟨δ, hδ, fun {x y} hlt => ?_⟩
  have hd := hxy hlt
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_comm, dist_eq_norm] at hd
  have hp z := zero_lt_one.trans_le (h z)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (h x)) ?_
  nth_rw 1 [← Real.norm_of_nonneg (hp x).le]
  rw [← norm_smul]
  calc
    _ = ‖u x - u y + (r y - r x) • ((r y)⁻¹ • u y)‖ :=
      congrArg norm (by vector [hp x, hp y])
    _ ≤ ‖u x - u y‖ + ‖r y - r x‖ := (norm_add_le ..).trans (add_le_add_right
      ((norm_smul ..).le.trans (mul_le_of_le_one_right (norm_nonneg _) (bounded (hp y) (hb y)))) _)
    _ < ε := (add_lt_add hd.1 hd.2).trans_eq (add_halves ε)

end Normalization

section CompactSpeed

/-- Continuous weight `1/(1+w)`. -/
def weight (w : ℝ≥0∞) : ℝ := (1 + w)⁻¹.toReal

private lemma finite_weight (w : ℝ≥0∞) : (1 + w)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le (self_le_add_right _ _)))

lemma continuous_weight : Continuous weight := by
  have h : Continuous (fun w : ℝ≥0∞ => (1 + w)⁻¹) :=
    continuous_inv.comp (continuous_id.const_add 1)
  unfold weight
  refine continuous_iff_continuousAt.mpr fun w => ?_
  exact ContinuousAt.comp (g := ENNReal.toReal) (f := fun u : ℝ≥0∞ => (1 + u)⁻¹)
    (ENNReal.continuousAt_toReal (finite_weight w)) h.continuousAt

lemma weight_top : weight ∞ = 0 := by
  rw [weight, add_top, ENNReal.inv_top, ENNReal.toReal_zero]

lemma weight_eq {w : ℝ≥0∞} (hw : w ≠ ∞) : weight w = (1 + w.toReal)⁻¹ := by
  rw [weight, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hw, ENNReal.toReal_one]

lemma weight_ratio {k r : ℝ} (hk : 0 ≤ k) (hr : 0 < r) :
    weight (ENNReal.ofReal (k / r)) = (r + k)⁻¹ * r := by
  rw [weight_eq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (div_nonneg hk hr.le)]
  vector [hr]

private lemma unweight (w : ℝ≥0∞) : (ENNReal.ofReal (weight w))⁻¹ - 1 = w := by
  rw [weight, ENNReal.ofReal_toReal (finite_weight w), inv_inv,
    ENNReal.add_sub_cancel_left ENNReal.one_ne_top]

end CompactSpeed

-- Keep the compatible uniformity local; we need it on the compact product below.
local instance : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1

private lemma uc_ratio {X : Type} [PseudoMetricSpace X] {r k : X → ℝ}
    (hr : UniformContinuous r) (hk : UniformContinuous k)
    (h : ∀ x, 1 ≤ r x) (hk' : ∀ x, 0 ≤ k x) :
    UniformContinuous fun x => ENNReal.ofReal (k x / r x) := by
  have hb x := le_add_of_nonneg_right (a := r x) (hk' x)
  have hp x := zero_lt_one.trans_le (h x)
  let w (x : X) := ENNReal.ofReal (k x / r x)
  have hw : UniformContinuous fun x => weight (w x) := by
    simp only [w, weight_ratio (hk' _) (hp _)]
    exact uc_normalize (hr.add hk) hr (fun x => (h x).trans (hb x)) fun x =>
      (Real.norm_of_nonneg (hp x).le).trans_le (hb x)
  have mem x : weight (w x) ∈ Icc (0 : ℝ) 1 := by
    rw [weight_eq ENNReal.ofReal_ne_top]
    have h₁ : 1 ≤ 1 + (w x).toReal := le_add_of_nonneg_right ENNReal.toReal_nonneg
    exact ⟨inv_nonneg.mpr (zero_le_one.trans h₁), inv_le_one_of_one_le₀ h₁⟩
  have hinv : Continuous fun c : Icc (0 : ℝ) 1 => (ENNReal.ofReal c)⁻¹ - 1 :=
    (ENNReal.continuous_sub_right 1).comp (continuous_inv.comp
      (ENNReal.continuous_ofReal.comp continuous_subtype_val))
  change UniformContinuous w
  rw [show w = fun x => (ENNReal.ofReal (weight (w x)))⁻¹ - 1 from
    funext fun x => (unweight _).symm]
  have hy := (CompactSpace.uniformContinuous_of_continuous hinv).comp (hw.subtype_mk mem)
  exact hy

abbrev Ball (E : Type) [NormedAddCommGroup E] := ↥(Metric.closedBall (0 : E) 1)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dir (x : E) : Ball E := ⟨(br x)⁻¹ • x, by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact bounded (br_pos x) (norm_le_br x)⟩

private lemma uc_dir : UniformContinuous (@dir E _ _) :=
  (uc_normalize uc_br uniformContinuous_id br_one norm_le_br).subtype_mk _

variable [FiniteDimensional ℝ E] (S : System E) (scale : S.I → ℝ)

/-- Least attractive separation. For physical separations, `scale` converts the
normalized pair maps back to position differences. Our result works with any scales. -/
def dPlus (x : E) : ℝ≥0∞ :=
  ⨅ i : {i // 0 < (S.pair i).c}, ENNReal.ofReal ‖scale i • (S.pair i).Q x‖

private lemma uc_min (ι : Type) [Fintype ι] :
    UniformContinuous fun f : ι → ℝ≥0∞ => ⨅ i, f i := by
  simp only [← Finset.inf_univ_eq_iInf]
  exact CompactSpace.uniformContinuous_of_continuous
    (Continuous.finset_inf_apply (f := fun i (f : ι → ℝ≥0∞) => f i) fun i _ => continuous_apply _)

private lemma uc_dPlus : UniformContinuous (dPlus S scale) := by
  classical
  refine (uc_min _).comp (uniformContinuous_pi.mpr fun i => ?_)
  simpa only [div_one, Function.comp_apply, Pi.smul_apply] using
    uc_ratio (r := fun _ => 1) uniformContinuous_const
      (uniformContinuous_norm.comp ((S.pair i).Q.uniformContinuous.const_smul (scale i)))
      (fun _ => le_rfl) (fun _ => norm_nonneg _)

/-- Ambient compact product for the §5 lifted law. -/
def Sky (E : Type) [NormedAddCommGroup E] := K E × Ball E × Ball E × ℝ≥0∞ × ℝ≥0∞

namespace Sky

instance : UniformSpace (Sky E) := by unfold Sky; infer_instance
instance : MeasurableSpace (Sky E) := borel _
instance : BorelSpace (Sky E) := ⟨rfl⟩
instance : T2Space (Sky E) :=
  (inferInstance : T2Space (K E × Ball E × Ball E × ℝ≥0∞ × ℝ≥0∞))
instance : CompactSpace (Sky E) :=
  (inferInstance : CompactSpace (K E × Ball E × Ball E × ℝ≥0∞ × ℝ≥0∞))
instance : SecondCountableTopology (Sky E) :=
  (inferInstance : SecondCountableTopology (K E × Ball E × Ball E × ℝ≥0∞ × ℝ≥0∞))

def base (y : Sky E) : K E := y.1
def ω (y : Sky E) : E := y.2.1
def η (y : Sky E) : E := y.2.2.1
def w (y : Sky E) : ℝ≥0∞ := y.2.2.2.1
def d (y : Sky E) : ℝ≥0∞ := y.2.2.2.2

lemma continuous_base : Continuous (base (E := E)) := continuous_fst

lemma continuous_ω : Continuous (ω (E := E)) :=
  continuous_subtype_val.comp continuous_snd.fst

lemma continuous_η : Continuous (η (E := E)) :=
  continuous_subtype_val.comp continuous_snd.snd.fst

lemma continuous_w : Continuous (w (E := E)) := continuous_snd.snd.snd.fst

lemma continuous_d : Continuous (d (E := E)) := continuous_snd.snd.snd.snd

end Sky

/-- Along a phase-space point, record the compactified point, two directions,
speed-to-radius ratio and least attractive separation. -/
def lift (z : E × E) : Sky E :=
  (K.emb z, dir z.1, dir z.2, ENNReal.ofReal (‖z.2‖ / br z.1), dPlus S scale z.1)

lemma uc_lift : UniformContinuous (lift S scale) := by
  have hK : UniformContinuous (K.emb (E := E)) := K.uniformContinuous_emb
  have hw : UniformContinuous fun z : E × E => ENNReal.ofReal (‖z.2‖ / br z.1) :=
    uc_ratio (uc_br.comp uniformContinuous_fst)
      (uniformContinuous_norm.comp uniformContinuous_snd)
      (fun _ => br_one _) (fun _ => norm_nonneg _)
  exact hK.prodMk ((uc_dir.comp uniformContinuous_fst).prodMk
    ((uc_dir.comp uniformContinuous_snd).prodMk
      (hw.prodMk ((uc_dPlus ..).comp uniformContinuous_fst))))

/-- Restriction above joint infinity. -/
def escaped (Λ : ProbabilityMeasure (Sky E)) : Measure (Sky E) :=
  Λ.toMeasure.restrict {y | y.base = K.star}

section Limits

variable {S scale} {ι : Type} {l : Filter ι} {z : ι → E × E} {y : Sky E}

/-- One radial limit at joint infinity. -/
structure Radial (l : Filter ι) (x : ι → E) (u : E) : Prop where
  norm : Tendsto (fun i => ‖x i‖) l atTop
  dir : Tendsto (fun i => (br (x i))⁻¹ • x i) l (𝓝 u)

private lemma norm_of_infty {x : ι → E}
    (h : Tendsto (OnePoint.some ∘ x) l (𝓝 OnePoint.infty)) :
    Tendsto (fun i => ‖x i‖) l atTop := by
  refine tendsto_norm_cocompact_atTop.comp ?_
  rwa [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]

lemma radial (h : Tendsto (lift S scale ∘ z) l (𝓝 y)) (hy : y.base = K.star) :
    Radial l (fun i => (z i).1) y.ω ∧ Radial l (fun i => (z i).2) y.η := by
  have hb := (Sky.continuous_base.tendsto _).comp h
  rw [hy] at hb
  have hω := (Sky.continuous_ω.tendsto _).comp h
  have hη := (Sky.continuous_η.tendsto _).comp h
  exact ⟨⟨norm_of_infty hb.fst_nhds, hω⟩, ⟨norm_of_infty hb.snd_nhds, hη⟩⟩

namespace Radial

omit [FiniteDimensional ℝ E]

variable {x : ι → E} {u : E}

lemma radius (hx : Radial l x u) : Tendsto (fun i => br (x i)) l atTop :=
  tendsto_atTop_mono (fun _ => norm_le_br _) hx.norm

lemma inv_radius (hx : Radial l x u) : Tendsto (fun i => (br (x i))⁻¹) l (𝓝 0) :=
  tendsto_inv_atTop_zero.comp hx.radius

lemma unit [l.NeBot] (hx : Radial l x u) : ‖u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := (hx.dir.norm.pow 2).add (hx.inv_radius.pow 2)
  rw [zero_pow two_ne_zero, add_zero] at h
  refine tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds (.of_forall fun i => ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (br_pos _).le)]
  vector [br_sq (x i), br_pos (x i)]

lemma versor [l.NeBot] (hx : Radial l x u) :
    Tendsto (fun i => ‖x i‖⁻¹ • x i) l (𝓝 u) := by
  have h := (hx.dir.norm.inv₀ (hx.unit.trans_ne one_ne_zero)).smul hx.dir
  rw [hx.unit, inv_one, one_smul] at h
  refine h.congr fun i => ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (br_pos _).le)]
  vector [br_pos (x i)]

lemma diverges {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hx : Radial l x u) {Q : E →L[ℝ] F} (hne : Q u ≠ 0) :
    Tendsto (fun i => ‖Q (x i)‖) l atTop := by
  have h := ((Q.continuous.tendsto _).comp hx.dir).norm.pos_mul_atTop
    (norm_pos_iff.mpr hne) hx.radius
  refine h.congr fun i => ?_
  rw [Function.comp_apply, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (br_pos _).le)]
  vector [br_pos (x i)]

lemma zero_of_bounded [l.NeBot] (hx : Radial l x u) {Q : E →L[ℝ] E} {C : ℝ}
    (hb : ∀ᶠ i in l, ‖Q (x i)‖ ≤ C) : Q u = 0 := by
  by_contra hn
  exact (hb.and ((hx.diverges hn).eventually (eventually_gt_atTop C))).exists.elim
    fun _ hi => hi.2.not_ge hi.1

end Radial

end Limits

section Laws

variable [MeasurableSpace E] [BorelSpace E]

def liftLaw (ν : ProbabilityMeasure (E × E)) : ProbabilityMeasure (Sky E) :=
  ν.map (lift S scale)

variable {S scale} {ι : Type} {l : Filter ι} {Λ : ProbabilityMeasure (Sky E)}

/-- Any limiting lifted law is carried by the graph closure. -/
lemma carried [l.NeBot] {ν : ι → ProbabilityMeasure (E × E)}
    (hΛ : Tendsto (fun i => liftLaw S scale (ν i)) l (𝓝 Λ)) :
    ∀ᵐ y ∂Λ.toMeasure, y ∈ closure (range (lift S scale)) := by
  let U := (closure (range (lift S scale)))ᶜ
  have ho : IsOpen U := isClosed_closure.isOpen_compl
  have hempty : (lift S scale) ⁻¹' U = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z hz => hz (subset_closure (mem_range_self _))
  refine ae_iff.mpr (nonpos_iff_eq_zero.mp ?_)
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΛ ho).trans ?_
  simp only [liftLaw, ProbabilityMeasure.map_apply' _
    (uc_lift S scale).continuous.measurable.aemeasurable ho.measurableSet,
    hempty, measure_empty, liminf_const, le_refl]

/-- A neighborhood of positive escaped mass must see finite points with both radius
and speed arbitrarily large — uniformly positive probability. -/
private lemma persists {ν : ι → ProbabilityMeasure (E × E)}
    (hΛ : Tendsto (fun i => liftLaw S scale (ν i)) l (𝓝 Λ))
    {y : Sky E} (hy : y ∈ (escaped Λ).support) {U : Set (Sky E)}
    (ho : IsOpen U) (hU : y ∈ U) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ R : ℝ, ∀ᶠ i in l,
      ε < ν i {z | R < ‖z.1‖ ∧ R < ‖z.2‖ ∧ lift S scale z ∈ U} := by
  obtain ⟨ε, hε, hp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    ((Measure.mem_support_iff_forall y).mp hy U (ho.mem_nhds hU))
  rw [escaped, Measure.restrict_apply ho.measurableSet] at hp
  refine ⟨ε, ENNReal.coe_pos.mp hε, fun R => ?_⟩

  let B := Metric.closedBall (0 : E) R
  let V := (OnePoint.some '' B)ᶜ
  let W := U ∩ Sky.base ⁻¹' (V ×ˢ V)
  have hv : IsOpen V := OnePoint.isOpen_compl_image_coe.mpr
    ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  have hw : IsOpen W := ho.inter ((hv.prod hv).preimage Sky.continuous_base)
  have hm : (ε : ℝ≥0∞) < Λ.toMeasure W := by
    refine hp.trans_le (measure_mono ?_)
    rintro z ⟨hz, (he : z.base = K.star)⟩
    refine ⟨hz, ?_⟩
    rw [mem_preimage, he]
    exact ⟨OnePoint.infty_notMem_image_coe, OnePoint.infty_notMem_image_coe⟩

  refine (eventually_lt_of_lt_liminf (hm.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hΛ hw))).mono fun i hi => ?_
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe,
    liftLaw, ProbabilityMeasure.map_apply _ (uc_lift S scale).continuous.measurable.aemeasurable
      hw.measurableSet] at hi
  have far {x : E} (hx : OnePoint.some x ∈ V) : R < ‖x‖ :=
    lt_of_not_ge fun hn => hx ⟨x, Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le hn), rfl⟩
  exact hi.trans_le ((ν i).apply_mono fun z hz => ⟨far hz.2.1, far hz.2.2, hz.1⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma angular_lt {A : E →L[ℝ] E} {δ : ℝ} (hδ : 0 < δ) {x p : E}
    (hz : δ < |⟪A ((br x)⁻¹ • x), (br p)⁻¹ • p⟫|) :
    δ * ‖x‖ * ‖p‖ < |⟪A x, p⟫| := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (br_pos x)), abs_of_pos (inv_pos.mpr (br_pos p)),
    lt_inv_mul_iff₀ (br_pos _), lt_inv_mul_iff₀ (br_pos _)] at hz
  rw [mul_comm _ ‖p‖, mul_comm _ ‖x‖]
  exact lt_of_le_of_lt (mul_le_mul (norm_le_br p)
    (mul_le_mul_of_nonneg_right (norm_le_br x) hδ.le)
    (mul_nonneg (norm_nonneg _) hδ.le) (br_pos _).le) hz

/-- Consequences at joint infinity of the pair and angular-momentum estimates. -/
lemma tails [l.NeBot] {h τ : ι → ℝ} {ψ : ι → State E}
    (bounds : Kinetic.GeometryBounds S l h ψ)
    (hΛ : Tendsto (fun i => liftLaw S scale
      (husimi (h i) (S.evolve (h i) (τ i) (ψ i)))) l (𝓝 Λ)) :
    ∀ᵐ y ∂escaped Λ, y.d = 0 ∧ ∀ A, Kinetic.Rotational S A → ⟪A y.ω, y.η⟫ = 0 := by
  refine mem_of_superset Measure.support_mem_ae fun y hy => ⟨?_, ?_⟩
  · by_contra hn
    obtain ⟨δ, hδ, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hn)
    obtain ⟨ε, hε, hp⟩ := persists hΛ hy
      (isOpen_Ioi.preimage Sky.continuous_d) hd
    obtain ⟨C, hC⟩ := Finite.exists_le fun i => ‖scale i‖
    have hpos : 0 < max 1 C := lt_max_of_lt_left zero_lt_one
    obtain ⟨R, hR⟩ := bounds.pair hε (div_pos (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hδ)) hpos)
    obtain ⟨i, hi, hi'⟩ := ((hp R).and hR).exists
    refine hi.not_ge (le_trans (ProbabilityMeasure.apply_mono _ ?_) (hi' (τ i)).le)
    refine fun z hz => ⟨hz.2.1, fun j hj => (div_lt_iff₀' hpos).mpr ?_⟩
    have ht : (δ : ℝ≥0∞) < dPlus S scale z.1 := hz.2.2
    have hj' : (δ : ℝ) < ‖scale j • (S.pair j).Q z.1‖ :=
      ENNReal.coe_lt_ofReal.mp (ht.trans_le (iInf_le _ (⟨j, hj⟩ : {j // 0 < (S.pair j).c})))
    rw [norm_smul] at hj'
    exact hj'.trans_le (mul_le_mul_of_nonneg_right ((hC j).trans (le_max_right ..)) (norm_nonneg _))
  · intro A hA
    by_contra hn
    obtain ⟨δ, hδ, hlt⟩ := exists_between (abs_pos.mpr hn)
    have ho : IsOpen {z : Sky E | δ < |⟪A z.ω, z.η⟫|} :=
      isOpen_lt continuous_const ((A.continuous.comp Sky.continuous_ω).inner Sky.continuous_η).abs
    obtain ⟨ε, hε, hp⟩ := persists hΛ hy ho hlt
    obtain ⟨R, hR⟩ := bounds.angular hA hε hδ
    obtain ⟨i, hi, hi'⟩ := ((hp R).and hR).exists
    refine hi.not_ge (le_trans (ProbabilityMeasure.apply_mono _ ?_) (hi' (τ i)).le)
    exact fun z hz => ⟨hz.1, hz.2.1, angular_lt hδ hz.2.2⟩

end Laws

end OAI.MathematicalPhysics.NewtonianGravity.Five.Geometry
