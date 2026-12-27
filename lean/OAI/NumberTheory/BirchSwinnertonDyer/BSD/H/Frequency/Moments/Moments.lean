module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.CW.Uniqueness
import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t : ℝ}


/-!
Moment problem for hinge functions. A positive pricing relation contains
the graph of the hinge fees. Use Riesz extension and RMK on the punctured
Euclidean space to get a measure representation. Majorize tails by cheap
hinges. Thus uniqueness forces all other prices.
-/

namespace Moments

open scoped CompactlySupported

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma cone_functional (s : PointedCone ℝ (V × ℝ))
    (hs : ∀ r, (0,r) ∈ s → 0 ≤ r)
    (hd : ∀ v, ∃ r, (v,r) ∈ s) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ v r, (v,r) ∈ s → f v ≤ r := by
  let p := (LinearMap.snd ℝ V ℝ).toPMap ((⊥ : Submodule ℝ V).prod ⊤)
  have hn : ∀ x : p.domain, x.1 ∈ s → 0 ≤ p x := by
    rintro ⟨⟨v,r⟩,hv,_⟩ h
    have : v = 0 := hv
    subst v
    exact hs r h
  have hp : ∀ y, ∃ x : p.domain, x.1 + y ∈ s := by
    rintro ⟨v,r⟩
    obtain ⟨r',hr'⟩ := hd v
    exact ⟨⟨(0,r'-r),rfl,trivial⟩, by simpa⟩
  obtain ⟨f,hf,hm⟩ := riesz_extension s p hn hp
  refine ⟨-f.comp (LinearMap.inl ..), fun v r h => ?_⟩
  change -f (v,0) ≤ r
  have hr : f (0,r) = r := hf ⟨(0,r),rfl,trivial⟩
  have h' := hm _ h
  rw [show (v,r) = (v,0) + (0,r) by simp, map_add, hr] at h'
  linarith

end

def h (a : E) (b : ℝ) (x : E) := max (⟪x,a⟫ - b) 0

structure Good (μ : Measure E) (P : (E → ℝ) → ℝ → Prop) : Prop where
  sq : Integrable (fun x => ‖x‖^2) μ
  zero : P 0 0
  add {f g u v} : P f u → P g v → P (f+g) (u+v)
  smul {f u} (c : ℝ) : P f u → P (c • f) (c * u)
  hinge (a : E) {b : ℝ} : 0 < b → P (h a b) (∫ x, h a b x ∂μ)
  sound {f u} : P f u → 0 ≤ f → 0 ≤ u
  at_zero {f u} : P f u → f 0 = 0

variable {μ : Measure E} {P : (E → ℝ) → ℝ → Prop} (H : Good μ P)

namespace Good
include H

section
omit [FiniteDimensional ℝ E] [BorelSpace E]

lemma neg {f u} (hf : P f u) : P (-f) (-u) := by
  simpa using H.smul (-1) hf

lemma sum (s : Finset E) {b} (hb : 0 < b) :
    P (∑ a ∈ s, h a b) (∑ a ∈ s, ∫ x, h a b x ∂μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact H.add (H.hinge _ hb) ih

omit H
variable (E) in
abbrev X := ({0}ᶜ : Set E)

include H

lemma cover (g : C_c(↥(X E), ℝ)) : ∃ f u, P f u ∧ ∀ x, g x ≤ f x := by
  let S (a : E) := {x : X E | g x < ⟪x.1,a⟫ - 1}
  have hs : tsupport g ⊆ ⋃ a, S a := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨((g x+2) / ‖x.1‖^2) • x.1, ?_⟩
    have : x.1 ≠ 0 := x.2
    unfold S; rw [_root_.Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨s,hc⟩ := g.hasCompactSupport.elim_finite_subcover S
    (fun a => isOpen_lt g.continuous (by fun_prop)) hs
  refine ⟨_,_, H.sum s (by norm_num : (0:ℝ) < 1), fun x => ?_⟩
  rw [Finset.sum_apply]
  by_cases hx : x ∈ tsupport g
  · obtain ⟨a,ha,he⟩ := Set.mem_iUnion₂.mp (hc hx)
    apply le_trans _ (Finset.single_le_sum (fun _ _ => le_max_right ..) ha)
    exact le_max_of_le_left (le_of_lt he)
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact Finset.sum_nonneg fun _ _ => le_max_right ..

end

def Sandwich (ρ : Measure (X E)) (P : (E → ℝ) → ℝ → Prop) : Prop :=
  ∀ (g : C_c(↥(X E), ℝ)) {f u}, P f u → (∀ x, g x ≤ f x) → ∫ x, g x ∂ρ ≤ u

lemma exists_measure : ∃ ρ : Measure (X E), IsFiniteMeasureOnCompacts ρ ∧ Sandwich ρ P := by
  have : LocallyCompactSpace (X E) := isOpen_compl_singleton.locallyCompactSpace
  let s : PointedCone ℝ (C_c(↥(X E), ℝ) × ℝ) :=
    { carrier := {p | ∃ f, P f p.2 ∧ ∀ x, p.1 x ≤ f x}
      zero_mem' := ⟨_,H.zero, fun _ => le_rfl⟩
      add_mem' := by
        rintro _ _ ⟨_,hf,hf'⟩ ⟨_,hg,hg'⟩
        exact ⟨_,H.add hf hg, fun x => add_le_add (hf' x) (hg' x)⟩
      smul_mem' := by
        rintro ⟨c,hc⟩ _ ⟨_,hf,hf'⟩
        exact ⟨_, H.smul c hf, fun x => mul_le_mul_of_nonneg_left (hf' x) hc⟩ }
  have hs : ∀ r, (0,r) ∈ s → 0 ≤ r := by
    rintro r ⟨f,hf,hf'⟩
    refine H.sound hf (fun x => ?_)
    by_cases hx : x = 0
    · exact le_of_eq (by rw [hx,H.at_zero hf]; rfl)
    exact hf' ⟨x,hx⟩
  obtain ⟨p,hp⟩ := cone_functional s hs (fun v =>
    let ⟨f,u,hf,hf'⟩ := H.cover v
    ⟨u, f, hf, hf'⟩)
  have hm : Monotone p := by
    intro a b hab
    rw [← sub_nonpos, ← map_sub]
    exact hp _ _ ⟨_,H.zero, fun x => sub_nonpos.mpr (hab x)⟩
  refine ⟨RealRMK.rieszMeasure ⟨p,hm⟩, inferInstance, ?_⟩
  intro g f u hf h
  rw [RealRMK.integral_rieszMeasure]
  exact hp g u ⟨_,hf,h⟩

omit H in
lemma of_inc {Y : Type} [MeasurableSpace Y] {ρ : Measure Y}
    {g : ℕ → Y → ℝ} {f : Y → ℝ} {v : ℝ} (hf : Measurable f)
    (fn : 0 ≤ f) (gi : ∀ n, Integrable (g n) ρ) (gn : ∀ n, 0 ≤ g n)
    (gm : Monotone g) (gt : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (f y)))
    (hv : Tendsto (fun n => ∫ y, g n y ∂ρ) atTop (𝓝 v)) :
    Integrable f ρ ∧ ∫ y, f y ∂ρ = v := by
  have eq : (∫⁻ y, ENNReal.ofReal (f y) ∂ρ) = ENNReal.ofReal v := by
    refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (gi n).aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (gm h x))
      (.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp (gt x))) ?_
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hv).congr (fun n =>
      ofReal_integral_eq_lintegral_ofReal (gi n) (.of_forall (gn n)))
  have hi : Integrable f ρ := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fn)).mpr ?_⟩
    rw [eq]; exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fn)] at eq
  exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fn)
    (ge_of_tendsto' hv fun n => integral_nonneg (gn n))).mp eq⟩

omit H [MeasurableSpace E] [BorelSpace E] in
lemma dirs (C : ℝ) : ∃ s : Finset E, ∀ x ≠ 0, ∃ a ∈ s, C * ‖x‖ < ⟪x,a⟫ := by
  let U (a : E) := {x | C < ⟪x,a⟫}
  have hc : Metric.sphere (0:E) 1 ⊆ ⋃ a, U a := by
    intro x hx
    have h : ‖x‖ = 1 := by simpa using hx
    refine Set.mem_iUnion.mpr ⟨(C+1) • x, ?_⟩
    simp [U, real_inner_smul_right,h]
  obtain ⟨s,hs⟩ := (isCompact_sphere _ _).elim_finite_subcover U
    (fun _ => isOpen_lt continuous_const (by fun_prop)) hc
  refine ⟨s, fun x hx => ?_⟩
  have h : ‖x‖⁻¹ • x ∈ Metric.sphere (0:E) 1 := by simp [norm_smul,hx]
  obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp (hs h)
  refine ⟨a,ha, (lt_div_iff₀ (by positivity)).mp ?_⟩
  rwa [div_eq_inv_mul, ← real_inner_smul_left]

omit H [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma h_limit (a x : E) : Tendsto (fun n : ℕ => h a (n+1) x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ⟪x,a⟫)] with n hn
  exact (max_eq_right (by linarith)).symm

omit [FiniteDimensional ℝ E] in
lemma integral_limit (a : E) :
    Tendsto (fun n : ℕ => ∫ x, h a (n+1) x ∂μ) atTop (𝓝 0) := by
  rw [show (0:ℝ) = ∫ _ : E, 0 ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => by unfold h; fun_prop) (H.sq.mul_const (‖a‖^2)) (fun n => .of_forall fun x => ?_)
    (.of_forall (h_limit a))
  rw [Real.norm_eq_abs, h, abs_of_nonneg (le_max_right ..), ← mul_pow]
  exact max_le (by nlinarith [le_of_abs_le (abs_real_inner_le_norm x a),
                           sq_nonneg (‖x‖*‖a‖-1/2)]) (by positivity)

lemma capture {ρ : Measure (X E)} [IsFiniteMeasureOnCompacts ρ] (hs : Sandwich ρ P)
    {f : E → ℝ} {u} (hf : P f u)
    (fc : Continuous f) (fz : ∀ᶠ x in 𝓝 0, f x = 0) (fn : 0 ≤ f)
    {C : ℝ} (fb : ∀ x, f x ≤ C * ‖x‖) :
    Integrable f (ρ.map Subtype.val) ∧ ∫ x, f x ∂ρ.map Subtype.val = u := by
  obtain ⟨s,hd⟩ := dirs (E := E) (C+1)
  let B (n : ℕ) (x : E) := ∑ a ∈ s, h a (n+1) x
  have bn (n x) : 0 ≤ B n x := Finset.sum_nonneg fun _ _ => le_max_right ..
  let g (n : ℕ) : C_c(↥(X E), ℝ) :=
    { toFun := fun x => max (f x - B n x) 0
      continuous_toFun := by unfold B h; fun_prop
      hasCompactSupport' := by
        obtain ⟨r,hr,hz⟩ := Metric.eventually_nhds_iff.mp fz
        let D := Metric.closedBall (0:E) (n+1) \ Metric.ball 0 r
        have hD : D ⊆ Set.range (@Subtype.val E (· ∈ X E)) := by
          simp only [Subtype.range_val]
          rintro x ⟨_,hx⟩ (he : x = 0)
          exact hx (by simpa [he] using hr)
        have hc : IsCompact ((Subtype.val : X E → E) ⁻¹' D) := by
          rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset hD]
          exact (isCompact_closedBall ..).diff Metric.isOpen_ball
        refine HasCompactSupport.of_support_subset_isCompact hc ?_
        intro x hx
        have hpos : B n x < f x :=
          not_le.mp fun h => hx (max_eq_right (sub_nonpos.mpr h))
        constructor
        · rw [Metric.mem_closedBall, dist_zero_right]
          obtain ⟨a,ha,ha'⟩ := hd x x.2
          have : h a (n+1) x ≤ B n x :=
            Finset.single_le_sum (fun a _ => show 0 ≤ h a (n+1) x.val from le_max_right ..) ha
          have := (le_max_left ..).trans this
          linarith [fb x]
        · intro hx
          rw [hz hx] at hpos
          exact (bn n x).not_gt hpos }
  rw [integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine of_inc (g := fun n x => g n x) (by fun_prop) (fun x => fn x)
    (fun n => (g n).integrable) (fun _ _ => le_max_right ..) ?_ ?_ ?_
  · intro m n hmn x
    change max (_ - B m _) 0 ≤ max (_ - B n _) 0
    unfold B h
    gcongr
  · intro x
    have hB : Tendsto (fun n => B n x) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum s (fun a _ => h_limit a x)
    simpa only [sub_zero, max_eq_left (show 0 ≤ f x from fn x)]
      using! (hB.const_sub (f x)).max (tendsto_const_nhds (x := 0))
  · let L (n : ℕ) := ∑ a ∈ s, ∫ x, h a (n+1) x ∂μ
    have hL : Tendsto L atTop (𝓝 0) := by
      simpa using tendsto_finsetSum s (fun a _ => H.integral_limit a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => u - L n)
      (by simpa using hL.const_sub u) tendsto_const_nhds (fun n => ?_)
      (fun n => hs _ hf fun x => max_le (sub_le_self _ (bn ..)) (fn x))
    have hb : P (B n) (L n) := by
      simpa [B,L, ← Finset.sum_apply] using H.sum s (by positivity : (0:ℝ) < n+1)
    rw [← neg_le_neg_iff, ← integral_neg]
    simpa [sub_eq_add_neg, add_comm] using hs (-g n) (H.add hb (H.neg hf))
      (fun x => by
        change -(max (f x - B n x) 0) ≤ B n x + -f x
        linarith [le_max_left (f x - B n x) 0])

lemma price [SFinite μ] (hμ : μ.restrict {0}ᶜ = μ)
    {f : E → ℝ} {u} (hf : P f u)
    (fc : Continuous f) (fz : ∀ᶠ x in 𝓝 0, f x = 0) (fn : 0 ≤ f)
    {C : ℝ} (fb : ∀ x, f x ≤ C * ‖x‖) :
    Integrable f μ ∧ ∫ x, f x ∂μ = u := by
  obtain ⟨ρ,_,hs⟩ := H.exists_measure
  suffices μ = ρ.map Subtype.val by rw [this]; exact H.capture hs hf fc fz fn fb
  have : LocallyCompactSpace (X E) := isOpen_compl_singleton.locallyCompactSpace
  have hρ : (ρ.map Subtype.val).restrict {0}ᶜ = ρ.map Subtype.val := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (mem_ae_map_iff (by fun_prop) (measurableSet_singleton 0).compl).mpr
    filter_upwards with x; exact x.2
  rw [← hμ, ← hρ]
  refine CW.restrict_ne_zero (CW.same_of_hinge H.sq ?_)
  intro a b hb
  rw [eq_comm]
  refine H.capture (C := ‖a‖) hs (H.hinge a hb) (by fun_prop) ?_
    (fun _ => le_max_right ..) ?_
  · have hc : Continuous fun x => ⟪x,a⟫ := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show ⟪0,a⟫ < b by simpa using hb))] with x hx
    exact max_eq_right (sub_nonpos.mpr hx.le)
  intro x
  rw [mul_comm]
  exact max_le (le_trans (sub_le_self _ hb.le)
    (le_of_abs_le (abs_real_inner_le_norm ..))) (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Moments.Good
