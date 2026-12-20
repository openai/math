module
public import OAI.NumberTheory.BSD.C02.Rot.Capacity.Interface
public import OAI.NumberTheory.RankCircuits.GWidth

/-!
# Gaussian constants for the cube

We need:
* the width of the vertex set
* the marginal increase from adding a point opposite a corner, in
  the large-radius limit on the cube

With our bit-unit convention the width has a factor √(2π). We
write μ for √(2π) times the mean absolute value of a standard
Gaussian and avoid computing it via ratios.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Capacity

open Filter Topology ProbabilityTheory MeasureTheory RankCircuits
open scoped RealInnerProductSpace

variable {I : Type}

section width
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev τ := Real.sqrt (2 * Real.pi)

lemma τ_pos : 0 < τ := by unfold τ; positivity

public def gw (x : I → E) : ℝ :=
  τ * ∫ g, ⨆ i, ⟪x i, g⟫ ∂(stdGaussian E)

omit [BorelSpace E] in
public lemma gw_eq [Nonempty I] [DecidableEq E] [Fintype I] (x : I → E) :
    gw x = gwidth (Finset.univ.image x) := by
  unfold gw gwidth
  congr 1
  refine integral_congr_ae (.of_forall fun g => ?_)
  have : Nonempty ↥(Finset.univ.image x) := (Finset.univ_nonempty.image x).to_subtype
  apply eq_of_forall_ge_iff
  intro
  simp [ciSup_le_iff (Set.finite_range _).bddAbove, Subtype.forall]

public lemma gw_sub [Finite I] (U : Submodule ℝ E) (x : I → U) :
    gw x = gw (fun i => (x i : E)) := by
  have h : (stdGaussian E).map U.orthogonalProjectionOnto = stdGaussian U := by
    apply Measure.ext_of_charFun
    ext1 t
    have e : charFun (stdGaussian E) (t:E) = charFun (stdGaussian U) t := by
      rw [charFun_stdGaussian, charFun_stdGaussian]
      rfl
    rw [← e, charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  unfold gw
  rw [← h, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

end width

abbrev γ := gaussianReal 0 1

lemma int_abs : Integrable (fun x => |x|) γ :=
  ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs

public def μ : ℝ := τ * ∫ x, |x| ∂γ

public lemma μ_pos : 0 < μ := by
  have : Measure.IsOpenPosMeasure γ :=
    (gaussianReal_absolutelyContinuous' _ one_ne_zero).isOpenPosMeasure
  refine mul_pos τ_pos ?_
  exact integral_pos_of_integrable_nonneg_nonzero (by fun_prop) int_abs abs_nonneg
    (x := 1) (by simp)

abbrev law (J : Type) [Fintype J] := Measure.pi (fun _ : J => γ)

lemma gw_integral [Finite I] {J : Type} [Fintype J] (x : I → EuclideanSpace ℝ J) :
    gw x = τ * ∫ g, ⨆ i, ⟪x i, WithLp.toLp 2 g⟫ ∂(law J) := by
  rw [gw, ← map_pi_eq_stdGaussian,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]

variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Cube vertex on the unit sphere if n > 0. -/
public def corner (i : Bits n) : Space n :=
  .toLp 2 (fun j => sign (i j) / Real.sqrt n)

public lemma norm_corner (hn : 0 < n) (i : Bits n) : ‖corner i‖ = 1 := by
  apply sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp
  have hs (b) : sign b ^ 2 = 1 := by cases b <;> simp [sign]
  simp [EuclideanSpace.norm_sq_eq, corner, div_pow, hs, hn.ne']

lemma sign_le (b) (t : ℝ) : sign b * t ≤ |t| := by
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  · exact neg_le_abs _
  · exact le_abs_self _

lemma sign_abs (t : ℝ) : sign (decide (0 ≤ t)) * t = |t| := by
  by_cases h : 0 ≤ t
  · simp [h, sign, abs_of_nonneg h]
  · simp [h, sign, abs_of_neg (not_le.mp h)]

lemma inner_corner (i : Bits n) (g : Space n) :
    ⟪corner i, g⟫ = (∑ j, sign (i j) * g j) / Real.sqrt n := by
  simp [PiLp.inner_apply, corner, Finset.sum_div, mul_comm, div_mul_eq_mul_div]

lemma top_corner (g : Space n) :
    (⨆ i, ⟪corner i, g⟫) = (∑ j, |g j|) / Real.sqrt n := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    rw [inner_corner]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => sign_le ..)
      (Real.sqrt_nonneg _)
  · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove
      (fun j => decide (0 ≤ g j)))
    rw [inner_corner]
    simp [sign_abs]

lemma coord_integral {J : Type} [Fintype J] (j : J) :
    (∫ g, |g j| ∂(law J)) = ∫ t, |t| ∂γ := by
  rw [← (measurePreserving_eval (fun _ => γ) j).map_eq,
    integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]


lemma coord_int {J : Type} [Fintype J] (j : J) :
    Integrable (fun g => |g j|) (law J) :=
  (measurePreserving_eval (fun _ => γ) j).integrable_comp_of_integrable int_abs

public lemma gw_corner (hn : 0 < n) :
    gw (corner (n := n)) = μ * Real.sqrt n := by
  rw [gw_integral]
  simp_rw [top_corner]
  change τ * (∫ g, (∑ j, |g j|) / Real.sqrt n ∂(law (Fin n))) = _
  rw [integral_div, integral_finsetSum _ (fun j _ => coord_int j)]
  simp_rw [coord_integral]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  rw [Real.sq_sqrt hn'.le, mul_comm]


-- Integral over an orthant via sign markers.
def marker (b : Bool) (x : ℝ) : ℝ := if 0 ≤ sign b * x then 1 else 0

lemma int_mask {f : ℝ → ℝ} (hf : Integrable f γ) (b) :
    Integrable (fun x => marker b x * f x) γ := by
  have g := hf.indicator (measurableSet_le measurable_const
    (measurable_const.mul measurable_id') : MeasurableSet {x : ℝ | 0 ≤ sign b * x})
  exact g.congr (.of_forall fun x => by simp [Set.indicator, marker, ite_mul])

lemma integral_mask {f : ℝ → ℝ} (hf : Integrable f γ)
    (even : ∀ x, f (-x) = f x) (b) :
    (∫ x, marker b x * f x ∂γ) = (1/2) * ∫ x, f x ∂γ := by
  let neg : ℝ → ℝ := (- ·)
  let g (x) := marker b x * f x
  have hg : Integrable g γ := int_mask hf b
  have p : MeasurePreserving neg γ γ :=
    ⟨measurable_neg, by simp [neg, γ, gaussianReal_map_neg]⟩
  suffices (∫ x, g x ∂γ) + (∫ x, g x ∂γ) = ∫ x, f x ∂γ from by rw [← this]; dsimp [g]; ring
  have hm : (∫ x, g (neg x) ∂γ) = ∫ x, g x ∂γ := by
    rw [← integral_map p.measurable.aemeasurable
      (show AEStronglyMeasurable g (γ.map neg) from p.map_eq.symm ▸ hg.1),
      p.map_eq]
  nth_rw 2 [← hm]
  rw [← integral_add hg (show Integrable (fun x => g (neg x)) γ from
    p.integrable_comp_of_integrable hg)]
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ x ∂γ, x ≠ 0 := by simp [ae_iff]
  refine integral_congr_ae (h.mono ?_)
  intro x hx
  have hs : sign b * x ≠ 0 := mul_ne_zero (by cases b <;> simp [sign]) hx
  rcases lt_or_gt_of_ne hs with e|e <;> simp [g, marker, neg, even, e.le, not_le.mpr e]

public abbrev Ax (n : ℕ) := Option (Fin n)
public abbrev Room (n : ℕ) := EuclideanSpace ℝ (Ax n)

def wedge (i : Bits n) (g : Ax n → ℝ) : ℝ :=
  ∏ j, marker (i j) (g (some j))

lemma wedge_eq (i : Bits n) (g : Ax n → ℝ) :
    wedge i g = if ∀ j, 0 ≤ sign (i j) * g (some j) then 1 else 0 := by
  split
  next h => simp [wedge, marker, h]
  next h =>
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

lemma integral_wedge (i : Bits n) (a : Ax n) :
    (∫ g, wedge i g * |g a| ∂(law (Ax n))) =
      (1/2)^n * ∫ x, |x| ∂γ := by
  let f (j : Ax n) (x : ℝ) := if a = j then |x| else 1
  have hf (j) : Integrable (f j) γ := by
    by_cases h : a = j
    · simp only [f, h, ite_true]; exact int_abs
    · simp only [f, h, ite_false]; exact integrable_const _
  have ev (j x) : f j (-x) = f j x := by simp [f]
  have prod (g : Ax n → ℝ) : (∏ j, f j (g j)) = |g a| := by simp [f]
  have tot : (∏ j, ∫ x, f j x ∂γ) = ∫ x, |x| ∂γ := by
    rw [← integral_fintype_prod_eq_prod]
    simp_rw [prod]
    exact coord_integral a
  let m := Option.elim' (fun _ => (1:ℝ)) (fun j => marker (i j))
  let F (j) (x) := m j x * f j x
  have hF (g) : wedge i g * |g a| = ∏ j, F j (g j) := by
    simp only [F, Finset.prod_mul_distrib, prod, Fintype.prod_option]
    simp [wedge, m]
  simp_rw [hF]
  rw [show law (Ax n) = Measure.pi (fun _ => γ) from rfl, integral_fintype_prod_eq_prod,
    ← tot, Fintype.prod_option, Fintype.prod_option]
  simp only [F, m, Option.elim'_none, Option.elim'_some, one_mul]
  simp_rw [integral_mask (hf _) (ev _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_left_comm]

@[expose] public def pair (x : Space n) (a : ℝ) : Room n :=
  .toLp 2 (Option.elim' a x.ofLp)

@[expose] public def floorMap (n : ℕ) : Space n →ₗ[ℝ] Room n where
  toFun x := pair x 0
  map_add' x y := by ext (_|j); exact (zero_add _).symm; rfl
  map_smul' c x := by ext (_|j); exact (mul_zero _).symm; rfl

/-- Add a point to a tuple. -/
public abbrev plus {X : Type} (x : X) (y : I → X) : Option I → X :=
  Option.elim' x y

/-- Tangent directions for the second zoom. -/
@[expose] public def base (i : Bits n) (v : Room n) (c R : ℝ) : Option (Bits n) → Room n :=
  plus 0 fun j => R • floorMap n (corner j - corner i) + c • v

/-- Gaussian marginal width. -/
@[expose] public def bump (i : Bits n) (v : Room n) (c R : ℝ) :=
  gw (plus (-v) (base i v c R)) - gw (base i v c R)

section peak

abbrev dot (x : Room n) (g : Ax n → ℝ) := ⟪x, WithLp.toLp 2 g⟫

lemma dot_eq (x : Room n) (g) :
    dot x g = ∑ a, x a * g a := by
  simp [dot, PiLp.inner_apply, mul_comm]

def peak (x : I → Room n) (g : Ax n → ℝ) : ℝ :=
  ⨆ i, dot (x i) g

lemma dot_int (x : Room n) : Integrable (dot x) (law (Ax n)) := by
  rw [show dot x = _ from funext (dot_eq x)]
  exact integrable_finsetSum _ (fun a _ =>
    ((coord_int a).mono' (f := fun g => g a) (measurable_pi_apply a).aestronglyMeasurable
      (.of_forall fun _ => le_rfl)).const_mul _)

variable [Fintype I] [Nonempty I] (x : I → Room n) (g : Ax n → ℝ)

lemma peak_le (a : ℝ) : peak x g ≤ a ↔ ∀ i, dot (x i) g ≤ a :=
  ciSup_le_iff (Set.finite_range _).bddAbove

lemma peak_plus (z : Room n) : peak (plus z x) g = max (dot z g) (peak x g) := by
  apply eq_of_forall_ge_iff
  intro
  simp [peak_le, Option.forall, plus]

lemma peak_int : Integrable (peak x) (law (Ax n)) := by
  have bd : Integrable (fun g => ∑ i, |dot (x i) g|) (law (Ax n)) :=
    integrable_finsetSum _ (fun i _ => (dot_int _).abs)
  refine bd.mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun g => ?_)
  · unfold peak dot
    fun_prop
  · obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => dot (x i) g)
    rw [Real.norm_eq_abs, peak, ← e]
    exact Finset.single_le_sum (f := fun i => |dot (x i) g|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)

end peak

section bound

variable (i : Bits n) (v : Room n)

def envelope (g : Ax n → ℝ) : ℝ :=
  ∑ a, |v a| * (wedge i g * |g a|)

lemma wedge_int (a) :
    Integrable (fun g => wedge i g * |g a|) (law (Ax n)) := by
  let A := {g : Ax n → ℝ | ∀ j, 0 ≤ sign (i j) * g (some j)}
  have h : MeasurableSet A := by
    rw [show A = ⋂ j, {g | 0 ≤ sign (i j) * g (some j)} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const (measurable_const.mul (measurable_pi_apply _))
  exact ((coord_int a).indicator h).congr (.of_forall fun _ =>
    by simp [wedge_eq, Set.indicator, A, ite_mul])

lemma envelope_int : Integrable (envelope i v) (law (Ax n)) :=
  integrable_finsetSum _ (fun a _ => (wedge_int i a).const_mul _)

public def target := τ * ∫ g, envelope i v g ∂(law (Ax n))

@[expose] public def rate (n : ℕ) := μ * Real.sqrt (n+1) / (2^n)

public lemma target_le : target i v ≤ rate n * ‖v‖ := by
  unfold target envelope
  rw [integral_finsetSum _ (fun a _ => (wedge_int i a).const_mul (|v a|))]
  simp_rw [integral_const_mul, integral_wedge]
  rw [← Finset.sum_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => 1) (fun a => |v a|)
  have h : ∑ a, |v a| ≤ Real.sqrt (n+1) * ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
    simpa [Ax, EuclideanSpace.norm_sq_eq] using h

  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (mul_nonneg (by positivity)
      (integral_nonneg (fun _ => abs_nonneg _)))) τ_pos.le).trans ?_
  apply le_of_eq
  unfold rate μ
  rw [one_div, inv_pow]
  ring

lemma envelope_nonneg (g) : 0 ≤ envelope i v g := by
  have hw : 0 ≤ wedge i g := by rw [wedge_eq]; split <;> simp
  unfold envelope
  positivity


variable (c : ℝ)

def gap (R : ℝ) (g : Ax n → ℝ) :=
  peak (plus (-v) (base i v c R)) g - peak (base i v c R) g

lemma gap_int (R) : Integrable (gap i v c R) (law (Ax n)) :=
  (peak_int _).sub (peak_int _)

lemma bump_eq (R) : bump i v c R = τ * ∫ g, gap i v c R g ∂(law (Ax n)) := by
  unfold bump gap
  rw [gw_integral, gw_integral, integral_sub (peak_int _) (peak_int _), mul_sub]
  rfl

lemma gap_le (R) (g) : gap i v c R g ≤ |dot v g| := by
  have p := (peak_le (base i v c R) g _).mp le_rfl none
  have p0 : 0 ≤ peak (base i v c R) g := by
    change dot 0 g ≤ _ at p
    rwa [dot, inner_zero_left] at p
  rw [gap, peak_plus, sub_le_iff_le_add]
  refine max_le ?_ (le_add_of_nonneg_left (abs_nonneg _))
  rw [dot, inner_neg_left]
  exact (neg_le_abs _).trans (le_add_of_nonneg_right p0)

lemma dot_floor (x : Space n) (g) :
    dot (floorMap n x) g = ⟪x, WithLp.toLp 2 (fun a => g (some a))⟫ := by
  rw [dot_eq, PiLp.inner_apply, Fintype.sum_option]
  rw [show floorMap n x none = 0 from rfl, zero_mul, zero_add]
  simp [floorMap, pair, mul_comm]

lemma exists_better (hn : 0 < n) (g) (h : wedge i g ≠ 1) :
    ∃ j, 0 < dot (floorMap n (corner j - corner i)) g := by
  rw [wedge_eq] at h
  split at h
  · exact (h rfl).elim
  next d =>
    obtain ⟨a, ha⟩ := not_forall.mp d
    refine ⟨fun b => decide (0 ≤ g (some b)), ?_⟩
    rw [dot_floor, inner_sub_left, sub_pos, inner_corner, inner_corner]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    change (∑ b, sign (i b) * g (some b)) <
      ∑ b, sign (decide (0 ≤ g (some b))) * g (some b)
    simp_rw [sign_abs]
    exact Finset.sum_lt_sum (fun _ _ => sign_le ..)
      ⟨a, Finset.mem_univ _, (not_le.mp ha).trans_le (abs_nonneg _)⟩

lemma gap_eventually (hn : 0 < n) (g) :
    ∀ᶠ R in atTop, gap i v c R g ≤ envelope i v g := by
  by_cases h : wedge i g = 1
  · refine Eventually.of_forall fun R => (gap_le ..).trans ?_
    simp only [envelope, h, one_mul, ← abs_mul, dot_eq]
    exact Finset.abs_sum_le_sum_abs ..
  · obtain ⟨j, hj⟩ := exists_better i hn g h
    let d := floorMap n (corner j - corner i)
    refine (eventually_ge_atTop ((dot (-v) g - dot (c • v) g) / dot d g)).mono ?_
    intro R hR
    have bd : dot (-v) g ≤ peak (base i v c R) g := by
      refine le_trans ?_ ((peak_le _ _ _).mp le_rfl (some j))
      change _ ≤ dot (R • d + c • v) g
      rw [dot, dot, inner_add_left, real_inner_smul_left]
      exact sub_le_iff_le_add.mp ((div_le_iff₀ hj).mp hR)
    rw [gap, peak_plus, max_eq_right bd, sub_self]
    exact envelope_nonneg ..

/-- An upper bound tending to a limit ≤ rate(n) × ‖v‖. -/
public def major (R : ℝ) :=
  τ * ∫ g, max (envelope i v g) (gap i v c R g) ∂(law (Ax n))

public lemma bump_le_major (R) : bump i v c R ≤ major i v c R := by
  rw [bump_eq]
  exact mul_le_mul_of_nonneg_left (integral_mono (gap_int ..)
    ((envelope_int ..).sup (gap_int ..)) (fun _ => le_max_right ..)) τ_pos.le

public lemma major_tendsto (hn : 0 < n) : Tendsto (major i v c) atTop (𝓝 (target i v)) := by
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun g => max (envelope i v g) |dot v g|)
    (.of_forall fun _ => ((envelope_int ..).sup (gap_int ..)).1)
    (.of_forall fun R => .of_forall fun g => ?_)
    ((envelope_int ..).sup (dot_int v).abs)
    (.of_forall fun g => tendsto_const_nhds.congr' ?_)).const_mul τ
  · change ‖max _ _‖ ≤ _
    rw [Real.norm_of_nonneg ((envelope_nonneg i v g).trans (le_max_left ..))]
    exact max_le_max le_rfl (gap_le ..)
  · exact (gap_eventually i v c hn g).mono fun _ h => (max_eq_left h).symm

end bound

end OAI.NumberTheory.BSD.C02.Rot.Capacity
