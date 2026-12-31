module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.StepCount
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.Saturation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sub-power quadrature

A (signed) quadrature supported in [1/2, 1] can reproduce e.g. the value at 0
or derivative at 0 for every restricted analytic function on the unit disc;
see `Quad.origin` and `Quad.slope`.

For this, start with finite formulas matching moments through degree n.
Increase n sufficiently slowly such that nodes, weights and number of nodes
all remain sub-power. This gives exact moment matching in the scale field
for every standard degree. Then use continuity and density of polynomials.

See Paper III §RL.o. The quadrature handles finite differences of analytic
families, extrapolation, and discretization of continuous superpositions.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace AnalyticDisc
open scoped FastCol
open Set Filter IsUltrametricDist

section
variable [Scale] {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : 𝓡 → E}

theorem IsTate.niOn_unit (h : IsTate f) : NearlyInternalOn f {x | ‖x‖ ≤ 1} := by
  obtain ⟨e, -, he, he0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose n hn using fun i => h _ (he i)
  choose p hp ep using hn
  have ni (i : ℕ) : NearlyInternal (p i) := by
    obtain ⟨c, hc⟩ := hp i
    rw [hc, NearlyInternal]
    fun_prop
  refine niOn_of_tendstoUniformlyOn (fun i => (ni i).mono (subset_univ _)) ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he0.eventually (gt_mem_nhds hε)] with i hi x hx
  simpa [dist_eq_norm] using (ep i x hx).trans_lt hi
end

variable [Scale]

/-! ### Quadratures -/

/-- Equispaced nodes, nearly internal weights, everything of norm ≤1. -/
structure Quad where
  count : StepCount
  weight : 𝓡 → 𝓡
  norm_count : ‖count.n‖ = 1
  weightNI : NearlyInternalOn weight count.idx
  norm_weight : ∀ i ∈ count.idx, ‖weight i‖ ≤ 1

namespace Quad

variable (q : Quad) {f g : 𝓡 → 𝓡}

/-- Last index 0-based. -/
abbrev top := q.count.last

theorem top_int : q.top ∈ cInt := q.count.last_mem.1

theorem size : ‖isize 0 q.top‖ ≤ 1 := q.count.size ▸ q.norm_count.le

/-- The sampling octave [1/2, 1]. -/
abbrev sample := Icc (1 / 2 : 𝓡) 1

theorem norm_sample_eq {x : 𝓡} (hx : x ∈ sample) : ‖x‖ = 1 := by
  have h : 0 ≤ (1 / 2 : 𝓡) := by norm_num
  refine le_antisymm ((norm_mono (h.trans hx.1) hx.2).trans norm_one.le) ?_
  simpa only [norm_div, norm_one, norm_ofNat_col, div_one] using norm_mono h hx.1

theorem norm_sample {x : 𝓡} (hx : x ∈ sample) : ‖x‖ ≤ 1 := (norm_sample_eq hx).le

/-- Uniform nodes in the sampling octave. -/
@[no_expose] def node (i : 𝓡) := (1 + i / q.count.n) / 2

theorem nodeNI : NearlyInternalOn q.node q.count.idx := by
  unfold node
  simp only [div_eq_mul_inv]
  fun_prop

theorem node_mem (i : 𝓡) (hi : i ∈ q.count.idx) : q.node i ∈ sample := by
  have l := div_nonneg hi.2.1 q.count.pos.le
  have r := (div_le_one q.count.pos).mpr (q.count.lt hi).le
  unfold node
  refine ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right l) zero_le_two,
      (div_le_one zero_lt_two).mpr ?_⟩
  exact (add_le_add_right r 1).trans_eq one_add_one_eq_two

theorem norm_node : ∀ i ∈ q.count.idx, ‖q.node i‖ ≤ 1 :=
  fun _ hi => norm_sample (q.node_mem _ hi)

theorem node_sep {i j : 𝓡} (hi : i ∈ cInt) (hj : j ∈ cInt) (hne : i ≠ j) :
    1 ≤ ‖q.node i - q.node j‖ := by
  rw [node, node, ← sub_div, add_sub_add_left_eq_sub, ← sub_div, norm_div, norm_ofNat_col,
    div_one, norm_div, q.norm_count, div_one]
  exact one_le_norm_int (sub_mem hi hj) (sub_ne_zero.mpr hne)

/-- The quadrature functional. -/
def apply (f : 𝓡 → 𝓡) :=
  isum 0 q.top fun i => q.weight i * f (q.node i)

theorem ni_sample (hf : IsTate f) : NearlyInternalOn f sample :=
  hf.niOn_unit.mono fun _ hx => norm_sample hx

theorem ni_term (h : NearlyInternalOn f sample) :
    NearlyInternalOn (fun i => q.weight i * f (q.node i)) q.count.idx :=
  q.weightNI.mul (h.comp q.nodeNI fun _ hi => q.node_mem _ hi)

theorem congr (h : EqOn f g sample) : q.apply f = q.apply g :=
  isum_congr fun _ hi => congrArg (_ * ·) (h (q.node_mem _ hi))

theorem add (hf : NearlyInternalOn f sample) (hg : NearlyInternalOn g sample) :
    q.apply (fun x => f x + g x) = q.apply f + q.apply g := by
  simp only [apply, mul_add]
  exact isum_add (q.ni_term hf) (q.ni_term hg)

theorem sub (hf : NearlyInternalOn f sample) (hg : NearlyInternalOn g sample) :
    q.apply (fun x => f x - g x) = q.apply f - q.apply g := by
  simp only [apply, mul_sub]
  exact isum_sub (q.ni_term hf) (q.ni_term hg)

theorem const_mul (c : 𝓡) (hf : NearlyInternalOn f sample) :
    q.apply (fun x => c * f x) = c * q.apply f := by
  unfold apply
  simp_rw [mul_left_comm _ c]
  exact isum_smul (q.ni_term hf) c

theorem zero : q.apply (fun _ => 0) = 0 := by
  simpa using q.const_mul 0 (NearlyInternalOn.const 0)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {F : X → 𝓡 → 𝓡} {S : Set X}

theorem ni_uncurry_term (h : NearlyInternalOn (Function.uncurry F) (S ×ˢ sample)) :
    NearlyInternalOn (fun p : X × 𝓡 => q.weight p.2 * F p.1 (q.node p.2)) (S ×ˢ irange 0 q.top) :=
  q.weightNI.liftRight.mul <|
    h.comp (NearlyInternalOn.id.fst.prod q.nodeNI.liftRight)
      fun _ hp => ⟨hp.1, q.node_mem _ hp.2⟩

theorem ni_apply (h : NearlyInternalOn (Function.uncurry F) (S ×ˢ sample)) :
    NearlyInternalOn (fun x => q.apply (F x)) S := by
  unfold apply
  exact NearlyInternalOn.isum (q.ni_uncurry_term h)
end

theorem intervalIntegral_swap {a b : 𝓡} {F : 𝓡 → 𝓡 → 𝓡}
    (h : NearlyInternalOn (Function.uncurry F) (uIcc a b ×ˢ sample)) :
    intervalIntegral a b (fun j => q.apply (F j)) = q.apply
      (fun x => intervalIntegral a b (fun j => F j x)) := by
  unfold apply
  rw [intervalIntegral_isum (g := fun j i => q.weight i * F j (q.node i)) (q.ni_uncurry_term h)]
  refine isum_congr fun i hi => intervalIntegral_smul ?_ _
  exact h.holdRight (q.node_mem i hi)

theorem bound (hf : NearlyInternalOn f sample) {M : ℝ} (hM : ∀ x ∈ sample, ‖f x‖ ≤ M) :
    ‖q.apply f‖ ≤ M := by
  have hM0 := (norm_nonneg _).trans (hM 1 (right_mem_Icc.mpr (by norm_num)))
  refine (norm_isum_bound (q.ni_term hf) (M := M) ?_).trans
    (mul_le_of_le_one_left hM0 q.size)
  intro i hi
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (q.norm_weight i hi)).trans
    (hM _ (q.node_mem i hi))

/-! ### Bounded linear functionals -/

/-- A bounded linear functional on Tate inputs. -/
structure BoundedLinear (L : (𝓡 → 𝓡) → 𝓡) : Prop where
  add {f g : _} (hf : IsTate f) (hg : IsTate g) : L (fun x => f x + g x) = L f + L g
  smul (r : 𝓡) {f : _} (hf : IsTate f) : L (fun x => r * f x) = r * L f
  bound {f : _} (hf : IsTate f) {M : ℝ} (hM : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ M) : ‖L f‖ ≤ M

theorem boundedLinear : BoundedLinear q.apply where
  add hf hg := q.add (ni_sample hf) (ni_sample hg)
  smul r _ hf := q.const_mul r (ni_sample hf)
  bound hf _ hM := q.bound (ni_sample hf) fun _ hx => hM _ (norm_sample hx)

variable {L K : (𝓡 → 𝓡) → 𝓡}

theorem BoundedLinear.dist_le (h : BoundedLinear L)
    (hf : IsTate f) (hg : IsTate g) {M : ℝ}
    (hm : ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ ≤ M) :
    dist (L f) (L g) ≤ M := by
  have e := h.add (hf.sub hg) hg
  simp only [sub_add_cancel] at e
  rw [dist_eq_norm, e, add_sub_cancel_right]
  exact h.bound (hf.sub hg) hm

theorem BoundedLinear.zero (h : BoundedLinear L) : L (fun _ => 0) = 0 := by
  simpa using h.smul 0 (IsTate.const 0)

theorem BoundedLinear.poly (h : BoundedLinear L) (n : ℕ) (c : ℕ → 𝓡) :
    L (fun x => ∑ i ∈ Finset.range n, c i * x ^ i)
      = ∑ i ∈ Finset.range n, c i * L (fun x => x ^ i) := by
  have hm (i : ℕ) : IsTate (fun x : 𝓡 => x ^ i) := IsTate.id.pow i
  have hp (i : ℕ) : IsTate (fun x => c i * x ^ i) := (IsTate.const (K := 𝓡) (c i)).mul (hm i)
  induction n with
  | zero => simpa using h.zero
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hs := IsTate.sum (s := Finset.range n) (fun i _ => hp i)
    rw [h.add hs (hp n), ih, h.smul (c n) (hm n)]

theorem BoundedLinear.ext (h : BoundedLinear L) (g : BoundedLinear K)
    (e : ∀ n : ℕ, L (fun x => x ^ n) = K (fun x => x ^ n)) (hf : IsTate f) :
    L f = K f := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, p, hp, ep⟩ := hf ε hε
  have hp' := hp.isTate
  have agree : L p = K p := by
    obtain ⟨c, rfl⟩ := hp
    simp_rw [smul_eq_mul, mul_comm _ (c _)]
    simp_rw [h.poly, g.poly, e]
  refine (IsUltrametricDist.dist_triangle_max _ _ _).trans
    (max_le (h.dist_le hf hp' ep) ?_)
  rw [dist_comm, agree]
  exact g.dist_le hf hp' ep

/-! ### Moment matching

Every sequence in the unit disc is the moment sequence of some
quadrature. The nodes are fixed by the grid size; choose weights
by inverting a Vandermonde matrix.
-/

open Matrix

private def slot (n : ℕ) (j : ℤ) : Fin (n + 1) :=
  Fin.clamp j.toNat n

private def grid (n : ℕ) (i : ℤ) : ℝ := (1 + i / (n + 1 : ℝ)) / 2

private def xnode (n : ℕ) (i : Fin (n + 1)) : ℝ := grid n i.val

private def coef (a : ℕ → ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  vecMul (fun i => a i.val) (vandermonde (xnode n))⁻¹

omit [Scale] in
private theorem moment (a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ Finset.Icc (0 : ℤ) n, coef a n (slot n j) * grid n j ^ m = a m := by
  have det_unit : IsUnit (vandermonde (xnode n)).det :=
    (det_vandermonde_ne_zero_iff.mpr (by
      intro i j e
      unfold xnode grid at e
      have eq := add_left_cancel ((div_left_inj' (show (2 : ℝ) ≠ 0 by norm_num)).mp e)
      apply Fin.ext
      exact_mod_cast (div_left_inj' (show (n : ℝ) + 1 ≠ 0 by positivity)).mp eq)).isUnit
  have eqn : vecMul (coef a n) (vandermonde (xnode n)) = (fun i => a i.val) := by
    rw [coef, vecMul_vecMul, nonsing_inv_mul _ det_unit, vecMul_one]
  refine Eq.trans ?_ (congrFun eqn ⟨m, by omega⟩)
  unfold vecMul dotProduct
  simp only [vandermonde_apply]
  symm
  refine Finset.sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro; rw [Finset.mem_Icc]; omega
  · intros; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨slot n j, Finset.mem_univ _, by unfold slot; rw [Fin.coe_clamp]; omega⟩
  · intro i _
    rw [show slot n i.val = i by apply Fin.ext; unfold slot; rw [Fin.coe_clamp]; omega]
    rfl

/-- Select the grid size. The weights remain subpower, since for
standard size we can treat the matrix entries as constants. -/
private theorem slow (a : RepresentativeSequence (ℕ → ℝ)) (ha : ∀ m, (fun i => a i m) ≼ 1) :
    ∃ N : RepresentativeSequence ℕ, (∀ m, Ev i, m ≤ N i) ∧ (fun i => (N i : ℝ) + 1) ≼ 1 ∧
      ∀ J : RepresentativeSequence ℤ, (fun i => coef (a i) (N i) (slot (N i) (J i))) ≼ 1 := by
  apply overspill
  · ns_closed
  intro n
  refine ⟨Growth.const _, ?_⟩
  intro J
  obtain ⟨k, hk⟩ := holds_eq_fin (fun i => slot n (J i))
  let V := (vandermonde (xnode n))⁻¹
  have h (j : Fin (n + 1)) : (fun i => a i j.val * V j k) ≼ 1 := by
    simpa only [one_mul] using! (ha _).mul (Growth.const (V j k))
  refine (Growth.sum (s := Finset.univ) (fun j _ => h j)).congr ?_
  internal i
  rw [Finset.sum_apply, hk]
  rfl

/-- A quadrature for a given sequence of moments. -/
theorem exists_of_moments (a : ℕ → 𝓡) (ha : ∀ m, ‖a m‖ ≤ 1) :
    ∃ q : Quad, ∀ m : ℕ, q.apply (fun x => x ^ m) = a m := by
  let A : RepresentativeSequence (ℕ → ℝ) := fun i m => reprSeq (a m) i
  have hA m : Represents (fun i => A i m) (a m) := represents_reprSeq _
  have growth m : (fun i => A i m) ≼ 1 := by
    rw [← scalePower_zero, ← (hA m).norm_le_exp_iff, Real.exp_zero]
    exact ha m
  obtain ⟨N, hN, small, hW⟩ := slow A growth
  rw [← scalePower_zero] at small hW
  obtain ⟨t, ht⟩ := (poly_iff_represents (X := 𝓡)).mp small.polyGrowth
  have hi : RepInt (fun i => ↑(N i)) (t - 1) := by simpa [RepInt] using ht.sub Represents.one
  have ti : t ∈ cInt := by
    simpa using add_mem (show t - 1 ∈ cInt from ⟨_, hi⟩) (one_mem _)
  let c : StepCount := ⟨t, ti, Represents.one.le ht (by internal i; simp)⟩
  -- Extract the near-internal weight vector.
  let W : RepresentativeSequence (ℤ → ℝ) := fun i j => coef (A i) (N i) (slot (N i) j)
  obtain ⟨w, hw⟩ : ∃ w : 𝓡 → 𝓡, RepOnInt W w c.idx :=
    exists_repOnInt fun _ _ J _ => (hW J).polyGrowth
  let q : Quad := {
    count := c
    weight := w
    norm_count := le_antisymm (by simpa using ht.norm_le_exp_iff.mpr small) c.cost
    weightNI := niOn_irange_iff.mpr ⟨W, hw⟩
    norm_weight j hj := by
      obtain ⟨J, hJ⟩ := hj.1
      simpa using (hw hj hJ).norm_le_exp_iff.mpr (hW J)
  }
  refine ⟨q, fun m => ?_⟩
  -- Descend the degree m moment identity.
  have hs : RepOnInt (fun i j => W i j * grid (N i) j ^ m)
      (fun j => w j * q.node j ^ m) c.idx := by
    intro j hj J hJ
    exact (hw hj hJ).mul (((Represents.one.add (Represents.div hJ ht c.pos.ne')).div
      (by simpa using Represents.natCast (𝕜 := ℝ) 2) two_ne_zero).pow m)
  have hz : RepInt 0 (cceil 0) := by rw [cceil_eq_self (zero_mem _)]; exact RepInt.zero
  have he : RepInt (fun i => ↑(N i)) (cfloor q.top) := by
    rw [cfloor_eq_self q.top_int]; exact hi
  refine ((hs.isum hz he).congr ?_).eq (hA m)
  exact (hN m).mono fun i => moment (A i)

/-! ### Quadrature existence -/

/-- Any norm ≤1 linear functional on the Tate space is a quadrature formula. -/
theorem BoundedLinear.exists_quad (h : BoundedLinear L) :
    ∃ q : Quad, ∀ ⦃f⦄, IsTate f → q.apply f = L f := by
  have b (n : ℕ) : ‖L (fun x => x ^ n)‖ ≤ 1 :=
    h.bound (IsTate.id.pow n) (fun _ hx => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)
  obtain ⟨q, e⟩ := exists_of_moments _ b
  exact ⟨q, fun _ hf => q.boundedLinear.ext h e hf⟩

theorem exists_eval (x : 𝓡) (hx : ‖x‖ ≤ 1) :
    ∃ q : Quad, ∀ ⦃f⦄, IsTate f → q.apply f = f x :=
  BoundedLinear.exists_quad (L := fun f => f x) ⟨fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ h => h _ hx⟩

theorem exists_deriv (x : 𝓡) (hx : ‖x‖ ≤ 1) :
    ∃ q : Quad, ∀ ⦃f⦄, IsTate f → q.apply f = deriv f x :=
  BoundedLinear.exists_quad (L := fun f => deriv f x) {
    add hf hg := deriv_fun_add (hf.differentiableAt hx) (hg.differentiableAt hx)
    smul c _ hf := deriv_const_mul c (hf.differentiableAt hx)
    bound hf _ hm := hf.norm_deriv_le hm hx
  }

/-- A quadrature recovering evaluation at the origin. -/
@[no_expose] def origin : Quad := (exists_eval 0 (by simp)).choose

/-- A quadrature recovering the derivative at the origin. -/
@[no_expose] def slope : Quad := (exists_deriv 0 (by simp)).choose

theorem apply_origin (h : IsTate f) : origin.apply f = f 0 :=
  (exists_eval 0 (by simp)).choose_spec h

theorem apply_slope (h : IsTate f) : slope.apply f = deriv f 0 :=
  (exists_deriv 0 (by simp)).choose_spec h

/-! ### Annulment by echoes -/

/-- Sliding a translation from one factor of a test integral onto the other. -/
theorem intervalIntegral_slide {a b v : 𝓡} (hf : NearlyInternal f) (hg : NearlyInternal g)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc a b ∧ x + v ∈ Icc a b) :
    intervalIntegral a b (fun x => g (x + v) * f x) =
      intervalIntegral a b (fun x => g x * f (x - v)) := by
  let F x := g (x + v) * f x
  have n : NearlyInternal F := (hg.after (NearlyInternalOn.id.add (.const v))).mul hf
  have eq : (fun x => g x * f (x - v)) = fun x => F (-v + x) := by
    funext x
    dsimp only [F]
    rw [add_comm (-v), ← sub_eq_add_neg, sub_add_cancel]
  rw [eq, intervalIntegral_comp_add_left (n.mono (subset_univ _))]
  refine n.intervalIntegral_eq_of_support ordConnected_univ trivial trivial trivial trivial ?_
  intro x _ hx
  obtain ⟨here, there⟩ := hs x (right_ne_zero_of_mul hx)
  rw [add_comm (-v) a, add_comm (-v) b, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact ⟨here, sub_le_iff_le_add.mpr there.1, le_sub_iff_add_le.mpr there.2⟩

/-- Subtract translated copies of f to annul moments. -/
def echo (d : 𝓡) (f : 𝓡 → 𝓡) (x : 𝓡) :=
  f x - origin.apply (fun h => f (x - d * h))

theorem echo_eq {d x : 𝓡} (hf : ∀ h ∈ sample, f (x - d * h) = 0) :
    echo d f x = f x := by
  rw [echo, origin.congr (g := fun _ => 0) (fun _ hh => hf _ hh), origin.zero, sub_zero]

/-- Testing against g: if g is analytic at support of f at
scale d, and we integrate over a common range covering f and all
its translated copies here, we get zero. Indeed, within the
integral transfer the translations to g, then the quadrature
extrapolates to the unshifted value. -/
theorem cancel {a b d : 𝓡} (hf : NearlyInternal f) (hg : NearlyInternal g)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc a b ∧ ∀ h ∈ sample, x + d * h ∈ Icc a b)
    (ht : ∀ x, f x ≠ 0 → IsTate (fun h => g (x + d * h))) :
    intervalIntegral a b (fun x => g x * echo d f x) = 0 := by
  let A x h := g x * f (x - d * h)
  let B x h := g (x + d * h) * f x
  have nA : NearlyInternalOn (Function.uncurry A) (uIcc a b ×ˢ sample) :=
    (hg.after NearlyInternalOn.id.fst).mul (hf.after
      (NearlyInternalOn.id.fst.sub ((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd)))
  have nB : NearlyInternalOn (Function.uncurry B) (uIcc a b ×ˢ sample) :=
    (hg.after (NearlyInternalOn.id.fst.add ((NearlyInternalOn.const _).mul
      NearlyInternalOn.id.snd))).mul (hf.after NearlyInternalOn.id.fst)
  have step x : g x * echo d f x = origin.apply (B x) - origin.apply (A x) := by
    have t : IsTate (B x) := by
      by_cases h : f x = 0
      · simp only [B, h, mul_zero]
        exact IsTate.const _
      · exact (ht x h).mul (IsTate.const _)
    rw [echo, mul_sub, ← origin.const_mul _ (hf.after
      ((NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul NearlyInternalOn.id))),
        apply_origin t]
    simp [A, B]
  rw [funext step, intervalIntegral_sub (origin.ni_apply nB) (origin.ni_apply nA),
    origin.intervalIntegral_swap nB, origin.intervalIntegral_swap nA, sub_eq_zero]
  exact origin.congr fun _ hh => intervalIntegral_slide
    hf hg fun _ hx => ⟨(hs _ hx).1, (hs _ hx).2 _ hh⟩

end Quad
end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
