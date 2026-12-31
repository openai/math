module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half-space extension

Seeley's method: use rapidly decreasing coefficients giving all moments,
and individually cut off the reflected dilations. Here we use an extra-
tight cutoff (at the *square* of the natural scale) so the operator acts
also on germs at the boundary. For continuous differentiability up to
any given order the same operator works, with jet estimates.

This file defines the extension, proves the moment identities, and gives the
regularity API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology

@[expose] public section

def scale (j : ℕ) : ℝ := 8 ^ j

lemma scale_one_le (j : ℕ) : 1 ≤ scale j := one_le_pow₀ (by norm_num)
lemma scale_pos (j : ℕ) : 0 < scale j := lt_of_lt_of_le zero_lt_one (scale_one_le j)
lemma scale_succ (j : ℕ) : scale (j+1) = scale j * 8 := pow_succ _ _
lemma tendsto_scale : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

end

/-! ### All-orders extrapolation

Entire function G satisfying G(8x)=(1-8x)G(x) has zeros at 8^n.
So solving C(x)+C(8x)=G(x) coefficient-wise gives C(8^n)=(-1)^n C(1).
-/

def g : ℕ → ℝ
  | 0 => 1
  | j+1 => -(8 * g j) / (scale (j+1)-1)

def pre (j : ℕ) := g j / (1+scale j)
def total := ∑' j, pre j

public def coeff (j : ℕ) : ℝ := pre j / total

lemma gap (j : ℕ) : 7 ≤ scale (j+1)-1 := by rw [scale_succ]; linarith [scale_one_le j]

lemma summable_g (x : ℝ) : Summable fun j => g j * x ^ j := by
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  filter_upwards [tendsto_scale.eventually (eventually_ge_atTop (2 * |x| + 1))] with j hj
  rw [g, pow_succ, norm_mul, norm_div, norm_neg, norm_mul, norm_mul,
    Real.norm_of_nonneg (show 0 ≤ scale (j+1)-1 by linarith [gap j]), norm_mul]
  norm_num
  have h : 8 * |x| / (scale (j+1)-1) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith [gap j]), scale_succ]
    linarith
  exact (by ring : _ = _).trans_le (mul_le_mul_of_nonneg_right h (show 0 ≤ |g j| * |x|^j by positivity))

def G (x : ℝ) := ∑' j, g j * x ^ j

lemma G_mul (x : ℝ) : G (8*x) = (1-8*x) * G x := by
  have h : G (8*x) - G x = -(8*x) * G x := by
    unfold G
    have s := (summable_g (8*x)).sub (summable_g x)
    rw [← (summable_g _).tsum_sub (summable_g _), s.tsum_eq_zero_add, pow_zero, pow_zero,
      sub_self, zero_add, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, ← scale, pow_succ, g]
    field_simp [show scale (j+1)-1 ≠ 0 by linarith [gap j]]
    ring
  linarith

lemma G_zero (k : ℕ) : G (8^k) = 0 := by
  induction k with
  | zero => rw [show (8:ℝ)^0 = 8*(1/8) by norm_num, G_mul]; norm_num
  | succ k ih => rw [pow_succ', G_mul, ih, mul_zero]

lemma summable_pre (x : ℝ) : Summable fun j => pre j * x ^ j := by
  refine (summable_g x).abs.of_norm_bounded fun j => ?_
  rw [← Real.norm_eq_abs]
  rw [pre, norm_mul, norm_mul, norm_div]
  exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) (by
    rw [Real.norm_eq_abs]; exact le_trans (by linarith [scale_pos j]) (le_abs_self (1+scale j))))
    (norm_nonneg _)

lemma g_le (j : ℕ) : |g j| ≤ 2 ^ j := by
  induction j with
  | zero => simp [g]
  | succ j ih =>
    rw [g, abs_div, abs_neg, abs_mul, abs_of_pos (show 0 < scale (j+1)-1 by linarith [gap j]),
      div_le_iff₀ (by linarith [gap j]), pow_succ, abs_of_pos (by norm_num : (0:ℝ) < 8)]
    calc
      8 * |g j| ≤ 8 * 2^j := by gcongr
      _ = 2^j * 2 * 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [gap j]) (by positivity)

lemma pre_le (j : ℕ) : |pre j| ≤ (1/4) ^ j := by
  rw [pre, abs_div, abs_of_pos (show 0 < 1+scale j by linarith [scale_pos j]),
    show (1/4:ℝ) = 2/8 by norm_num, div_pow]
  exact div_le_div₀ (by positivity) (g_le j) (scale_pos j) (by change scale j ≤ _; linarith)

lemma total_pos : 0 < total := by
  have s : Summable pre := by simpa using summable_pre 1
  have b := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have h := ((summable_nat_add_iff 1).mpr s).neg.tsum_le_tsum
    (fun j => (neg_le_abs (pre (j+1))).trans (pre_le (j+1)))
    ((summable_nat_add_iff 1).mpr b.summable)
  have he := b.summable.tsum_eq_zero_add
  rw [b.tsum_eq] at he
  rw [tsum_neg] at h
  rw [total, s.tsum_eq_zero_add, show pre 0 = 1/2 by norm_num [pre, g, scale]]
  linarith

public lemma summable_coeff (x : ℝ) : Summable fun j => coeff j * x ^ j :=
  ((summable_pre x).div_const total).congr fun _ => by rw [coeff, div_mul_eq_mul_div]

lemma coeff_add (j : ℕ) : coeff j + coeff j * scale j = g j / total := by
  rw [coeff, pre]
  field_simp [show 1+scale j ≠ 0 by linarith [scale_pos j], total_pos.ne']

def C (x : ℝ) := ∑' j, coeff j * x ^ j

lemma C_pow (k : ℕ) : C (8^k) = (-1)^k := by
  induction k with
  | zero =>
    rw [pow_zero, C, pow_zero]
    simp_rw [one_pow, mul_one, coeff]
    rw [tsum_div_const]
    exact div_self total_pos.ne'
  | succ k ih =>
    have h : C (8^k) + C (8^(k+1)) = G (8^k) / total := by
      rw [C, C, G, ← (summable_coeff _).tsum_add (summable_coeff _), ← tsum_div_const]
      refine tsum_congr fun j => ?_
      rw [pow_succ' _ k, mul_pow, ← mul_assoc, ← add_mul, ← scale, coeff_add, div_mul_eq_mul_div]
    rw [G_zero, zero_div, ih] at h
    rw [pow_succ (-1)]
    linarith

@[expose] public section

lemma moment (k : ℕ) : HasSum (fun j => coeff j * (-scale j)^k) 1 := by
  have h : HasSum (fun j => coeff j * (8^k)^j) ((-1)^k) :=
    C_pow k ▸ (show HasSum _ (C (8^k)) from (summable_coeff _).hasSum)
  have t := h.mul_right ((-1)^k)
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow] at t
  exact t.congr_fun fun j => by rw [pow_right_comm 8, ← scale, mul_assoc, ← mul_pow, mul_neg_one]

/-! ### Sampling geometry -/

def sample (j : ℕ) (z : ℝ) : ℝ := -(scale j) * z

def Active (z : ℝ) (j : ℕ) : Prop := z < 0 ∧ scale j ^ 2 * (-z) ≤ 1 / 8

lemma active_finite (z : ℝ) : {j | Active z j}.Finite := by
  by_cases hz : z < 0
  · have h := (tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_scale
    have he := (h.atTop_mul_const (neg_pos.mpr hz)).eventually (eventually_gt_atTop (1/8))
    obtain ⟨J,hJ⟩ := eventually_atTop.1 he
    exact (finite_Iio J).subset fun j hj => lt_of_not_ge fun ge => (hJ j ge).not_ge hj.2
  · exact finite_empty.subset (fun j hj => (hz hj.1).elim)

def nodes (z : ℝ) := (active_finite z).toFinset

lemma mem_nodes {z : ℝ} {j : ℕ} : j ∈ nodes z ↔ Active z j :=
  Finite.mem_toFinset _

lemma nodes_mono {z w : ℝ} (h : z ≤ w) (hw : w < 0) : nodes z ⊆ nodes w := by
  intro j hj
  exact mem_nodes.mpr ⟨hw, (mul_le_mul_of_nonneg_left (neg_le_neg h) (sq_nonneg _)).trans
    (mem_nodes.mp hj).2⟩

lemma nodes_eventually {z : ℝ} (hz : z < 0) :
    ∀ᶠ w in 𝓝 z, nodes w ⊆ nodes z := by
  obtain ⟨u,hzu,hu⟩ := exists_between hz
  have each (j : ℕ) : ∀ᶠ w in 𝓝 z, j ∈ nodes w → j ∈ nodes z := by
    by_cases hj : j ∈ nodes z
    · exact .of_forall fun _ _ => hj
    have hj' : 1/8 < scale j ^ 2 * (-z) :=
      lt_of_not_ge fun h => hj (mem_nodes.mpr ⟨hz,h⟩)
    have h : Continuous (fun x : ℝ => scale j ^ 2 * (-x)) := by fun_prop
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hj')] with w hw
    exact fun hem => (hw.not_ge (mem_nodes.mp hem).2).elim
  have he : ∀ᶠ w in 𝓝 z, ∀ j ∈ nodes u, j ∈ nodes w → j ∈ nodes z :=
    (eventually_all_finset _).mpr fun j _ => each j
  filter_upwards [he, ge_mem_nhds hzu] with w h hw
  exact fun j hj => h j (nodes_mono hw hu hj) hj

def touch (z : ℝ) : Set ℝ :=
  if 0 ≤ z then {z} else (fun j => sample j z) '' nodes z

variable {z : ℝ}

lemma touch_nonneg (hz : 0 ≤ z) : touch z = {z} := ite_eq_left hz

lemma touch_neg (hz : z < 0) : touch z = (fun j => sample j z) '' nodes z :=
  ite_eq_right hz.not_ge

lemma touch_finite (z : ℝ) : (touch z).Finite := by
  unfold touch
  split
  · exact finite_singleton _
  · exact (Finset.finite_toSet _).image _

lemma sample_mem {j : ℕ} (hj : j ∈ nodes z) : sample j z ∈ touch z := by
  rw [touch_neg (mem_nodes.mp hj).1]
  exact ⟨j,hj,rfl⟩

lemma sample_pos (j : ℕ) (hz : z < 0) : 0 < sample j z :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (scale_pos _)) hz

lemma nonneg_of_mem {t : ℝ} (h : t ∈ touch z) : 0 ≤ t := by
  rcases le_or_gt 0 z with hz|hz
  · rw [touch_nonneg hz, mem_singleton_iff] at h; exact h ▸ hz
  · rw [touch_neg hz] at h
    obtain ⟨j,_,rfl⟩ := h
    exact (sample_pos j hz).le

lemma touch_bounds (hz : z < 0) {t} (ht : t ∈ touch z) :
    -z ≤ t ∧ t ≤ 1/8 ∧ t ≤ Real.sqrt (-z) := by
  rw [touch_neg hz] at ht
  obtain ⟨j,hj,rfl⟩ := ht
  dsimp only
  rw [sample, neg_mul, ← mul_neg]
  have hz' := (neg_pos.mpr hz).le
  have hm := (mem_nodes.mp hj).2
  refine ⟨le_mul_of_one_le_left hz' (scale_one_le _), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ (scale_one_le _) (by decide)) hz').trans hm
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq (-z), ← mul_assoc]
    exact mul_le_of_le_one_left hz' (hm.trans (by norm_num))

lemma touch_empty (hz : z < -(1/8)) : touch z = ∅ :=
  eq_empty_of_forall_notMem fun _ ht =>
    have h := touch_bounds (hz.trans (by norm_num)) ht
    by linarith

lemma touch_upper {u : Set ℝ} (hu : ∀ t ∈ touch z, u ∈ 𝓝[Ici 0] t) :
    ∀ᶠ w in 𝓝 z, touch w ⊆ u := by
  rcases lt_trichotomy 0 z with hz|hz|hz
  · have h := hu z (by rw [touch_nonneg hz.le]; exact rfl)
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hz)] at h
    filter_upwards [h, le_mem_nhds hz] with w hw hw'
    rwa [touch_nonneg hw', singleton_subset_iff]
  · subst z
    obtain ⟨ε,hε,h⟩ := Metric.mem_nhdsWithin_iff.mp (hu 0 (by rw [touch_nonneg le_rfl]; exact rfl))
    have he : ∀ᶠ w in 𝓝 (0:ℝ), Real.sqrt (-w) < ε :=
      (Real.continuous_sqrt.comp continuous_neg).continuousAt.eventually
        (gt_mem_nhds (by simpa using hε))
    filter_upwards [he, gt_mem_nhds hε] with w hws hw
    intro t ht
    refine h ⟨?_, nonneg_of_mem ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (nonneg_of_mem ht)]
    rcases le_or_gt 0 w with hw' | hw'
    · rw [touch_nonneg hw', mem_singleton_iff] at ht
      exact ht ▸ hw
    · exact (touch_bounds hw' ht).2.2.trans_lt hws
  · have he : ∀ᶠ w in 𝓝 z, ∀ j ∈ nodes z, sample j w ∈ u := by
      refine (eventually_all_finset _).mpr fun j hj => ?_
      have h := hu _ (sample_mem hj)
      rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds (sample_pos j hz))] at h
      exact (continuous_const.mul continuous_id).continuousAt h
    filter_upwards [he, gt_mem_nhds hz, nodes_eventually hz] with w hw hw' hw''
    rw [touch_neg hw']
    exact image_subset_iff.mpr fun j hj => hw j (hw'' hj)

/-- Sampling is upper semicontinuous also with parameters. -/
lemma eventually_touch {X : Type*} [TopologicalSpace X] {x : X} {s : Set X}
    {P : X × ℝ → Prop}
    (h : ∀ t ∈ touch z, ∀ᶠ q in 𝓝[s ×ˢ Ici 0] (x,t), P q) :
    ∀ᶠ q in 𝓝[s ×ˢ univ] (x,z), ∀ t ∈ touch q.2, P (q.1,t) := by
  simp_rw [nhdsWithin_prod_eq] at h ⊢
  choose a ha b hb he using fun t ht => mem_prod_iff.mp (h t ht)
  let B := ⋃ t, ⋃ ht, b t ht
  have he' := touch_upper (z := z) (u := B) fun t ht =>
    mem_of_superset (hb t ht) (subset_iUnion₂ _ _)
  have hev : ∀ᶠ y in 𝓝[s] x, ∀ (t : touch z), y ∈ a t t.2 := by
    have := (touch_finite z).fintype
    exact eventually_all.mpr fun t => ha t t.2
  rw [nhdsWithin_univ]
  filter_upwards [tendsto_fst.eventually hev, tendsto_snd.eventually he'] with q hy hu
  intro w hw
  obtain ⟨t,ht,hb'⟩ := mem_iUnion₂.mp (hu hw)
  exact he t ht ⟨hy ⟨t,ht⟩,hb'⟩

/-! ### Extension -/

def cutoff (x : ℝ) := Real.smoothTransition (2 + 16*x)

lemma contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma cutoff_near : cutoff =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [le_mem_nhds (by norm_num : -(1/16:ℝ) < 0)] with x hx
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma cutoff_far {x : ℝ} (hx : x ≤ -(1/8)) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def weight (j : ℕ) (z : ℝ) : ℝ := coeff j * cutoff (scale j ^ 2 * z)

section
variable {X Y F : Type*} [AddCommGroup F] [Module ℝ F]

def line (f : ℝ → F) (z : ℝ) : F :=
  if 0 ≤ z then f z else ∑ j ∈ nodes z, weight j z • f (sample j z)

def extend (f : X × ℝ → F) (p : X × ℝ) : F :=
  line (fun t => f (p.1, t)) p.2

lemma line_congr {f g : ℝ → F} (h : EqOn f g (touch z)) :
    line f z = line g z := by
  unfold line
  split
  next hz =>
    exact h (by rw [touch_nonneg hz]; exact rfl)
  next =>
    exact Finset.sum_congr rfl fun j hj => by rw [h (sample_mem hj)]

variable {f g : X × ℝ → F} {p : X × ℝ}

lemma extend_congr (h : ∀ t ∈ touch p.2, f (p.1,t) = g (p.1,t)) :
    extend f p = extend g p :=
  line_congr fun t => h t

lemma extend_eventuallyEq [TopologicalSpace X] {s : Set X} {x : X}
    (h : ∀ t ∈ touch z, f =ᶠ[𝓝[s ×ˢ Ici 0] (x,t)] g) :
    extend f =ᶠ[𝓝[s ×ˢ univ] (x,z)] extend g :=
  (eventually_touch h).mono fun _ => extend_congr

lemma extend_nonneg (hp : 0 ≤ p.2) : extend f p = f p :=
  ite_eq_left hp

lemma extend_neg (hp : p.2 < 0) :
    extend f p = ∑ j ∈ nodes p.2, weight j p.2 • f (p.1, sample j p.2) :=
  ite_eq_right hp.not_ge

lemma extend_add (f g : X × ℝ → F) (p : X × ℝ) :
    extend (fun q => f q + g q) p = extend f p + extend g p := by
  unfold extend line
  split
  · rfl
  · simp only [smul_add, Finset.sum_add_distrib]

lemma extend_sub (f g : X × ℝ → F) (p : X × ℝ) :
    extend (fun q => f q - g q) p = extend f p - extend g p := by
  unfold extend line
  split
  · rfl
  · simp only [smul_sub, Finset.sum_sub_distrib]

lemma extend_map {G : Type*} [AddCommGroup G] [Module ℝ G] (T : F →ₗ[ℝ] G)
    (f : X × ℝ → F) (p : X × ℝ) :
    extend (fun q => T (f q)) p = T (extend f p) := by
  unfold extend line
  split
  · rfl
  · simp only [map_sum, map_smul]

lemma extend_zero (p : X × ℝ) : extend (fun _ => (0:F)) p = 0 := by
  unfold extend line
  split <;> simp

lemma extend_zero_of (h : ∀ t ∈ touch p.2, f (p.1,t) = 0) : extend f p = 0 :=
  (extend_congr h).trans (extend_zero p)

lemma extend_far (hp : p.2 < -(1/8)) : extend f p = 0 := by
  apply extend_zero_of
  rw [touch_empty hp]; simp

lemma extend_precomp (e : Y → X) (f : X × ℝ → F) (p : Y × ℝ) :
    extend (fun q => f (e q.1, q.2)) p = extend f (e p.1, p.2) := rfl

end

/-! ### Analytic API -/

def major (j : ℕ) : ℝ := (1/2:ℝ)^j

lemma major_pos (j : ℕ) : 0 < major j := by unfold major; positivity

lemma major_sum : HasSum major 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] at h
  exact h

/-- Estimate operator. A half factor here gives norm at most one. -/
def bound (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  if 0 ≤ z then f z else (∑ j ∈ nodes z, major j * f (sample j z)) / 2

lemma bound_le {f : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B) (h : ∀ t ∈ touch z, f t ≤ B) :
    bound f z ≤ B := by
  unfold bound
  split
  next hz => exact h _ (by rw [touch_nonneg hz]; exact rfl)
  next =>
    rw [div_le_iff₀ (by norm_num)]
    calc
      _ ≤ ∑ j ∈ nodes z, major j * B := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (h _ (sample_mem hj)) (major_pos j).le
      _ ≤ B * 2 := by
        rw [← Finset.sum_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_right
          (sum_le_hasSum _ (fun j _ => (major_pos j).le) major_sum) hb

def Estimate (k : ℕ) (C : ℝ) : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {x : E} {z : ℝ} {f : E × ℝ → F},
    UniqueDiffOn ℝ s → x ∈ s →
    (∀ t ∈ touch z, ContDiffWithinAt ℝ k f (s ×ˢ Ici 0) (x,t)) →
    jnormWithin k (extend f) (s ×ˢ univ) (x,z) ≤
      C * bound (fun t => jnormWithin k f (s ×ˢ Ici 0) (x,t)) z

class Theory : Prop where
  contDiffWithinAt_extend
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {x : E} {z : ℝ} {f : E × ℝ → F}
    {k : ℕ∞ω} (hk : k ≤ ∞) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ k f (s ×ˢ Ici 0) (x,t)) :
    ContDiffWithinAt ℝ k (extend f) (s ×ˢ univ) (x,z)
  estimate (k : ℕ) : ∃ C, 1 ≤ C ∧ Estimate k C

export Theory (contDiffWithinAt_extend)

variable [Theory]

def cost (k : ℕ) : ℝ := (Theory.estimate k).choose

lemma cost_one_le (k : ℕ) : 1 ≤ cost k := (Theory.estimate k).choose_spec.1

lemma cost_estimate (k : ℕ) : Estimate k (cost k) := (Theory.estimate k).choose_spec.2

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x : E} {f : E × ℝ → F}

lemma jnormWithin_extend_le {k : ℕ} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ k f (s ×ˢ Ici 0) (x,t))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ touch z, jnormWithin k f (s ×ˢ Ici 0) (x,t) ≤ B) :
    jnormWithin k (extend f) (s ×ˢ univ) (x,z) ≤ cost k * B :=
  (cost_estimate k hs hx h).trans
    (mul_le_mul_of_nonneg_left (bound_le hB hb) (zero_le_one.trans (cost_one_le k)))

lemma contDiffAt_extend {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ k f (univ ×ˢ Ici 0) (x,t)) :
    ContDiffAt ℝ k (extend f) (x,z) := by
  simpa only [univ_prod_univ, contDiffWithinAt_univ] using
    contDiffWithinAt_extend hk uniqueDiffOn_univ (mem_univ x) h

lemma jnorm_extend_le {k : ℕ}
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ k f (univ ×ˢ Ici 0) (x,t))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ touch z, jnormWithin k f (univ ×ˢ Ici 0) (x,t) ≤ B) :
    jnorm k (extend f) (x,z) ≤ cost k * B := by
  simpa only [univ_prod_univ, jnormWithin_univ] using
    jnormWithin_extend_le uniqueDiffOn_univ (mem_univ x) h hB hb

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley
