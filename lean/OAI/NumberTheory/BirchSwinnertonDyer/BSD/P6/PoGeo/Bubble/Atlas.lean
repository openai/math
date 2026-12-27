module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Local collapses near unions of coordinate hyperplanes

An SNC chart collapse pushes each divisor-coordinate to zero
on a thin collar. It is supported in the chart, has uniformly
bounded derivative as the collar width tends to zero, preserves
every divisor component, has a supported homotopy to the identity,
and is identity away from an exceptional union of thin slabs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open scoped Topology ContDiff

namespace BSD.P6.PoGeo.Bubble

/-- A centered chart with an inner and outer radius. -/
structure Patch (X ι : Type) [TopologicalSpace X] [Fintype ι] where
  chart : OpenPartialHomeomorph (ι → ℂ) X
  bump : ContDiffBump (0 : ι → ℂ)
  sub : closedBall 0 bump.rOut ⊆ chart.source
  axes : Set ι

namespace Patch
variable {X ι : Type} [TopologicalSpace X] [Fintype ι] (P : Patch X ι)

/-- Scalar cutoff for a single coordinate. -/
def chi : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

def bite (z : ℂ) : ℂ := chi z • z
def insert (r : ℝ) (z : ℂ) : ℂ := r • bite (r⁻¹ • z)

lemma bite_le (z : ℂ) : ‖bite z‖ ≤ 2 := by
  by_cases h : 2 ≤ ‖z‖
  · rw [bite, chi.zero_of_le_dist (by simpa), zero_smul, norm_zero]
    norm_num
  rw [bite, norm_smul, Real.norm_of_nonneg chi.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) chi.le_one).trans (not_le.mp h).le

lemma insert_le (r : ℝ) (z : ℂ) : ‖insert r z‖ ≤ |r| * 2 := by
  rw [insert, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (bite_le _) (abs_nonneg _)

lemma insert_eq {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    insert r z = chi (r⁻¹ • z) • z := by
  rw [insert, bite, smul_comm r, smul_smul r, mul_inv_cancel₀ hr, one_smul]

@[simp] lemma insert_zero (z : ℂ) : insert 0 z = 0 := zero_smul _ _

lemma insert_small {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    insert r z = z := by
  rw [insert_eq hr.ne', chi.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa [chi])

lemma insert_far {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r * 2 ≤ ‖z‖) :
    insert r z = 0 := by
  rw [insert_eq hr.ne', chi.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  exact (le_inv_mul_iff₀ hr).mpr hz

lemma continuous_insert : Continuous fun p : ℝ × ℂ => insert p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p.1 = 0
  · rw [ContinuousAt, h, insert_zero]
    refine squeeze_zero_norm (a := fun q : ℝ × ℂ => |q.1| * 2) (fun _ => insert_le ..) ?_
    simpa [h] using (continuous_fst.abs.mul_const 2).tendsto p
  unfold insert bite
  have hc : Continuous (chi : ℂ → ℝ) := chi.continuous
  fun_prop (disch := assumption)

lemma insert_dist :
    ∃ K : NNReal, ∀ (r : ℝ) (z w : ℂ),
      dist (insert r z) (insert r w) ≤ K * dist z w := by
  have hs : ContDiff ℝ 1 bite := chi.contDiff.smul contDiff_id
  have hc : HasCompactSupport bite := chi.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hs.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  refine ⟨K, fun r z w => ?_⟩
  by_cases h : r = 0
  · rw [h, insert_zero, insert_zero, dist_self]
    positivity
  rw [insert, insert, dist_smul₀]
  refine (mul_le_mul_of_nonneg_left (hK.dist_le_mul ..) (norm_nonneg _)).trans_eq ?_
  rw [dist_smul₀, norm_inv, mul_left_comm, ← mul_assoc ‖r‖, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

open scoped unitInterval Classical

/-- Simultaneous collapse along the selected axes at time `s`. -/
def squash (r : ℝ) (s : I) (u : ι → ℂ) (i : ι) : ℂ :=
  if i ∈ P.axes then u i - (s : ℝ) • P.bump u • insert r (u i)
  else u i

@[simp] lemma squash_zero_left (s : I) (u : ι → ℂ) : P.squash 0 s u = u := by
  funext; simp [squash]

@[simp] lemma squash_zero (r : ℝ) (u : ι → ℂ) : P.squash r 0 u = u := by
  funext; simp [squash]

lemma continuous_squash :
    Continuous fun p : ℝ × I × (ι → ℂ) => P.squash p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun i => ?_
  unfold squash
  split
  · have hb := P.bump.continuous
    have hi : Continuous fun p : ℝ × I × (ι → ℂ) => insert p.1 (p.2.2 i) :=
      continuous_insert.comp (show Continuous (fun p : ℝ × I × (ι → ℂ) => (p.1, p.2.2 i)) by fun_prop)
    fun_prop
  · fun_prop

lemma contDiff_squash (r : ℝ) (s : ℝ → I) (hs : ContDiff ℝ ∞ (fun t ↦ (s t : ℝ))) :
    ContDiff ℝ ∞ (fun p : ℝ × (ι → ℂ) ↦ P.squash r (s p.1) p.2) := by
  have hb : ContDiff ℝ ∞ (P.bump : (ι → ℂ) → ℝ) := P.bump.contDiff
  have hc : ContDiff ℝ ∞ (chi : ℂ → ℝ) := chi.contDiff
  refine contDiff_pi.mpr fun i => ?_
  unfold squash insert bite
  split
  · refine ContDiff.sub (by fun_prop) ((hs.comp contDiff_fst).smul ?_)
    fun_prop
  · fun_prop

lemma bounded_deriv : ∃ C : ℝ, ∀ (r : ℝ), |r| ≤ 1 → ∀ u,
    ‖fderiv ℝ (P.squash r 1) u‖ ≤ C := by
  have hb : ContDiff ℝ 1 (P.bump : (ι → ℂ) → ℝ) := P.bump.contDiff
  obtain ⟨B, hB⟩ := hb.lipschitzWith_of_hasCompactSupport P.bump.hasCompactSupport one_ne_zero
  obtain ⟨K, hK⟩ := insert_dist
  let C : NNReal := 1 + (K + 2*B)
  refine ⟨C, fun r hr u => norm_fderiv_le_of_lipschitz _ ?_⟩
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [show (C : ℝ) = 1 + ((K : ℝ) + 2*B) by dsimp only [C]; push_cast; rfl, add_mul, one_mul]
  simp only [squash, show ((1 : I) : ℝ) = 1 from rfl, one_smul]
  by_cases h : i ∈ P.axes <;> simp only [h, _root_.ite_true, _root_.ite_false]
  · refine (dist_sub_sub_le ..).trans (add_le_add (dist_le_pi_dist ..) ?_)
    rw [add_mul]
    refine (dist_triangle _ (P.bump x • insert r (y i)) _).trans (add_le_add ?_ ?_)
    · rw [dist_smul₀, Real.norm_of_nonneg P.bump.nonneg]
      exact (mul_le_of_le_one_left dist_nonneg P.bump.le_one).trans
        ((hK ..).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist ..) (by positivity)))
    · rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, mul_assoc, mul_comm]
      exact mul_le_mul ((insert_le ..).trans (mul_le_of_le_one_left (by norm_num) hr))
        (hB.dist_le_mul ..) dist_nonneg (by norm_num)
  · exact (dist_le_pi_dist ..).trans (le_add_of_nonneg_right (by positivity))

lemma squash_outside {u : ι → ℂ} (hu : u ∉ closedBall 0 P.bump.rOut)
    (r : ℝ) (s : I) : P.squash r s u = u := by
  have h := P.bump.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hu)).le
  funext; simp [squash, h]

lemma norm_squash_apply_le (r : ℝ) (s : I) (u : ι → ℂ) (i : ι) :
    ‖P.squash r s u i‖ ≤ ‖u i‖ := by
  by_cases h : r = 0
  · simp [h]
  unfold squash
  split
  · rw [insert_eq h, smul_smul, smul_smul]
    have claim (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
        ‖u i - a • u i‖ ≤ ‖u i‖ := by
      rw [show u i - a • u i = (1-a) • u i by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ha')]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha)
    exact claim _ (mul_nonneg (mul_nonneg s.2.1 P.bump.nonneg) chi.nonneg)
      ((mul_le_of_le_one_right (mul_nonneg s.2.1 P.bump.nonneg) chi.le_one).trans
        ((mul_le_of_le_one_right s.2.1 P.bump.le_one).trans s.2.2))
  · exact le_rfl

lemma squash_mem_ball {u : ι → ℂ} (hu : u ∈ closedBall 0 P.bump.rOut)
    (r : ℝ) (s : I) : P.squash r s u ∈ closedBall 0 P.bump.rOut := by
  rw [mem_closedBall, dist_zero_right] at hu ⊢
  exact (pi_norm_le_iff_of_nonneg P.bump.rOut_pos.le).mpr fun i =>
    (P.norm_squash_apply_le ..).trans ((norm_le_pi_norm u i).trans hu)

lemma squash_mapsTo (r : ℝ) (s : I) :
    MapsTo (P.squash r s) P.chart.source P.chart.source := by
  intro u hu
  by_cases hv : u ∈ closedBall 0 P.bump.rOut
  · exact P.sub (P.squash_mem_ball hv ..)
  rw [P.squash_outside hv]; exact hu

def move (r : ℝ) (s : I) (x : X) : X :=
  if x ∈ P.chart.target then
    P.chart (P.squash r s (P.chart.symm x))
  else x

@[simp] lemma move_zero (r : ℝ) (x : X) : P.move r 0 x = x := by
  unfold move
  split
  · rw [squash_zero, P.chart.right_inv ‹_›]
  · rfl

@[simp] lemma move_zero_left (s : I) (x : X) : P.move 0 s x = x := by
  unfold move
  split
  · rw [squash_zero_left, P.chart.right_inv ‹_›]
  · rfl

lemma move_chart {u : ι → ℂ} (hu : u ∈ P.chart.source)
    (r : ℝ) (s : I) : P.move r s (P.chart u) = P.chart (P.squash r s u) := by
  rw [move, _root_.ite_eq_left (P.chart.map_source hu), P.chart.left_inv hu]

def shell : Set X := P.chart '' closedBall 0 P.bump.rOut

lemma compact_shell : IsCompact P.shell :=
  (isCompact_closedBall ..).image_of_continuousOn (P.chart.continuousOn.mono P.sub)

lemma move_outside {x : X} (hx : x ∉ P.shell) (r : ℝ) (s : I) :
    P.move r s x = x := by
  unfold move
  split
  · rename_i h
    have hx' : P.chart.symm x ∉ closedBall 0 P.bump.rOut :=
      fun hu => hx ⟨_, hu, P.chart.right_inv h⟩
    rw [P.squash_outside hx', P.chart.right_inv h]
  · rfl

lemma continuous_move [T2Space X] :
    Continuous fun p : ℝ × I × X => P.move p.1 p.2.1 p.2.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have c : ContinuousAt (fun q => q.2.2) p := by fun_prop
  by_cases h : p.2.2 ∈ P.shell
  · have hx : p.2.2 ∈ P.chart.target := by
      rcases h with ⟨u, hu, e⟩
      rw [←e]
      exact P.chart.map_source (P.sub hu)
    have c' : ContinuousAt (fun q : ℝ × I × X =>
        P.squash q.1 q.2.1 (P.chart.symm q.2.2)) p :=
      P.continuous_squash.continuousAt.comp (continuousAt_fst.prodMk
        ((continuousAt_fst.comp continuousAt_snd).prodMk
          ((P.chart.symm.continuousAt hx).comp (f := fun q => q.2.2) c)))
    refine ((P.chart.continuousAt (P.squash_mapsTo _ _ (P.chart.map_target hx))).comp
      (f := fun q => P.squash q.1 q.2.1 (P.chart.symm q.2.2)) c').congr ?_
    filter_upwards [c (P.chart.open_target.mem_nhds hx)] with q hq
    exact (_root_.ite_eq_left hq).symm
  · refine c.congr ?_
    filter_upwards [c (P.compact_shell.isClosed.isOpen_compl.mem_nhds h)] with q hq
    exact (P.move_outside hq ..).symm

/-- Thin slabs, containing the support of movement. -/
def slab (r : ℝ) (i : ι) : Set X :=
  P.chart '' (closedBall 0 P.bump.rOut ∩ {u | ‖u i‖ ≤ r * 2})

lemma compact_slab (r : ℝ) (i : ι) : IsCompact (P.slab r i) :=
  ((isCompact_closedBall ..).inter_right (isClosed_le (by fun_prop) continuous_const))
    |>.image_of_continuousOn (P.chart.continuousOn.mono (inter_subset_left.trans P.sub))

lemma move_outside_slab {x : X} {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, x ∉ P.slab r i) (s : I) : P.move r s x = x := by
  by_cases h : x ∈ P.shell
  · rcases h with ⟨u, hu, rfl⟩
    rw [P.move_chart (P.sub hu)]
    congr 1
    funext i
    have : r * 2 ≤ ‖u i‖ := le_of_not_ge fun h => hx i ⟨_, ⟨hu, h⟩, rfl⟩
    simp [squash, insert_far hr this]
  · exact P.move_outside h ..

def core : Set X := P.chart '' ball 0 P.bump.rIn

lemma core_sub : ball (0 : ι → ℂ) P.bump.rIn ⊆ closedBall 0 P.bump.rOut :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall P.bump.rIn_lt_rOut.le)

lemma open_core : IsOpen P.core :=
  P.chart.isOpen_image_of_subset_source isOpen_ball (P.core_sub.trans P.sub)

lemma squash_zero_coord {u : ι → ℂ} (hu : u ∈ ball 0 P.bump.rIn)
    {i : ι} (hi : i ∈ P.axes) {r : ℝ} (hr : 0 < r) (hui : ‖u i‖ ≤ r) :
    P.squash r 1 u i = 0 := by
  rw [squash, _root_.ite_eq_left hi, P.bump.one_of_mem_closedBall (ball_subset_closedBall hu),
    insert_small hr hui]
  simp

end Patch

/-!
# Finite SNC patch systems

Topological collapse argument quantitatively using monomial gauge.
Smooth and metric estimates separated later.
-/
open scoped Classical unitInterval

namespace Patch
variable {X ι δ : Type} [TopologicalSpace X] [Fintype ι]

def monomial (n : ι → ℕ) (u : ι → ℂ) : ℝ := ∏ i, ‖u i‖ ^ n i

def Axis (P : Patch X ι) (D : Set X) (i : ι) : Prop :=
  ∀ u ∈ closedBall 0 P.bump.rOut, (P.chart u ∈ D ↔ u i = 0)

structure Adapted (P : Patch X ι) (D : δ → Set X) (ρ : X → ℝ) : Prop where
  axes : ∀ i ∈ P.axes, ∃ d, P.Axis (D d) i
  comp : ∀ d, ¬ Disjoint (D d) P.shell → ∃ i, P.Axis (D d) i
  bounds : ∃ (n : ι → ℕ) (c C : ℝ), 0 < c ∧ c ≤ C ∧
    (∀ i, n i ≠ 0 → i ∈ P.axes) ∧
    ∀ u ∈ closedBall 0 P.bump.rOut,
      c * monomial n u ≤ ρ (P.chart u) ∧ ρ (P.chart u) ≤ C * monomial n u

variable {P : Patch X ι} {D : δ → Set X} {ρ : X → ℝ}

lemma Adapted.move_mapsTo (h : P.Adapted D ρ) (d : δ) (r : ℝ) (s : I) :
    MapsTo (P.move r s) (D d) (D d) := by
  intro x hx
  by_cases h' : x ∈ P.shell
  · obtain ⟨i, hi⟩ := h.comp d (fun hd => disjoint_left.mp hd hx h')
    rcases h' with ⟨u, hu, rfl⟩
    have he := P.norm_squash_apply_le r s u i
    rw [(hi _ hu).mp hx, norm_zero] at he
    rw [P.move_chart (P.sub hu), hi _ (P.squash_mem_ball hu ..)]
    exact norm_le_zero_iff.mp he
  rw [P.move_outside h']; exact hx

lemma Adapted.move_bound (h : P.Adapted D ρ) (hρ : ∀ x, 0 ≤ ρ x) :
    ∃ C > 0, ∀ (r : ℝ) (s : I) (x : X), ρ (P.move r s x) ≤ C * ρ x := by
  obtain ⟨n, c, C, hc, hC, _, hb⟩ := h.bounds
  refine ⟨C/c, div_pos (hc.trans_le hC) hc, fun r s x => ?_⟩
  by_cases h' : x ∈ P.shell
  · rcases h' with ⟨u, hu, rfl⟩
    rw [P.move_chart (P.sub hu)]
    refine (hb _ (P.squash_mem_ball hu ..)).2.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ((le_div_iff₀' hc).mpr (hb _ hu).1)) (hc.le.trans hC)
    exact Finset.prod_le_prod₀ (by intros; positivity)
      (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (P.norm_squash_apply_le ..) _)
  rw [P.move_outside h']
  exact le_mul_of_one_le_left (hρ _) ((one_le_div hc).mpr hC)

lemma Adapted.core_kill (h : P.Adapted D ρ) :
    ∃ N : ℕ, ∃ c > 0, ∀ x ∈ P.core, ∀ r > (0 : ℝ),
      ρ x < c * r ^ N → ∃ d, ∀ᶠ y in 𝓝 x, P.move r 1 y ∈ D d := by
  obtain ⟨n, c, _, hc, _, hn, hb⟩ := h.bounds
  refine ⟨∑ i, n i, c, hc, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ r hr hρ
  obtain ⟨i, hi, hui⟩ : ∃ i ∈ P.axes, ‖u i‖ < r := by
    by_contra! he
    refine not_le.mpr hρ (le_trans ?_ (hb u (P.core_sub hu)).1)
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (by intros; positivity) fun i _ => ?_
    by_cases hn' : n i = 0
    · simp [hn']
    exact pow_le_pow_left₀ hr.le (he _ (hn _ hn')) _
  obtain ⟨d, hd⟩ := h.axes i hi
  refine ⟨d, ?_⟩
  rw [← P.chart.map_nhds_eq (P.sub (P.core_sub hu)), eventually_map]
  filter_upwards [isOpen_ball.mem_nhds hu,
    ((continuous_apply i).norm.tendsto u) (gt_mem_nhds hui)] with v hv hvi
  rw [P.move_chart (P.sub (P.core_sub hv)), hd _ (P.squash_mem_ball (P.core_sub hv) ..)]
  exact P.squash_zero_coord hv hi hr (le_of_lt hvi)

end Patch

namespace Crawl

variable {X δ ι : Type} [TopologicalSpace X]
  {J : ι → Type} [∀ i, Fintype (J i)]
  (P : ∀ i, Patch X (J i))

/-- Composite of local collapse maps in list order. -/
def path : List ι → ℝ → I → X → X
  | [], _, _, x => x
  | i :: is, r, s, x => path is r s ((P i).move r s x)

@[simp] lemma path_zero (is : List ι) (r : ℝ) (x : X) :
    path P is r 0 x = x := by
  induction is with
  | nil => rw [path]
  | cons _ _ ih => rw [path, Patch.move_zero, ih]

lemma continuous_path [T2Space X] (is : List ι) :
    Continuous fun p : ℝ × I × X => path P is p.1 p.2.1 p.2.2 := by
  induction is with
  | nil => simp only [path]; fun_prop
  | cons i _ ih =>
    simp only [path]
    exact ih.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (P i).continuous_move))

lemma path_off (is : List ι) {r : ℝ} (hr : 0 < r) {x : X}
    (hx : ∀ i ∈ is, ∀ j, x ∉ (P i).slab r j) (s : I) :
    path P is r s x = x := by
  induction is with
  | nil => rw [path]
  | cons i is ih =>
    rw [path, (P i).move_outside_slab hr (hx i (.head _))]
    exact ih fun _ he => hx _ (.tail _ he)

variable {P} {D : δ → Set X} {ρ : X → ℝ}

lemma path_mapsTo (h : ∀ i, (P i).Adapted D ρ) (is : List ι)
    (r : ℝ) (s : I) (d : δ) :
    MapsTo (path P is r s) (D d) (D d) := by
  induction is with
  | nil =>
    intro _ hx
    rw [path]; exact hx
  | cons i _ ih =>
    intro _ hx
    rw [path]; exact ih ((h i).move_mapsTo d r s hx)

variable [T2Space X]

private lemma path_kill_aux (h : ∀ i, (P i).Adapted D ρ) (hρ : ∀ x, 0 ≤ ρ x)
    (is : List ι) :
    ∃ N : ℕ, ∀ i ∈ is, ∀ x ∈ (P i).core,
      ∀ᶠ p in 𝓝 ((0 : ℝ), x), 0 < p.1 → ρ p.2 < p.1 ^ N →
        ∃ d, ∀ᶠ y in 𝓝 p.2, path P is p.1 1 y ∈ D d := by
  induction is with
  | nil => simp
  | cons j is ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, c, hc, hM⟩ := (h j).core_kill
    obtain ⟨C, hC, hC'⟩ := (h j).move_bound hρ
    refine ⟨max N M + 1, fun i hi x hx => ?_⟩
    have hf := (@continuous_fst ℝ X _ _).tendsto (0, x)
    rcases List.mem_cons.mp hi with rfl | hi
    · filter_upwards [hf (gt_mem_nhds hc), hf (gt_mem_nhds zero_lt_one),
        continuous_snd.continuousAt ((P i).open_core.mem_nhds hx)] with p hpc hp1 hx' hp he
      rw [pow_succ'] at he
      obtain ⟨d, hd⟩ := hM _ hx' _ hp (he.trans_le (mul_le_mul (le_of_lt hpc)
        (pow_le_pow_of_le_one hp.le (le_of_lt hp1) (le_max_right ..)) (by positivity) hc.le))
      refine ⟨d, hd.mono fun y hy => ?_⟩
      rw [path]
      exact path_mapsTo h is _ _ d hy
    · have ht : Tendsto (fun p : ℝ × X => (p.1, (P j).move p.1 1 p.2))
          (𝓝 (0, x)) (𝓝 (0, x)) := by
        have hc' : Continuous fun p : ℝ × X => (p.1, (P j).move p.1 1 p.2) :=
          continuous_fst.prodMk ((P j).continuous_move.comp
            (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
        simpa using hc'.tendsto (0, x)
      filter_upwards [hf (gt_mem_nhds (one_div_pos.mpr hC)), hf (gt_mem_nhds zero_lt_one),
        ht.eventually (hN i hi x hx)] with p hpc hp1 hk hp he
      rw [pow_succ'] at he
      have he' : ρ ((P j).move p.1 1 p.2) < p.1 ^ N := by
        apply (hC' ..).trans_lt
        refine (mul_lt_mul_of_pos_left he hC).trans_le ?_
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left (by positivity) ((lt_div_iff₀' hC).mp hpc).le).trans
          (pow_le_pow_of_le_one hp.le (le_of_lt hp1) (le_max_left ..))
      obtain ⟨d, hd⟩ := hk hp he'
      have ct : Continuous ((P j).move p.1 1) :=
        (P j).continuous_move.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      refine ⟨d, ((ct.tendsto _).eventually hd).mono ?_⟩
      intro y hy; rw [path]; exact hy

/-- The composite kills some component locally wherever gauge is small.
The component may depend on both input and parameter. -/
lemma path_kill [CompactSpace X] (h : ∀ i, (P i).Adapted D ρ) (hρ : ∀ x, 0 ≤ ρ x)
    {is : List ι} (hc : ∀ x, ∃ i ∈ is, x ∈ (P i).core) :
    ∃ N : ℕ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x,
      ρ x < r ^ N → ∃ d, ∀ᶠ y in 𝓝 x, path P is r 1 y ∈ D d := by
  obtain ⟨N, hN⟩ := path_kill_aux h hρ is
  let E : Set (ℝ × X) := {p | 0 < p.1 → ρ p.2 < p.1 ^ N →
    ∃ d, ∀ᶠ y in 𝓝 p.2, path P is p.1 1 y ∈ D d}
  have he : {(0 : ℝ)} ×ˢ (univ : Set X) ⊆ interior E := by
    rintro ⟨r, x⟩ ⟨(hr : r = 0), -⟩
    subst r
    obtain ⟨i, hi, hx⟩ := hc x
    exact mem_interior_iff_mem_nhds.mpr (hN i hi x hx)
  obtain ⟨u, v, hu, _, hu', hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior he
  refine ⟨N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hu.mem_nhds (hu' rfl))] with r hr hr' x
  exact (show (r, x) ∈ E from interior_subset (huv ⟨hr', hv trivial⟩)) hr

end Crawl

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
