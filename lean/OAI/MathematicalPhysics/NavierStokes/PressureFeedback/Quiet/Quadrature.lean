module

public import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Positive one-dimensional quadrature

Part of the quiet-ball lemma (Paper III RX.u).
See `FTCRule.nonempty`. We start with a real-rule argument here;
we really need **positive** weights with upper and lower bounds.
Then we can upgrade as in the Tate library (polynomial exactness →
Tate exactness → Disc exactness by composite rule).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField
open scoped FastCol Topology

section
/-!
## Keeping tally

A summed value for a poly-sized number of terms. In particular, linear combinations
don't need fresh NI hypotheses.
-/

variable [Scale] {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]

def total (m : Hyper ℕ) (f : Hyper ℕ → E) : E :=
  m.range.sum f

/-- Total with NI summands. -/
structure Tally (m : Hyper ℕ) (f : Hyper ℕ → E) (x : E) : Prop where
  size : m.Poly
  ni : NearlyInternalOn f (Iio m)
  eq : total m f = x

variable {m n : Hyper ℕ} {f g : Hyper ℕ → E} {x y : E}

omit [Scale] in
lemma range_carr (m : Hyper ℕ) : m.range.carrier = Iio m :=
  Set.ext fun _ => Hyper.mem_range

lemma tally_total (hm : m.Poly) (hf : NearlyInternalOn f (Iio m)) :
    Tally m f (total m f) := ⟨hm, hf, rfl⟩

namespace Tally

lemma unique (h : Tally m f x) (k : Tally m f y) : x = y :=
  h.eq.symm.trans k.eq

lemma congr (h : Tally m f x) (he : ∀ i < m, f i = g i) : Tally m g x :=
  ⟨h.size, h.ni.congr (fun i hi => (he i hi).symm),
    (Hyper.sum_congr h.size.card_range (fun i hi => (he i (Hyper.mem_range.mp hi)).symm)).trans h.eq⟩

lemma carr (h : Tally m f x) : NearlyInternalOn f m.range.carrier := by rw [range_carr]; exact h.ni

variable [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

lemma zero (hm : m.Poly) : Tally m (fun _ => 0) (0 : E) :=
  ⟨hm, .const _, Hyper.sum_zero hm.card_range⟩

lemma add (h : Tally m f x) (k : Tally m g y) : Tally m (fun i => f i + g i) (x + y) :=
  ⟨h.size, h.ni.add k.ni, (Hyper.sum_add h.size.card_range h.carr k.carr).trans
    (congrArg₂ (· + ·) h.eq k.eq)⟩

lemma sub (h : Tally m f x) (k : Tally m g y) : Tally m (fun i => f i - g i) (x - y) :=
  ⟨h.size, h.ni.sub k.ni, (Hyper.sum_sub h.size.card_range h.carr k.carr).trans
    (congrArg₂ (· - ·) h.eq k.eq)⟩

lemma map {D : Type} {D₀ : ℕ → Type} [Model D D₀] [NormedAddCommGroup D]
    [NormedSpace 𝓡 D] [ModelVectorSpace D D₀] (h : Tally m f x) (g : E → D)
    (hg : NearlyInternal g) (hl : ∀ x y, g (x - y) = g x - g y) :
    Tally m (fun i => g (f i)) (g x) :=
  ⟨h.size, hg.comp h.ni (mapsTo_univ ..),
    (Hyper.sum_map h.size.card_range h.carr hg hl).trans (congrArg g h.eq)⟩

lemma smul (h : Tally m f x) (c : 𝓡) : Tally m (fun i => c • f i) (c • x) :=
  h.map _ ((NearlyInternalOn.const c).smul .id) (smul_sub c)

lemma telescope (hm : m.Poly) (hf : NearlyInternalOn f (Iic m)) :
    Tally m (fun i => f (i + 1) - f i) (f m - f 0) :=
  ⟨hm, (hf.comp (show NearlyInternalOn (· + 1) (Iio m) by ni_hyper)
    (fun _ => Hyper.hsucc_le)).sub
    (hf.mono Iio_subset_Iic_self), Hyper.sum_range_sub hm hf⟩

lemma pop (h : Tally (m + 1) f x) : Tally m f (x - f m) := by
  have le := (lt_add_one m).le
  have hm := h.size.mono le
  exact ⟨hm, h.ni.mono (Iio_subset_Iio le),
    eq_sub_iff_add_eq.mpr ((Hyper.sum_range_succ hm h.carr).symm.trans h.eq)⟩

lemma one_term (h : Tally 1 f x) : f 0 = x := by
  have h₀ : Tally (0 + 1) f x := by rwa [zero_add]
  have e := h₀.pop.eq.symm
  rw [total, Hyper.sum_range_zero] at e
  exact (sub_eq_zero.mp e).symm

lemma two_terms (h : Tally 2 f x) : f 0 + f 1 = x :=
  eq_sub_iff_add_eq.mp ((show Tally (1 + 1) f x by rwa [one_add_one_eq_two]).pop.one_term)

end Tally

/-! ### Rectangular blocks -/

section
omit [Scale]
variable {i j : Hyper ℕ}

def pair (n i j : Hyper ℕ) := i * n + j

def slotMod (n i : Hyper ℕ) := ⌜↧i % ↧n⌝

lemma div_slot (hi : i < m * n) : i / n < m := by
  transfer k [hi]
  exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hi))).mpr hi

lemma mod_slot (hi : i < m * n) : slotMod n i < n := by
  unfold slotMod
  transfer k [hi]
  exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hi))

lemma div_pair (hj : j < n) : pair n i j / n = i := by
  unfold pair
  transfer k [hj]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

lemma mod_pair (hj : j < n) : slotMod n (pair n i j) = j := by
  unfold slotMod
  unfold pair
  transfer k [hj]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

end

variable [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

lemma tally_rows (hm : m.Poly) (hn : n.Poly) (hf : NearlyInternalOn f (Iio (m * n))) :
    Tally m (fun i => total n (fun j => f (pair n i j))) (total (m * n) f) := by
  let g i := total (i * n) f
  have bound {i} (hi : i ≤ m) : i * n ≤ m * n := by
    transfer k [hi]; exact Nat.mul_le_mul_right _ hi
  have hg : NearlyInternalOn g (Iic m) := by
    refine NearlyInternalOn.hyperSum_var (by ni_hyper)
      (fun _ hi => ((hm.mono hi).mul hn).card_range) ?_
    exact hf.comp NearlyInternalOn.id.snd (fun _ h => (Hyper.mem_range.mp h.2).trans_le (bound h.1))
  have tel := Tally.telescope hm hg
  have hz : g 0 = 0 := by simp [g, total]
  rw [hz, sub_zero] at tel
  refine tel.congr fun i hi => ?_
  unfold g
  rw [add_mul, one_mul, sub_eq_iff_eq_add', total, total, total]
  refine Hyper.sum_range_add ((hm.mono hi.le).mul hn) hn (hf.mono ?_)
  rw [range_carr]
  exact Iio_subset_Iio (by simpa [add_mul] using bound (Hyper.hsucc_le hi))

lemma tally_by_rows (hm : m.Poly) (hn : n.Poly) (hf : NearlyInternalOn f (Iio (m * n)))
    (hg : Tally m g x)
    (h : ∀ i < m, Tally n (fun j => f (pair n i j)) (g i)) :
    Tally (m * n) f x :=
  ⟨hm.mul hn, hf, ((tally_rows hm hn hf).congr (fun i hi => (h i hi).eq)).unique hg⟩

end

section
/-!
## Positive interior moment quadrature

Zero belongs to the convex hull of derivative-minus-slope vectors
on the open interval: every nonzero direction in their span sees
a strictly negative component somewhere.
-/

section
open Set Metric Filter
open scoped RealInnerProductSpace Topology

private lemma hull_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hne : s.Nonempty)
    (h : ∀ u : E, (∀ x ∈ s, 0 ≤ ⟪u, x⟫) → ∀ x ∈ s, ⟪u, x⟫ = 0) :
    (0 : E) ∈ convexHull ℝ s := by
  let V := Submodule.span ℝ s
  have comp := (isCompact_sphere (0 : E) 1).inter_right V.closed_of_finiteDimensional
  have cov : sphere 0 1 ∩ (V : Set E) ⊆ ⋃ x ∈ s, {u | ⟪u, x⟫ < 0} := by
    rintro u ⟨hu, hv⟩
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    by_contra! bad
    have e : V ≤ LinearMap.ker (innerSL ℝ u).toLinearMap :=
      Submodule.span_le.mpr fun _ hx => h u bad _ hx
    have z : ⟪u, u⟫ = 0 := e hv
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hu, one_pow] at z
    exact one_ne_zero z
  -- Only finitely many vectors needed to witness the strict negativity.
  obtain ⟨b, hb, fin, cov⟩ := comp.elim_finite_subcover_image
    (fun _ _ => isOpen_lt (continuous_id.inner continuous_const) continuous_const) cov
  obtain ⟨a, ha⟩ := hne
  have sub := convexHull_mono (𝕜 := ℝ) (insert_subset ha hb)
  have inc := subset_convexHull ℝ (insert a b)
  obtain ⟨u, hu, e⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨a, inc (mem_insert _ _)⟩ ((fin.insert a).isCompact_convexHull ℝ).isComplete
    (convex_convexHull ..) 0
  by_cases hz : u = 0
  · exact hz ▸ sub hu
  -- If zero missed the finite hull, that hull's closest vector would be a bad direction.
  have hv : u ∈ V := convexHull_min Submodule.subset_span V.convex (sub hu)
  have pos := norm_pos_iff.mpr hz
  have one : ‖u‖⁻¹ • u ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ pos.ne']
  obtain ⟨x, hx, neg⟩ := mem_iUnion₂.mp (cov ⟨one, V.smul_mem _ hv⟩)
  apply False.elim (not_le.mpr (show ⟪‖u‖⁻¹ • u, x⟫ < 0 from neg) ?_)
  rw [real_inner_smul_left]
  have j := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ..) hu).mp e x
    (inc (mem_insert_of_mem _ hx))
  rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg] at j
  exact mul_nonneg (by positivity) (real_inner_self_nonneg.trans j)

private lemma flat {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x) (e : f 1 = f 0)
    (h : ∀ x ∈ Ioo 0 1, 0 ≤ g x) {x} (hx : x ∈ Ioo 0 1) : g x = 0 := by
  have m : MonotoneOn f (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) (by rwa [interior_Icc])
  refine (d x).unique ((hasDerivAt_const x (f 0)).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact le_antisymm ((m hy ⟨by simp, le_rfl⟩ hy.2).trans_eq e) (m (by simp) hy hy.1)

private noncomputable def curve (n : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => (↑(k.val + 1) : ℝ) * x ^ k.val - 1)

private lemma moment (n : ℕ) :
    0 ∈ convexHull ℝ (curve n '' Ioo 0 1) := by
  refine hull_zero ((nonempty_Ioo.mpr zero_lt_one).image _) ?_
  rintro u hu _ ⟨x, hx, rfl⟩
  let F (k : Fin n) (t : ℝ) := u k * (t ^ (k.val + 1) - t)
  have d (t) : HasDerivAt (∑ k, F k) ⟪u, curve n t⟫ t := by
    rw [PiLp.inner_apply]
    refine HasDerivAt.sum fun k _ => ?_
    rw [Real.inner_apply]
    exact ((hasDerivAt_pow (k.val + 1) _).sub (hasDerivAt_id' t)).const_mul _
  refine flat d ?_ (fun _ h => hu _ (mem_image_of_mem _ h)) hx
  simp [F]

end

/-- A quadrature on [0,1] with positive weights and interior nodes,
exact for monomials of degree < n. -/
structure PositiveRule (n : ℕ) where
  m : ℕ
  node : ℕ → ℝ
  weight : ℕ → ℝ
  pos : 0 < m
  interior {i} : i < m → 0 < node i ∧ node i < 1
  good {i} : i < m → 0 < weight i
  exact_moment (k : ℕ) : k < n →
    ∑ i ∈ Finset.range m, weight i * (↑(k + 1) * node i ^ k) = 1

theorem PositiveRule.exists_rule (n : ℕ) : Nonempty (PositiveRule n) := by
  obtain ⟨ι, _, z, w, hz, -, hw, sum, total⟩ := eq_pos_convex_span_of_mem_convexHull (moment n)
  choose x hx he using fun i => hz (Set.mem_range_self i)
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  have hp : 0 < m := Fintype.card_pos_iff.mpr (by
    by_contra! h; simp at sum)
  let read (i : ℕ) := e ⟨i % m, Nat.mod_lt _ hp⟩
  refine ⟨⟨m, x ∘ read, w ∘ read, hp, fun _ => hx _, fun _ => hw _, fun k hk => ?_⟩⟩
  let f i := w i * (↑(k + 1) * x i ^ k)
  rw [← Fin.sum_univ_eq_sum_range]
  trans ∑ i, f (e i)
  · exact Finset.sum_congr rfl fun i _ => congrArg f (congrArg e (Fin.ext (Nat.mod_eq_of_lt i.isLt)))
  rw [e.sum_comp, ← sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  replace total := congrArg (EuclideanSpace.proj ⟨k, hk⟩) total
  rw [map_sum, map_zero] at total
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) total
  rw [map_smul, smul_eq_mul, ← he]
  exact (mul_sub_one ..).symm

end

section
/-!
## A positive interior quadrature at the sharp scale

Subpower many nodes; exact FTC for restricted analytic inputs on the unit disc.
-/

variable [Scale]

/-- Positive with a minimum sharp norm. -/
structure Solid (c : ℝ) (x : 𝓡) : Prop where
  pos : 0 < x
  le : c ≤ ‖x‖

lemma Solid.of_le {c x y} (hx : Solid c x) (h : x ≤ y) : Solid c y :=
  ⟨hx.pos.trans_le h, hx.le.trans (norm_mono hx.pos.le h)⟩

/-- A one-dimensional quadrature with "grain" c. -/
structure Rule (c : ℝ) where
  m : Hyper ℕ
  pos : 0 < m
  size : m.Poly
  count : c * ‖m.colNat‖ ≤ 1
  node : Hyper ℕ → 𝓡
  weight : Hyper ℕ → 𝓡
  ni_node : NearlyInternalOn node (Iio m)
  ni_weight : NearlyInternalOn weight (Iio m)
  left ⦃i⦄ : i < m → Solid c (node i)
  right ⦃i⦄ : i < m → Solid c (1 - node i)
  low ⦃i⦄ : i < m → Solid c (weight i)
  high ⦃i⦄ : i < m → ‖weight i‖ ≤ c

/-- Exact on derivatives of Tate functions. -/
structure TateRule extends Rule 1 where
  moment (k : ℕ) :
    total m (fun i => weight i * (↑(k + 1) * node i ^ k)) = 1

section
open Hyper

private def rule (n) := (PositiveRule.exists_rule n).some
private def count (n : Hyper ℕ) := ⌜(rule ↧n).m⌝
private def x (n i : Hyper ℕ) := ⌜(rule ↧n).node ↧i⌝
private def w (n i : Hyper ℕ) := ⌜(rule ↧n).weight ↧i⌝

private def Mild (y : Hyper ℝ) := y.Slow ∧ y⁻¹.Slow

-- Closed constraints keeping all costs subpower as we take a rule of infinite degree.
private def Gentle (n) :=
  (count n).Small ∧
  ∀ i < count n, Mild (x n i) ∧ Mild (1 - x n i) ∧ Mild (w n i)

private lemma gentle_std (k) : Gentle (std k) := by
  have e : count (std k) = std (rule k).m := by transfer i; rfl
  have h (y : ℝ) : Mild (std y) := by
    have z : (std y)⁻¹ = std y⁻¹ := by transfer i; rfl
    exact ⟨slow_std y, z.symm ▸ slow_std _⟩
  unfold Gentle
  rw [e]
  refine ⟨small_std _, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := std_of_le_std hi.le
  have a : x (std k) (std j) = std ((rule k).node j) := by transfer i; rfl
  have b : w (std k) (std j) = std ((rule k).weight j) := by transfer i; rfl
  have c (y : ℝ) : 1 - std y = std (1 - y) := by transfer i; rfl
  rw [a, b, c]
  exact ⟨h _, h _, h _⟩

private lemma gentle_big : ∃ n, Gentle n ∧ n.Big := by
  have h : Closed Gentle := by hyper_closed
  obtain ⟨k, hk, hg⟩ := overspill h gentle_std
  exact ⟨Hyper.mk k, hg, hk⟩

private lemma h_one : ProjectsTo 1 (1 : 𝓡) :=
  projectsTo_mk.mpr Represents.one

private lemma solid {y} (h : Mild y) (hy : 0 < y) : Solid 1 y.col := by
  have e : y.col * (y⁻¹).col = 1 := by
    rw [← h.1.moderate.col_mul h.2.moderate, mul_inv_cancel₀ hy.ne', h_one.col]
  have j : 1 ≤ ‖y.col‖ := by
    conv_lhs => rw [← norm_one (α := 𝓡), ← e, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h.2.norm_col
  exact ⟨lt_of_le_of_ne (h.1.moderate.col_nonneg hy.le)
    (norm_pos_iff.mp (zero_lt_one.trans_le j)).symm, j⟩

private lemma moments {n} (h : Gentle n) (k : ℕ) (hk : std k < n) :
    total (count n) (fun i => (w n i).col * (↑(k + 1) * (x n i).col ^ k)) = 1 := by
  let F := ⌜fun i => (rule ↧n).weight i * (↑(k + 1) * (rule ↧n).node i ^ k)⌝
  have hf (i) (hi : i ∈ (count n).range) :
      ProjectsTo (F.app i) ((w n i).col * (↑(k + 1) * (x n i).col ^ k)) := by
    have : F.app i = w n i * (std (↑(k + 1) : ℝ) * x n i ^ k) := by transfer j; rfl
    rw [this]
    have g := h.2 i (mem_range.mp hi)
    exact g.2.2.1.moderate.represents.mul ((projectsTo_mk.mpr (Represents.natCast _)).mul
      (g.1.1.moderate.represents.pow k))
  rw [total, ← (projectsTo_sum h.1.poly.card_range hf).col]
  refine Eq.trans (congrArg col ?_) h_one.col
  transfer j [hk]
  exact PositiveRule.exact_moment _ _ hk

lemma TateRule.nonempty : Nonempty TateRule := by
  obtain ⟨n, h, b⟩ := gentle_big
  have hn := h.1
  have hx {i} (hi : i < count n) := (h.2 i hi).1
  have hw {i} (hi : i < count n) := (h.2 i hi).2.2
  refine ⟨{
    m := count n
    pos := by transfer j; exact PositiveRule.pos _
    size := hn.poly
    count := by rw [one_mul]; exact hn.norm_colNat_le
    node := fun i => (x n i).col
    weight := fun i => (w n i).col
    ni_node := NearlyInternalOn.hcol (by ni_hyper) (fun _ hi => (hx hi).1.moderate)
    ni_weight := NearlyInternalOn.hcol (by ni_hyper) (fun _ hi => (hw hi).1.moderate)
    left := ?_
    right := ?_
    low := ?_
    high := fun _ hi => (hw hi).1.norm_col
    moment := fun k => moments h k (b.gt k)
  }⟩
  · intro i hi
    apply solid (hx hi)
    transfer j [hi]
    exact (PositiveRule.interior _ hi).1
  · intro i hi
    rw [← (h_one.sub (hx hi).1.moderate.represents).col]
    apply solid (h.2 i hi).2.1
    transfer j [hi]
    exact sub_pos.mpr (PositiveRule.interior _ hi).2
  · intro i hi
    apply solid (hw hi)
    transfer j [hi]
    exact PositiveRule.good _ hi

end

namespace TateRule

variable (p : TateRule) {f : 𝓡 → 𝓡}

private def apply (f : 𝓡 → 𝓡) :=
  total p.m (fun i => p.weight i * deriv f (p.node i))

lemma count_eq : ‖p.m.colNat‖ = 1 :=
  le_antisymm (by simpa using p.count) (p.size.one_le_norm_colNat p.pos)

lemma unit {i} (hi : i < p.m) : ‖p.node i‖ ≤ 1 :=
  (norm_mono (p.left hi).pos.le (sub_pos.mp (p.right hi).pos).le).trans norm_one.le

private lemma tally (hf : IsTate f) :
    Tally p.m (fun i => p.weight i * deriv f (p.node i)) (p.apply f) :=
  tally_total p.size (p.ni_weight.mul (hf.deriv.niOn_unit.comp p.ni_node (fun _ => p.unit)))

private lemma linear : Quad.BoundedLinear p.apply where
  add hf hg := by
    refine (((p.tally hf).add (p.tally hg)).congr ?_).eq
    intro i hi
    rw [deriv_fun_add (hf.differentiableAt (p.unit hi)) (hg.differentiableAt (p.unit hi)), mul_add]
  smul r _ hf := by
    refine (((p.tally hf).smul r).congr ?_).eq
    intro i hi
    rw [deriv_const_mul _ (hf.differentiableAt (p.unit hi)), mul_left_comm, smul_eq_mul]
  bound hf M h := by
    refine (Hyper.norm_sum_le p.size.card_range (p.tally hf).carr (r := M) ?_).trans ?_
    · intro i hi
      rw [Hyper.mem_range] at hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (p.high hi)).trans (hf.norm_deriv_le h (p.unit hi))
    · rw [Hyper.card_range, p.count_eq, one_mul]

private lemma diff : Quad.BoundedLinear (fun f => f 1 - f 0) where
  add _ _ := add_sub_add_comm ..
  smul r _ _ := (mul_sub r ..).symm
  bound _ _ h := by
    rw [sub_eq_add_neg]
    refine (norm_add_le_max ..).trans (max_le (h _ norm_one.le) ?_)
    rw [norm_neg]
    exact h _ (by simp)

/-- Exact on restricted analytic functions. -/
lemma exactTate (hf : IsTate f) :
    Tally p.m (fun i => p.weight i * deriv f (p.node i)) (f 1 - f 0) := by
  have e : p.apply f = f 1 - f 0 := by
    refine p.linear.ext diff ?_ hf
    rintro (_ | k)
    · simp [apply, total, Hyper.sum_zero p.size.card_range]
    · simp_rw [apply, deriv_pow_field, Nat.add_sub_cancel]
      rw [p.moment, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  exact e ▸ p.tally hf

end TateRule

end

section
/-!
## Positive quadrature with small power costs

Composite version. Exact FTC on unit-rate inputs, using restricted analytic
quadrature on each cell.
-/

variable [Scale]

/-- Exact on derivatives of NI functions possessing unit-cost local
disc estimates at unit width (also require NI derivative). -/
structure FTCRule (c : ℝ) extends Rule c where
  many : 1 < m
  ftc {f g : 𝓡 → 𝓡} : NearlyInternal f → NearlyInternal g → (∀ t, HasDerivAt f (g t) t) →
    (∀ t, BDisc (fun z => f (t + z)) 1) →
    Tally m (fun i => weight i * g (node i)) (f 1 - f 0)

variable {c : ℝ}

namespace FTCRule

/-- Data for constructing the composite rule from a Tate rule. -/
structure Composite (c : ℝ) where
  p : TateRule
  n : Hyper ℕ
  size : n.Poly
  pos : 0 < n
  norm : ‖n.colNat‖ = c⁻¹
  lo : 0 < c
  hi : c < 1

namespace Composite
variable (b : Composite c)

private def d := b.n.colNat⁻¹
private def t (i : Hyper ℕ) := b.d * i.colNat

private theorem cp : 0 < b.n.colNat :=
  b.size.colNat_pos b.pos

private theorem norm_d : ‖b.d‖ = c := by rw [d, norm_inv, b.norm, inv_inv]

private theorem pos_d : 0 < b.d := inv_pos.mpr b.cp

private theorem piece {x} (h : Solid 1 x) : Solid c (b.d * x) :=
  ⟨mul_pos b.pos_d h.pos, by rw [norm_mul, b.norm_d]; exact le_mul_of_one_le_right b.lo.le h.le⟩

private theorem ni : NearlyInternalOn b.t (Iic b.n) :=
  (NearlyInternalOn.const b.d).mul
    (NearlyInternalOn.colNat NearlyInternalOn.id (fun _ hi => b.size.mono hi))

private theorem last : b.t b.n = 1 :=
  inv_mul_cancel₀ b.cp.ne'

private theorem mem {i} (hi : i ≤ b.n) : b.t i ∈ Icc 0 1 := by
  refine ⟨mul_nonneg b.pos_d.le (b.size.mono hi).colNat_nonneg, ?_⟩
  rw [← b.last]
  exact mul_le_mul_of_nonneg_left (b.size.colNat_mono hi) b.pos_d.le

private theorem step {i} (hi : i < b.n) : b.t (i + 1) = b.t i + b.d := by
  rw [t, (b.size.mono hi.le).colNat_succ, mul_add_one, t]

private theorem many : 1 < b.n * b.p.m := by
  have hn : 1 < b.n := by
    by_contra! h
    have e := (Hyper.small_one.mono h).norm_colNat_le
    rw [b.norm] at e
    exact ((one_lt_inv₀ b.lo).mpr b.hi).not_ge e
  have hp := b.p.pos
  transfer i [hn, hp]
  exact hn.trans_le (Nat.le_mul_of_pos_right _ hp)

private def rows : Rule c where
  m := b.n * b.p.m
  pos := lt_trans (by transfer i; omega) b.many
  size := b.size.mul b.p.size
  count := by
    rw [b.size.colNat_mul b.p.size, norm_mul, b.p.count_eq, b.norm, mul_one, mul_inv_cancel₀ b.lo.ne']
  node k := b.t (k / b.p.m) + b.d * b.p.node (slotMod b.p.m k)
  weight k := b.d * b.p.weight (slotMod b.p.m k)
  ni_node := (b.ni.comp (by ni_hyper) (fun _ h => (div_slot h).le)).add
    ((NearlyInternalOn.const b.d).mul (b.p.ni_node.comp (by ni_hyper) (fun _ => mod_slot)))
  ni_weight := (NearlyInternalOn.const b.d).mul (b.p.ni_weight.comp (by ni_hyper) (fun _ => mod_slot))
  left _ hk := (b.piece (b.p.left (mod_slot hk))).of_le
    (le_add_of_nonneg_left (b.mem (div_slot hk).le).1)
  right _ hk := by
    have hi := div_slot hk
    apply (b.piece (b.p.right (mod_slot hk))).of_le
    rw [mul_sub, mul_one, sub_add_eq_sub_sub, sub_le_sub_iff_right, le_sub_iff_add_le', ← b.step hi]
    exact (b.mem (Hyper.hsucc_le hi)).2
  low _ hk := b.piece (b.p.low (mod_slot hk))
  high _ hk := by
    rw [norm_mul, b.norm_d]
    exact mul_le_of_le_one_right b.lo.le (b.p.high (mod_slot hk))

include b in
private theorem assemble : Nonempty (FTCRule c) := by
  refine ⟨⟨b.rows, b.many, ?_⟩⟩
  intro f g hf hg hd ht
  have tel := Tally.telescope b.size (hf.after b.ni)
  rw [b.last, show b.t 0 = 0 by simp [t]] at tel
  refine tally_by_rows b.size b.p.size
    (b.rows.ni_weight.mul (hg.after b.rows.ni_node)) tel ?_
  intro i hi
  have j := b.p.exactTate ((ht (b.t i)).tate (b.norm_d.trans_lt b.hi))
  rw [mul_one, mul_zero, add_zero] at j
  rw [b.step hi]
  refine j.congr fun k hk => ?_
  simp only [rows, mod_pair hk, div_pair hk]
  rw [mul_comm b.d (b.p.weight k), mul_assoc]
  refine congrArg _ ?_
  have h : HasDerivAt (fun x => b.t i + b.d * x) b.d (b.p.node k) := by
    simpa using ((hasDerivAt_id' (b.p.node k)).const_mul b.d).const_add (b.t i)
  exact ((hd _).scomp _ h).deriv

end Composite

theorem nonempty (lo : 0 < c) (hi : c < 1) : Nonempty (FTCRule c) := by
  obtain ⟨n, hn, s, e⟩ := Hyper.exists_poly_colNat_norm ((one_lt_inv₀ lo).mpr hi).le
  exact Composite.assemble ⟨TateRule.nonempty.some, n, s, hn, e, lo, hi⟩

lemma vector (q : FTCRule c) {f g : 𝓡 → AsymptoticVector3}
    (hf : RegularOn f univ) (hd : ∀ t, HasDerivAt f (g t) t)
    (ht : ∀ t, BDisc (fun z => f (t + z)) 1) :
    Tally q.m (fun i => q.weight i • g (q.node i)) (f 1 - f 0) := by
  have ng : NearlyInternal g := (hf.cd uniqueDiffOn_univ 1).ni.congr fun t _ => by
    exact (dirDerivWithin_of_hasDerivAt (hd t)).symm
  have n := q.ni_weight.smul (ng.after q.ni_node)
  refine ⟨q.size, n, ?_⟩
  funext i
  have h := q.ftc (hf.ni.apply i) (ng.apply i)
    (fun t => hasDerivAt_pi.mp (hd t) i) (fun t => (ht t).apply i)
  exact ((tally_total q.size n).map _ (.eval i) (fun _ _ => rfl)).unique h

end FTCRule

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
