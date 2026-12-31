module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Data.ZMod.Basic

/-!
# Cubical crossing lemma

An elementary parity proof of a cube separation theorem (Brouwer
type obstruction). We give the proof since it's short:

For a sequence of coordinate signs we compute a crossing parity on
unit grid cells. Start with the constant 1. At each step multiply
cell values by the new sign (0 or 1 at the cell's lower corner),
then take cubical coboundary, i.e. sum over faces (all mod 2).
So we maintain the invariant coboundary zero. In particular, a cell
gets parity zero if any one prescribed sign is constant on all its
vertices. For signs respecting their respective coordinate faces
of the large cube, compute total crossing parity by telescoping
(`parity`): we get exactly the lower-dimensional answer on the final
coordinate's positive face. Thus total one; hence some small cell
sees variation in each sign. By compactness as mesh tends to zero,
the closures of the two sides, simultaneously for all coordinates,
share a point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical

set_option autoImplicit false
noncomputable section

open Finset
section
variable {ι : Type*} [DecidableEq ι]

private abbrev Grid (ι : Type*) := ι → ℕ
private abbrev Cochain (ι : Type*) := Finset ι → Grid ι → ZMod 2

private def δ (c : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (c (s.erase i) (x + Pi.single i 1) - c (s.erase i) x)

private theorem δδ (c : Cochain ι) (s : Finset ι) (x : Grid ι) : δ (δ c) s x = 0 := by
  simp only [δ, ← sum_sub_distrib]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    rw [erase_right_comm, add_right_comm x, sub_sub_sub_comm, CharTwo.add_self_eq_zero]
  · rintro ⟨i, j⟩ h _ e
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst e)
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := mem_sigma.mp h
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨Ne.symm hne, hi⟩⟩
  · rintro ⟨i, j⟩ _
    rfl

variable (f : ι → Grid ι → ZMod 2)

/-- Crossing parity, recursively adjoining one sign. -/
private def deg : List ι → Cochain ι
  | []    => fun _ _ => 1
  | i :: is => δ (fun s x => f i x * deg is s x)

private theorem closed (is : List ι) (s : Finset ι) (x : Grid ι) :
    δ (deg f is) s x = 0 := by
  cases is with
  | nil => simp [deg, δ]
  | cons _ _ => rw [deg, δδ]

private def Vertex (s : Finset ι) (x y : Grid ι) : Prop :=
  ∀ j, y j = x j ∨ (j ∈ s ∧ y j = x j + 1)

private theorem deg_zero {is : List ι} {i : ι} (hi : i ∈ is) {s : Finset ι} {x : Grid ι}
    (a : ZMod 2) (h : ∀ y, Vertex s x y → f i y = a) : deg f is s x = 0 := by
  induction is generalizing s x with
  | nil => cases hi
  | cons k is ih =>
    rw [deg]
    rcases List.mem_cons.mp hi with rfl | hi
    · apply Eq.trans (b := a * δ (deg f is) s x) _ (by rw [closed, mul_zero])
      unfold δ; rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      dsimp only
      rw [mul_sub, h x (fun _ => .inl rfl), h]
      intro k
      by_cases e : k = j
      · subst k; exact .inr ⟨hj, by simp⟩
      · exact .inl (by rw [Pi.add_apply, Pi.single_eq_of_ne e, add_zero])
    · apply sum_eq_zero
      intro j hj
      dsimp only
      rw [ih hi, ih hi, mul_zero, mul_zero, sub_zero]
      · intro y hy; apply h
        intro k
        exact (hy k).imp id (fun p => ⟨mem_of_mem_erase p.1, p.2⟩)
      · intro y hy; apply h
        intro k
        by_cases e : k = j
        · subst k; exact .inr ⟨hj, by simpa using hy j⟩
        · have := hy k
          rw [Pi.add_apply, Pi.single_eq_of_ne e, add_zero] at this
          exact this.imp id (fun p => ⟨mem_of_mem_erase p.1, p.2⟩)

variable (N : ℕ)

open Function (update)

/-- Total over a grid of side N in coordinates is, based at x (values of
x on is ignored). -/
private def total : List ι → (Grid ι → ZMod 2) → Grid ι → ZMod 2
  | [], g, x => g x
  | i :: is, g, x => ∑ n ∈ range N, total is g (update x i n)

private theorem total_sum (is : List ι) (s : Finset ι) (g : ι → Grid ι → ZMod 2)
    (x : Grid ι) :
    total N is (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, total N is (g i) x := by
  induction is generalizing x with
  | nil => simp [total]
  | cons _ _ ih => simp_rw [total, ih]; exact sum_comm

private theorem total_zero (is : List ι) (x : Grid ι) :
    total N is (fun _ => 0) x = 0 := by
  induction is generalizing x <;> simp [total, *]

private def diff (g : Grid ι → ZMod 2) (i : ι) (x : Grid ι) :=
  g (x + Pi.single i 1) - g x

private theorem telescopes (g : Grid ι → ZMod 2) {i : ι} {is : List ι} (hi : i ∉ is)
    (x : Grid ι) :
    total N (i :: is) (diff g i) x =
      total N is (fun y => g (update y i N) - g (update y i 0)) x := by
  rw [total]
  induction is generalizing x with
  | nil =>
    simp only [total, diff]
    convert sum_range_sub (fun n => g (update x i n)) N using 2 with n
    rw [show update x i n + Pi.single i 1 = update x i (n + 1) from ?_]
    ext j
    by_cases e : j = i
    · simp [e]
    · rw [Pi.add_apply, Pi.single_eq_of_ne e, add_zero,
        Function.update_of_ne e, Function.update_of_ne e]
  | cons j _ ih =>
    simp only [List.mem_cons, not_or] at hi
    simp_rw [total, Function.update_comm hi.1]
    rw [sum_comm]
    simp_rw [ih hi.2]

private theorem total_update (g : Grid ι → ZMod 2) {i : ι} {is : List ι} (hi : i ∉ is)
    (n : ℕ) (x : Grid ι) :
    total N is (fun y => g (update y i n)) x = total N is g (update x i n) := by
  induction is generalizing x with
  | nil => simp [total]
  | cons _ _ ih =>
    simp only [List.mem_cons, not_or] at hi
    simp_rw [total, ih hi.2, Function.update_comm hi.1]

private theorem total_diff_zero (g : Grid ι → ZMod 2) {i : ι}
    (hz : ∀ x, g (update x i N) = g (update x i 0))
    {is : List ι} (hn : is.Nodup) (hi : i ∈ is) (x : Grid ι) :
    total N is (diff g i) x = 0 := by
  induction is generalizing x with
  | nil => cases hi
  | cons j is ih =>
    rw [List.nodup_cons] at hn
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [telescopes N _ hn.1]; simp_rw [hz, sub_self, total_zero]
    · simp [total, ih hn.2 hi]

variable (lo : ∀ i x, x i = 0 → f i x = 0)
  (hi : ∀ i x, x i = N → f i x = 1)
include lo hi

private theorem parity {is : List ι} (hn : is.Nodup) (x : Grid ι) :
    total N is (deg f is is.toFinset) x = 1 := by
  induction is generalizing x with
  | nil => simp [total, deg]
  | cons i is ih =>
    obtain ⟨hni, hns⟩ := List.nodup_cons.mp hn
    let s := (i :: is).toFinset
    let c (j : ι) (x : Grid ι) := f i x * deg f is (s.erase j) x
    rw [deg]
    change total N _ (fun y => ∑ j ∈ s, diff (c j) j y) _ = _
    rw [total_sum N _ _ (fun j => diff (c j) j)]
    rw [sum_eq_single_of_mem i (by simp [s])]
    · rw [telescopes N _ hni, show (fun y : Grid ι => c i (update y i N) - c i (update y i 0)) =
          (fun y => deg f is is.toFinset (update y i N)) from ?_,
        total_update N _ hni, ih hns]
      funext y
      dsimp only [c, s]
      rw [List.toFinset_cons, erase_insert (by simpa using hni), lo i _ (Function.update_self ..),
        hi i _ (Function.update_self ..), one_mul, zero_mul, sub_zero]
    · intro j hj hne
      rw [show s = (i :: is).toFinset from rfl, List.mem_toFinset] at hj
      refine total_diff_zero N _ ?_ hn hj x
      intro y
      have eq (n : ℕ) (z : Grid ι) (hz : Vertex (s.erase j) (update y j n) z) : z j = n := by
        simpa using hz j
      have hj' := (List.mem_cons.mp hj).resolve_left hne
      dsimp only [c]
      rw [deg_zero f hj' 1 (fun z hz => hi j _ (eq N z hz)),
        deg_zero f hj' 0 (fun z hz => lo j _ (eq 0 z hz)), mul_zero, mul_zero]

private theorem small_cell [Fintype ι] :
    ∃ x, ∀ i a, ∃ y, Vertex univ x y ∧ f i y ≠ a := by
  obtain ⟨x, hx⟩ : ∃ x, deg f univ.toList univ x ≠ 0 := by
    by_contra! h
    have := parity f N lo hi (nodup_toList univ) 0
    rw [toList_toFinset, show deg f univ.toList univ = (fun _ => 0) by exact funext h,
      total_zero] at this
    exact zero_ne_one this
  refine ⟨x, fun i a => ?_⟩
  by_contra! h
  exact hx (deg_zero f (by simp : i ∈ univ.toList) a h)

end
open Set Filter Topology

/-- Cube separation: for arbitrary signs (here specified by two
overlapping sets), respecting the opposite faces, there is a point
in the closure of all sides. -/
public theorem crossing {ι : Type*} [Finite ι] (L R : ι → Set (ι → ℝ))
    (hL : ∀ i, ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, x i = 0 → x ∈ L i)
    (hR : ∀ i, ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, x i = 1 → x ∈ R i)
    (h : ∀ i, ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, x ∈ L i ∨ x ∈ R i) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i, x ∈ closure (L i) ∧ x ∈ closure (R i) := by
  classical
  let := Fintype.ofFinite ι
  let r (n : ℕ) (x : Grid ι) (i : ι) : ℝ := min ((x i : ℝ) / (n + 1)) 1
  have hp (n : ℕ) : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos n.cast_nonneg one_pos
  have hr (n : ℕ) (x : Grid ι) : r n x ∈ Set.Icc (0 : ι → ℝ) 1 :=
    ⟨fun i => le_min (div_nonneg (x i).cast_nonneg (hp n).le) zero_le_one, fun i => min_le_right _ _⟩
  let f (n : ℕ) (i : ι) (x : Grid ι) : ZMod 2 :=
    if r n x ∈ L i ∧ r n x i ≠ 1 then 0 else 1
  have lo n i (x : Grid ι) (hx : x i = 0) : f n i x = 0 := by
    have he : r n x i = 0 := by simp [r, hx]
    exact ite_eq_left ⟨hL i _ (hr n x) he, he ▸ zero_ne_one⟩
  have hi n i (x : Grid ι) (hx : x i = n + 1) : f n i x = 1 := by
    have he : r n x i = 1 := by simp [r, hx, div_self (hp n).ne']
    exact ite_eq_right (fun h => h.2 he)
  choose x hx using fun n => small_cell (f n) (n + 1) (lo n) (hi n)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => hr n (x n))
  refine ⟨z, hz, fun i => ?_⟩
  have both (s : Set (ι → ℝ)) (a : ZMod 2)
      (hs : ∀ n y, f n i y ≠ a → r n y ∈ s) : z ∈ closure s := by
    choose y hyv hy using fun n => hx n i a
    refine mem_closure_of_tendsto (b := atTop) ?_
      (Eventually.of_forall (fun k => hs (φ k) _ (hy _)))
    refine tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp hlim j).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    intro k
    rw [Real.dist_eq]
    let n := φ k
    apply le_trans (abs_min_sub_min_le_max ..)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div,
      abs_of_pos (hp n)]
    apply div_le_div_of_nonneg_right _ (hp n).le
    change |(x n j : ℝ) - (y n j : ℝ)| ≤ 1
    rcases hyv n j with h | ⟨_, h⟩ <;> simp [h]
  constructor
  · refine both _ 1 (fun n y hne => ?_)
    by_contra h
    exact hne (ite_eq_right (fun a => h a.1))
  · refine both _ 0 (fun n y hne => ?_)
    by_cases e : r n y i = 1
    · exact hR i _ (hr n y) e
    · exact (h i _ (hr n y)).resolve_left (fun a => hne (ite_eq_left ⟨a, e⟩))

/-- Brouwer fixed point theorem for maps with bounded range. -/
public theorem exists_fixed_of_isBounded_range {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Continuous f)
    (h : Bornology.IsBounded (Set.range f)) : ∃ x, f x = x := by
  obtain ⟨a, ha⟩ := h.subset_closedBall 0
  have bound (i : ι) (x : ι → ℝ) : -a ≤ f x i ∧ f x i ≤ a := by
    rw [← abs_le, ← Real.norm_eq_abs]
    have := Metric.mem_closedBall.mp (ha (mem_range_self x))
    rw [dist_zero_right] at this
    exact (norm_le_pi_norm (f x) i).trans this
  let g (x : ι → ℝ) (i : ι) := x i * (a + a) - a
  have gc : Continuous g := continuous_pi fun i =>
    ((continuous_apply i).mul continuous_const).sub continuous_const
  have c (i : ι) : Continuous (fun x => f (g x) i) := (continuous_apply i).comp (hf.comp gc)
  have d (i : ι) : Continuous (fun x => g x i) := (continuous_apply i).comp gc
  let L (i : ι) := {x | g x i ≤ f (g x) i}
  let R (i : ι) := {x | f (g x) i ≤ g x i}
  have cl (i) : IsClosed (L i) := isClosed_le (d i) (c i)
  have cr (i) : IsClosed (R i) := isClosed_le (c i) (d i)
  have left i (x : ι → ℝ) (hxi : x i = 0) : x ∈ L i := by
    have e : g x i = -a := by simp [g, hxi]
    exact e.le.trans (bound i (g x)).1
  have right i (x : ι → ℝ) (hxi : x i = 1) : x ∈ R i := by
    have e : g x i = a := by simp [g, hxi]
    exact (bound i (g x)).2.trans e.ge
  obtain ⟨x, _, hx⟩ := crossing L R (fun i x _ => left i x) (fun i x _ => right i x)
    (fun i x _ => le_total (g x i) (f (g x) i))
  refine ⟨g x, ?_⟩
  funext i
  have := hx i
  rw [(cl i).closure_eq, (cr i).closure_eq] at this
  exact le_antisymm this.2 this.1

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical
