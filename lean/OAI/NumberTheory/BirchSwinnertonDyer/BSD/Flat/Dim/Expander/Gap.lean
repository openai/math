module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander.Average
import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Bus

/-!
## Strict quadrilateral gap for binary matrices

For any allowed geometry on a finite elementary abelian 2-group, the mean
squared length `cost` of a translation is subadditive. Equality implies
that in every corresponding rectangle, opposite edges have equal length.

Now work with b-by-b binary matrices. A board is the array of matrix
units, modified by row/column additions. Thus it is a basis of rank-one
generators (we will not need this formally). We want a strict improvement
to subadditivity, averaged over boards, for the cost of sums along the
diagonal.

Suppose equality, so that costs always add along the diagonal of every board.

* Considering 2-by-2 rectangles and applying elementary operations, we
  get that all the entries of a board have equal cost.
* For a translation by a proper subsum along the diagonal of the basic board,
  its length is invariant under complementary translations, by quadrilateral
  equality. Varying just one outside row and column gives enough complementary
  translations to span; thus its length is constant.

This produces the forbidden cube. Compactness finishes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
open Finset

class BinaryAdd (G : Type) [AddCommGroup G] : Prop where
  double (x : G) : x + x = 0

export BinaryAdd (double)

theorem double_left {G : Type} [AddCommGroup G] [BinaryAdd G] (x y : G) :
    x + (x + y) = y := by rw [← add_assoc, double, zero_add]

theorem double_right {G : Type} [AddCommGroup G] [BinaryAdd G] (x y : G) :
    x + y + y = x := by rw [add_assoc, double, add_zero]

abbrev Bin := ZMod 2

theorem bin_cases (x : Bin) : x = 0 ∨ x = 1 := by
  revert x
  decide +kernel

instance : BinaryAdd Bin := ⟨by decide +kernel⟩

instance {I G : Type} [AddCommGroup G] [BinaryAdd G] : BinaryAdd (I → G) :=
  ⟨fun _ => funext fun _ => double _⟩

section
variable {G : Type} [AddCommGroup G] [Finite G]

def cost (d : G → G → ℝ) (u : G) : ℝ :=
  av fun x => d x (x + u) ^ 2

theorem cost_nonneg (d : G → G → ℝ) (u : G) : 0 ≤ cost d u :=
  le_av fun _ => sq_nonneg _

variable {d : G → G → ℝ}

theorem cost_zero (hd : Allowed d) : cost d 0 = 0 := by simp [cost, hd.self]

variable [BinaryAdd G]

private theorem cost_quad (hd : Allowed d) (u v : G) :
    cost d (u+v) + cost d (u+v) +
      (av fun x => (d x (x+u) - d (x+v) (x+v+u)) ^ 2) ≤
      cost d v + cost d v + cost d u + cost d u := by
  obtain ⟨Y, _, _, _, _, f, hf⟩ := hd.realize
  have point (x : G) :
      d x (x+(u+v)) ^ 2 + d (x+u) (x+u+(u+v)) ^ 2 +
          (d x (x+u) - d (x+v) (x+v+u)) ^ 2 ≤
        d (x+u) (x+u+v) ^ 2 + d x (x+v) ^ 2 + d x (x+u) ^ 2 + d (x+v) (x+v+u) ^ 2 := by
    have h := CAT.quad (f x) (f (x+u)) (f (x+u+v)) (f (x+v))
    simp only [hf] at h
    rw [hd.comm (x+u+v) (x+v)] at h
    rw [add_right_comm x v u, add_assoc _ u (u+v), double_left, ← add_assoc]
    linarith only [h]
  have h := av_mono point
  simp only [av_add] at h
  rw [av_add_right u (fun x => d x (x+(u+v)) ^ 2),
    av_add_right u (fun x => d x (x+v) ^ 2),
    av_add_right v (fun x => d x (x+u) ^ 2)] at h
  exact h

theorem cost_add (hd : Allowed d) (u v : G) : cost d (u+v) ≤ cost d u + cost d v := by
  have h := (le_add_of_nonneg_right (le_av fun _ => sq_nonneg _)).trans (cost_quad hd u v)
  linarith only [h]

private theorem periodic (hd : Allowed d) {u v : G}
    (h : cost d (u+v) = cost d u + cost d v) (x : G) :
    d x (x+u) = d (x+v) (x+v+u) := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine (av_eq_of_le (f := fun _ => 0) (fun x => sq_nonneg (d x (x+u) - d (x+v) (x+v+u))) ?_ x).symm
  rw [av_const]
  linarith only [cost_quad hd u v, h]

theorem cost_sum (hd : Allowed d) {I : Type} (s : Finset I) (f : I → G) :
    cost d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cost d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [cost_zero hd]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (cost_add hd ..).trans (by gcongr)

end

abbrev Mat (I : Type) := I → I → Bin

variable {I : Type} [DecidableEq I]

def cell (a b : I) : Mat I := fun i j =>
  if a = i then if b = j then 1 else 0 else 0

theorem cell_induction [Fintype I] {P : Mat I → Prop}
    (hz : P 0) (hc : ∀ i j, P (cell i j)) (ha : ∀ x y, P x → P y → P (x+y))
    (x : Mat I) : P x := by
  have e : (∑ a, ∑ b, if x a b = 0 then 0 else cell a b) = x := by
    funext i j
    have h (a b : I) :
        (if x a b = 0 then (0 : Mat I) else cell a b) i j =
        if b = j then if a = i then x a b else 0 else 0 := by
      rcases bin_cases (x a b) with h|h <;>
        by_cases ha' : a = i <;> by_cases hb : b = j <;>
        rw [h] <;> simp [cell, ha', hb]
    simp [Finset.sum_apply, h]
  rw [← e]
  refine sum_induction _ _ ha hz fun i _ => sum_induction _ _ ha hz fun j _ => ?_
  split
  · exact hz
  · apply hc

def row {G : Type} [Add G] (T : I → I → G) (a b : I) : I → I → G :=
  fun i j => if i = a then T i j + T b j else T i j

def col {G : Type} [Add G] (T : I → I → G) (a b : I) : I → I → G :=
  fun i j => if j = a then T i j + T i b else T i j

inductive Board : (I → I → Mat I) → Prop where
  | base : Board cell
  | rows {T} {a b} : Board T → a ≠ b → Board (row T a b)
  | cols {T} {a b} : Board T → a ≠ b → Board (col T a b)

variable [Fintype I]

structure Sat (d : Mat I → Mat I → ℝ) : Prop where
  hd : Allowed d
  eqn : ∀ {T}, Board T → cost d (∑ i, T i i) = ∑ i, cost d (T i i)

section
variable {d : Mat I → Mat I → ℝ} (h : Sat d)
variable {T : I → I → Mat I} {i j : I}
include h

private theorem sub_sum (b : Board T) (s : Finset I) :
    cost d (∑ i ∈ s, T i i) = ∑ i ∈ s, cost d (T i i) := by
  let t := univ \ s
  have h₁ := cost_add h.hd (∑ i ∈ t, T i i) (∑ i ∈ s, T i i)
  rw [sum_sdiff (subset_univ _), h.eqn b, ← sum_sdiff (subset_univ s)] at h₁
  apply le_antisymm (cost_sum h.hd ..)
  exact le_of_add_le_add_left (h₁.trans (add_le_add_left (cost_sum h.hd ..) _))

private theorem diag_add (b : Board T) (n : i ≠ j) :
    cost d (T i i + T j j) = cost d (T i i) + cost d (T j j) := by
  simpa [n] using sub_sum h b {i,j}

private theorem shear_add (b : Board T) (n : i ≠ j) :
    cost d (T i i + T i j) = cost d (T i i) ∧
    cost d (T j j + T i j) = cost d (T j j) := by
  have h₀ := diag_add h b n
  have h₁ := diag_add h (b.cols n) n
  have h₂ := diag_add h (b.rows n.symm) n
  have h₃ := diag_add h ((b.rows n.symm).cols n) n
  simp only [row, col, _root_.ite_eq_left, _root_.ite_eq_right n, _root_.ite_eq_right n.symm] at h₁ h₂ h₃
  rw [add_right_comm, add_assoc] at h₁
  rw [add_add_add_comm, double, add_zero] at h₃
  constructor <;> linarith only [h₀, h₁, h₂, h₃]

private theorem cells (b : Board T) (i j : I) :
    cost d (T i j) = cost d (T i i) ∧ cost d (T i j) = cost d (T j j) := by
  by_cases n : i = j
  · subst i; exact ⟨rfl, rfl⟩
  change i ≠ j at n
  constructor
  · have g := (shear_add h (b.cols n.symm) n).1
    simp only [col, _root_.ite_eq_left, _root_.ite_eq_right n] at g
    rw [add_comm (T i j) _, double_left] at g
    exact g
  · have g := (shear_add h (b.rows n) n).2
    simp only [row, _root_.ite_eq_left, _root_.ite_eq_right n.symm] at g
    rw [add_comm (T i j) _, double_left] at g
    exact g

private theorem cell_cost (k i j : I) :
    cost d (cell i j) = cost d (cell k k) :=
  (cells h .base i j).1.trans ((cells h .base i k).1.symm.trans (cells h .base i k).2)

private theorem periodic_all (s : Finset I) (k : I) (n : k ∉ s) :
    let u := ∑ i ∈ s, cell i i
    ∀ v x, d x (x+u) = d (x+v) (x+v+u) := by
  intro u
  let P v := ∀ x, d x (x+u) = d (x+v) (x+v+u)
  have add (a b) (ha : P a) (hb : P b) : P (a+b) := by
    intro x
    rw [ha x, hb (x+a), ← add_assoc]
  have cancel (a b) (ha : P a) (h' : P (a+b)) : P b := by
    simpa only [double_left] using add _ _ ha h'
  have kk {T} (b : Board T) (e : ∑ i ∈ s, T i i = u) : P (T k k) := by
    refine periodic h.hd ?_
    have g := sub_sum h b (insert k s)
    rw [sum_insert n, sum_insert n, ← sub_sum h b, e] at g
    rwa [add_comm, add_comm (cost d u)]
  have ik {T} (b : Board T) (e : ∑ i ∈ s, T i i = u) (i) : P (T i k) := by
    by_cases p : k = i
    · rw [← p]; exact kk b e
    refine cancel _ _ (kk b e) ?_
    have er : ∑ j ∈ s, row T k i j j = u := by
      refine Eq.trans (sum_congr rfl fun j hj => ?_) e
      exact _root_.ite_eq_right (by rintro rfl; exact n hj)
    simpa [row] using kk (b.rows p) er
  refine cell_induction (P := P) (fun x => by rw [add_zero]) ?_ add
  intro i j
  by_cases p : k = j
  · rw [← p]; exact ik .base rfl _
  refine cancel _ _ (ik .base rfl i) ?_
  have ec : ∑ r ∈ s, col cell k j r r = u := by
    refine sum_congr rfl fun r hr => ?_
    exact _root_.ite_eq_right (by rintro rfl; exact n hr)
  simpa [col] using ik (.cols .base p) ec i

private theorem dist_diag (s : Finset I) (k : I) (n : k ∉ s) (x : Mat I) :
    d x (x + ∑ i ∈ s, cell i i) ^ 2 = ∑ _i ∈ s, cost d (cell k k) := by
  let u := ∑ i ∈ s, cell i i
  calc
    _ = cost d u := by
      refine Eq.trans (av_const _).symm (av_congr fun y => ?_)
      rw [periodic_all h s k n (x+y) x, double_left]
    _ = _ := (sub_sum h .base s).trans (sum_congr rfl fun _ _ => cell_cost h ..)

private theorem cost_cube {k : ℕ} (step : Step k) (e : Fin (k+1) ↪ I)
    (t : I) (ne : ∀ i, e i ≠ t) : cost d (cell t t) ≤ 0 := by
  by_contra! pos
  let z i := cell (e i) (e i)
  let f (x : Fin (k+1) → Bool) := ∑ i, if x i then z i else 0
  apply step.no_cube (h.hd.pull f) pos
  intro x y
  let s := (univ.filter fun i => x i ≠ y i).map e
  have n : t ∉ s := by simp [s, ne]
  have he : f x + f y = ∑ j ∈ s, cell j j := by
    simp only [f, ← sum_add_distrib, s, sum_map, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> simp [double, z]
  have g := dist_diag h s t n (f x)
  rw [← he, double_left] at g
  refine g.trans ?_
  simp only [s, sum_map, sum_filter, Ne, ite_not]

private theorem sat_zero {k : ℕ} (step : Step k) (e : Fin (k+1) ↪ I)
    (t : I) (ne : ∀ i, e i ≠ t) : d = 0 := by
  funext x y
  change d x y = 0
  have hz : ∀ u, cost d u ≤ 0 :=
    cell_induction (P := fun u => cost d u ≤ 0)
      (cost_zero h.hd).le
      (fun _ _ => (cell_cost h t ..).trans_le (cost_cube h step e t ne))
      (fun _ _ hx hy => (cost_add h.hd ..).trans (add_nonpos hx hy))
  have hy := av_eq_of_le (f := fun _ => 0)
    (fun a => sq_nonneg (d a (a+(x+y))))
    ((hz _).trans_eq (av_const _).symm) x
  rw [double_left] at hy
  exact sq_eq_zero_iff.mp hy.symm

end

/-- Compactness upgrade for quadratic inequalities on finite sets. -/
private theorem compact_gap {P : Type} [Fintype P] (f g : (P → P → ℝ) → ℝ)
    (cf : Continuous f) (cg : Continuous g)
    (sf : ∀ (a : ℝ) d, f (a • d) = a^2 * f d)
    (sg : ∀ (a : ℝ) d, g (a • d) = a^2 * g d)
    (nn : ∀ d, 0 ≤ f d)
    (lt : ∀ {d}, Allowed d → d ≠ 0 → f d < g d) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ d, Allowed d → f d ≤ q * g d := by
  let S := Metric.sphere (0 : P → P → ℝ) 1 ∩ {d | Allowed d}
  have c : IsCompact S := (isCompact_sphere ..).inter_right (isClosed_allowed P)
  have lt' (d) (hd : d ∈ S) : f d < g d := by
    refine lt hd.2 ?_
    rintro rfl
    simpa [Metric.mem_sphere] using hd.1
  have pos (d) (hd : d ∈ S) : 0 < g d := (nn d).trans_lt (lt' d hd)
  obtain ⟨q, q₀, q₁, h⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ d ∈ S, f d ≤ q * g d := by
    by_cases ne : S.Nonempty
    · obtain ⟨d, hd, m⟩ := c.exists_isMaxOn ne
        (cf.continuousOn.div cg.continuousOn fun x hx => (pos x hx).ne')
      exact ⟨_, div_nonneg (nn d) (pos d hd).le,
        (div_lt_one (pos d hd)).mpr (lt' d hd),
        fun x hx => (div_le_iff₀ (pos x hx)).mp (m hx)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun x hx => (ne ⟨x,hx⟩).elim⟩
  refine ⟨q, q₀, q₁, fun d hd => ?_⟩
  by_cases dz : d = 0
  · rw [dz, ← zero_smul ℝ d, sf, sg]; simp
  have dn : 0 < ‖d‖ := norm_pos_iff.mpr dz
  let a := ‖d‖⁻¹
  have ap : 0 < a := inv_pos.mpr dn
  have sph : a • d ∈ S := by
    refine ⟨?_, hd.scale ap.le⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ap.le]
    exact inv_mul_cancel₀ dn.ne'
  have h' := h _ sph
  rw [sf, sg, mul_left_comm q] at h'
  exact le_of_mul_le_mul_left h' (sq_pos_of_pos ap)

abbrev Boards (I : Type) [DecidableEq I] := {T : I → I → Mat I // Board T}

omit [Fintype I] in
instance : Nonempty (Boards I) := ⟨⟨cell, .base⟩⟩

/-- Strict improvement to subadditivity, averaged over the boards. -/
def Gap (I : Type) [DecidableEq I] [Fintype I] (q : ℝ) : Prop :=
  ∀ d, Allowed d →
    (av fun T : Boards I => cost d (∑ i, T.val i i)) ≤
      q * av fun T : Boards I => ∑ i, cost d (T.val i i)

theorem gap {k : ℕ} (step : Step k) (e : Fin (k+1) ↪ I)
    (t : I) (ne : ∀ i, e i ≠ t) :
    ∃ q, 0 ≤ q ∧ q < 1 ∧ Gap I q := by
  have cont (x : Mat I) : Continuous fun d => cost d x := by
    refine continuous_av fun y => ?_
    fun_prop
  have sc (x : Mat I) (a : ℝ) (d : Mat I → Mat I → ℝ) :
      cost (a • d) x = a^2 * cost d x := by
    simp only [cost, Pi.smul_apply, smul_eq_mul, mul_pow, av_mul]
  apply compact_gap
  · exact continuous_av fun _ => cont _
  · exact continuous_av fun _ => continuous_finsetSum _ fun _ _ => cont _
  · intro a d; simp only [sc, av_mul]
  · intro a d; simp only [sc, ← mul_sum, av_mul]
  · exact fun _ => le_av fun _ => cost_nonneg ..
  · intro d hd dz
    by_contra! le
    refine dz (sat_zero ⟨hd, fun {T} hT => ?_⟩ step e t ne)
    exact av_eq_of_le (fun _ => cost_sum hd ..) le ⟨T,hT⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
