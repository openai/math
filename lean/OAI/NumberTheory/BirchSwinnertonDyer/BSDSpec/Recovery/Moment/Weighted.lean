module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Diagonals

/-!
# Weighted matrix detection

The row budgets can vary by label; use local comparability to
prepare both orientations for the paired bound. Lower energy
now from large charges in middle rows.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
open Kernel Real Finset Filter Matrix

@[expose] public section

def center (R L : ℝ) (i : Fin (d R L)) : ℝ := u R L i - L/2

def weightRow (R L : ℝ) (f : ℝ → ℝ) (A : Mat (Fin (d R L))) : Mat (Fin (d R L)) :=
  Matrix.of fun i j => (f (center R L i) : ℂ) * f (-center R L j) * A i j

def charge (t : ℝ) (c : ℕ → ℂ) (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  (‖c n‖ * f x * f (log n - t - x))^2

structure Pays (α R L t : ℝ) (c : ℕ → ℂ) (f : ℝ → ℝ) (s : Finset ℕ) : Prop where
  coeff (n) : n ∈ terms L → ‖c n‖ ≤ exp L
  pos (x) : 0 < f x
  bound (x) : f x ≤ exp (4*L)
  near (x y) : |x-y| ≤ 2 / √R → f x ≤ 2 * f y
  sub : s ⊆ terms L
  cop : Set.Pairwise (s : Set ℕ) Nat.Coprime
  width (n) : n ∈ s → |log n - t| ≤ L/8
  good (x) : ∑ n ∈ s, charge t c f x n ≤ 1
  bad (x) : ∑ n ∈ terms L \ s, charge t c f x n ≤ exp (-(α*L))
  middle (x) : |x| ≤ α*L → 1/4 ≤ ∑ n ∈ s, charge t c f x n

def WeightedDetects (α δ L : ℝ) : Prop :=
  ∀ (R : ℝ), exp (100 * L) ≤ R →
  ∀ (t : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ) (f : ℝ → ℝ) (s : Finset ℕ),
    (∀ v, ‖F v‖ ≤ phi (R * v)) →
    (∀ v, |v| ≤ 1 / √R → phi (R * v) / 2 ≤ ‖F v‖) →
    Pays α R L t c f s →
    ∀ {I : Type} (K : Finset I), K.card ≤ δ * d R L → ∀ col : I → Fin (d R L) → ℂ,
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ∃ mask : Mask (Fin (d R L)), (∀ i ∈ K, mask.kills (col i)) ∧
        δ * d R L ≤ (mask.peek (ζ • weightRow R L f (total R L t F c))).re

end

variable {α R L t : ℝ} {c : ℕ → ℂ} {f : ℝ → ℝ} {s : Finset ℕ}
    {F : ℝ → ℂ}

private structure Scene (α R L t : ℝ) (c : ℕ → ℂ) (f : ℝ → ℝ) (s : Finset ℕ) (F : ℝ → ℂ)
    : Prop extends Scale R L, Pays α R L t c f s where
  ap : 0 < α
  small : α ≤ 1/16
  enough : 1 ≤ α * L
  hi (v) : ‖F v‖ ≤ phi (R*v)
  lo (v) : |v| ≤ 1 / √R → phi (R*v)/2 ≤ ‖F v‖

variable (h : Scene α R L t c f s F)

namespace Scene

private def brick (_h : Scene α R L t c f s F) (n : ℕ) :=
  weightRow R L f (atom R L t F c n)

private def stack := ∑ n ∈ s, h.brick n

private def cap (_h : Scene α R L t c f s F) (n : ℕ) (x : ℝ) :=
  ‖c n‖ * f x * f (log n - t - x)

private lemma cap_nn n x : 0 ≤ h.cap n x :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (h.pos _).le) (h.pos _).le

private lemma trim (g) : Trimmed t g h.brick := by
  intro n _ i j ne
  exact support_atom (R := R) (L := L) (F := F) (c := c) (by
    intro e
    exact ne (by simp [brick,weightRow,e]))

include h in
private lemma cost (A i j) :
    ‖weightRow R L f A i j‖ = f (center R L i) * f (-center R L j) * ‖A i j‖ := by
  simp [weightRow,abs_of_pos (h.pos _)]

private lemma envelope (n i j) :
    ‖h.brick n i j‖ ≤ (2*h.cap n (center R L i)) * wave R L t n i j ∧
    ‖h.brick n i j‖ ≤ (2*h.cap n (-center R L j)) * wave R L t n i j := by
  let x := center R L i
  let y := -center R L j
  have hw : 0 ≤ wave R L t n i j := phi_nonneg _
  by_cases e : h.brick n i j = 0
  · rw [e,norm_zero]
    exact ⟨mul_nonneg (by linarith [h.cap_nn n (center R L i)]) hw,
      mul_nonneg (by linarith [h.cap_nn n (-center R L j)]) hw⟩
  have ne : |x + y - (log n - t)| ≤ 2 / √R := by
    rw [show x + y - (log n - t) = -gap R L t n i j by unfold x y center gap; ring, abs_neg]
    refine (h.trim {n} n (mem_singleton_self _) i j e).trans ?_
    gcongr; norm_num
  rw [brick,h.cost]
  have bound (x y : ℝ) (hne : |x+y-(log n-t)| ≤ 2 / √R) :
      f x * f y * ‖atom R L t F c n i j‖ ≤ 2*h.cap n x * wave R L t n i j := by
    have ny := h.near y (log n - t - x) (by rw [show y-(log n - t - x) = x+y-(log n-t) by ring]; exact hne)
    calc
      _ ≤ f x * (2 * f (log n - t - x)) * ((1*‖c n‖)*wave R L t n i j) := by
        have := h.pos x
        have := h.pos (log n - t - x)
        exact mul_le_mul (by gcongr) (norm_atom zero_le_one (by simpa using h.hi) ..)
          (norm_nonneg _) (by positivity)
      _ = _ := by unfold cap; ring
  refine ⟨bound x y ne, ?_⟩
  rw [mul_comm (f _)]
  exact bound y x (by rwa [add_comm y x])

private lemma budget (g : Finset ℕ) (x : ℝ) :
    ∑ n ∈ g, (2*h.cap n x)^2 = 4 * ∑ n ∈ g, charge t c f x n := by
  simp only [mul_pow, ← Finset.mul_sum]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  rfl

private lemma budget_good (x : ℝ) : ∑ n ∈ s, (2*h.cap n x)^2 ≤ 4 := by
  rw [h.budget]
  linarith [h.good x]

private lemma fourth :
    hs (h.stack*h.stackᴴ) ≤ (2 * (4^2 * P^4)) * d R L := by
  refine (h.toScale.fourth h.sub (h.trim s) h.cop (show (0:ℝ) ≤ 4 by norm_num)
    (a := fun n i => 2*h.cap n (center R L i)) (fun _ => h.budget_good _)
    (fun _ _ _ _ => (h.envelope ..).1)
    (b := fun n j => 2*h.cap n (-center R L j)) (fun _ => h.budget_good _)
    (fun _ _ _ _ => (h.envelope ..).2)).trans_eq ?_
  ring

private lemma discarded :
    hs (∑ n ∈ terms L \ s, h.brick n) ≤ d R L * (4*exp (-(α*L))*P) := by
  rw [h.toScale.add_squares sdiff_subset (h.trim _)]
  refine h.toScale.second (a := fun n i => (2*h.cap n (center R L i))^2) (t := t)
    (fun i => ?_) (fun _ _ _ => sq_nonneg _) (fun _ _ _ _ => ?_)
  · rw [h.budget]; gcongr; exact h.bad _
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.envelope ..).1 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_phi _) (sq_nonneg _)

/-! ### Lower energy -/

private lemma floor_phi : ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, |x| ≤ 1 → m ≤ phi x := by
  obtain ⟨x,⟨x1,x2⟩,hx⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num))
    (show Continuous phi by unfold phi; fun_prop).continuousOn
  refine ⟨_, pow_pos ?_ _, fun y hy => hx (abs_le.mp hy)⟩
  have aux (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : 0 < sinc y := by
    rcases hy.eq_or_lt with he|hp
    · simp [← he]
    rw [sinc_of_ne_zero hp.ne']
    exact div_pos (sin_pos_of_pos_of_lt_pi hp (by linarith [two_le_pi])) hp
  rcases le_total 0 x with h|h
  · exact aux _ (by linarith) (by linarith)
  rw [← sinc_neg]
  exact aux _ (by linarith) (by linarith)

include h in
private lemma hit (y : ℝ) (hy : |y| ≤ L/4) :
    ∃ j : Fin (d R L), |y - -center R L j| ≤ 1 / R := by
  have rp := h.toScale.Rpos
  have r8 : 8 ≤ R := by linarith [h.rad,h.len,add_one_le_exp (100*L)]
  let v := L/2 - y
  have vp : 0 ≤ v := by unfold v; linarith [(abs_le.mp hy).2,h.len]
  have vs : v ≤ 3*L/4 := by unfold v; linarith [(abs_le.mp hy).1]
  have floor := Nat.floor_le (show 0 ≤ R*v by positivity)
  refine ⟨⟨⌊R*v⌋₊, ?_⟩, ?_⟩
  · rw [← Nat.cast_lt (α := ℝ), d]
    nlinarith [h.len, Nat.lt_floor_add_one (R*L)]
  have e (j : Fin (d R L)) : y - -center R L j = (j.val - R*v)/R := by
    unfold center u v; field_simp; ring
  rw [e, abs_div,abs_of_pos rp]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by dsimp; linarith [Nat.lt_floor_add_one (R*v)], by dsimp; linarith⟩)
    rp.le

include h in
private lemma many :
    α * d R L / 2 ≤ #{i : Fin (d R L) | |center R L i| ≤ α*L} := by
  let N := ⌊R * (α*L)⌋₊
  let O := ⌊R * (L/2)⌋₊
  have lp := h.toScale.Lpos
  have rp := h.toScale.Rpos
  have sizeN : 2 ≤ R * (α*L) := by nlinarith [h.toScale.two,h.enough]
  have size : 4 ≤ R*L := by nlinarith [h.small,mul_pos rp lp]
  have nos : (N:ℝ) ≤ R*(α*L) := Nat.floor_le (by linarith)
  have oos : (O:ℝ) ≤ R*(L/2) := Nat.floor_le (by positivity)
  have ool : R*(L/2) < O + 1 := Nat.lt_floor_add_one _
  have le : α * d R L / 2 ≤ N := calc
    _ ≤ α * (R*L) / 2 := by
      have := h.ap; gcongr; exact h.toScale.d_le
    _ ≤ _ := by unfold N; linarith [Nat.lt_floor_add_one (R*(α*L))]
  have ok (i : Fin N) : O + i.val < d R L := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_add,d]
    have : (i.val:ℝ) < N := Nat.cast_lt.mpr i.isLt
    nlinarith [Nat.lt_floor_add_one (R*L),h.small]
  let j (i : Fin N) : Fin (d R L) := ⟨_,ok i⟩
  refine le.trans (Nat.cast_le.mpr ?_)
  rw [← Fintype.card_fin N, ← card_univ]
  refine card_le_card_of_injOn j ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have : (i.val:ℝ) < N := Nat.cast_lt.mpr i.isLt
    rw [center,u, abs_le, le_sub_iff_add_le,sub_le_iff_le_add,
      le_div_iff₀ rp, div_le_iff₀ rp]
    simp only [j,Nat.cast_add]
    constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) i.val)]
  · intro a _ b _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

section
variable {m : ℝ} (mp : 0 < m) (floor : ∀ x : ℝ, |x| ≤ 1 → m ≤ phi x)
include mp floor

private lemma lower {n} (hn : n ∈ s) (i) (hi : |center R L i| ≤ α * L) :
    (m/4)^2 * charge t c f (center R L i) n ≤ ∑ j, ‖h.brick n i j‖^2 := by
  let x := center R L i
  let y := log n - t - x
  have hy : |y| ≤ L/4 := by
    change |x| ≤ _ at hi
    refine (abs_sub ..).trans ?_
    nlinarith [h.width n hn,h.small,h.len]
  obtain ⟨j,hj⟩ := h.hit y hy
  let w := -center R L j
  let v := gap R L t n i j
  have vw : v = y - w := by unfold v gap y w x center; ring
  have rp := h.toScale.Rpos
  have near : |v| ≤ 1 / √R := by
    rw [vw]
    refine hj.trans ?_
    gcongr
    nlinarith [sq_sqrt rp.le,h.toScale.rs]
  have value : m/2 ≤ ‖Moment.trim R F v‖ := by
    rw [Moment.trim,_root_.ite_eq_left near]
    refine le_trans ?_ (h.lo _ near)
    gcongr
    apply floor
    rw [abs_mul,abs_of_pos rp,vw]
    exact (le_div_iff₀' rp).mp hj
  have low : f y / 2 ≤ f w := by
    rw [div_le_iff₀' (by norm_num)]
    apply h.near
    rw [← vw]
    refine near.trans ?_
    gcongr; norm_num
  have px := h.pos x
  have py := h.pos y
  have pw := h.pos w
  refine le_trans ?_ (single_le_sum (fun j _ => sq_nonneg ‖h.brick n i j‖) (mem_univ j))
  rw [brick,h.cost,charge, ← mul_pow]
  change (m/4 * (‖c n‖ * f x * f y))^2 ≤
    (f x * f w * ‖c n * Moment.trim R F v‖)^2
  apply pow_le_pow_left₀ (by positivity)
  rw [norm_mul]
  calc
    _ = f x * (f y / 2) * (‖c n‖ * (m/2)) := by ring
    _ ≤ _ := by gcongr

private lemma signal : (α * (m/4)^2 / 8) * d R L ≤ hs h.stack := by
  rw [stack,h.toScale.add_squares h.sub (h.trim s)]
  unfold hs
  rw [sum_comm]
  let rows := univ.filter (fun i => |center R L i| ≤ α*L)
  calc
    _ = (α * d R L / 2) * ((m/4)^2 * (1/4)) := by ring
    _ ≤ (#rows:ℝ) * ((m/4)^2 * (1/4)) :=
      mul_le_mul_of_nonneg_right h.many (by positivity)
    _ ≤ _ := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ rows)
        (fun _ _ _ => by positivity))
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi => le_trans
        (mul_le_mul_of_nonneg_left (h.middle _ (mem_filter.mp hi).2) (sq_nonneg _)) ?_
      rw [mul_sum]
      exact sum_le_sum fun n hn => h.lower mp floor hn i (mem_filter.mp hi).2

end

/-! ### Tail after weighting -/

include h in
private lemma apply_hs (A) :
    hs (weightRow R L f A) ≤ exp (16*L) * hs A := by
  unfold hs
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [h.cost,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show 16*L = (4*L+4*L)+(4*L+4*L) by ring, exp_add,exp_add,← sq]
  have := h.pos (center R L i)
  have := h.pos (-center R L j)
  gcongr <;> apply h.bound

include h in
private lemma cost_tail :
    hs (weightRow R L f (total R L t F c - ∑ n ∈ terms L, atom R L t F c n)) ≤
      d R L * (10^12 * P) * exp (-(α * L)) := by
  refine (h.apply_hs _).trans ((mul_le_mul_of_nonneg_left
    (tail (C := 1) (by simpa using h.hi) h.toScale) (exp_pos _).le).trans ?_)
  rw [one_pow,mul_one,mul_left_comm]
  have := P_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have rp := h.toScale.Rpos
  rw [← mul_div_assoc,div_le_iff₀ rp]
  have budget : energy c (terms L) ≤ exp (8*L) * (exp L)^2 := by
    refine le_trans (sum_le_sum fun n hn =>
      pow_le_pow_left₀ (norm_nonneg _) (h.coeff n hn) 2) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count_terms L) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left budget (by positivity))
    (le_trans ?_ (mul_le_mul_of_nonneg_left h.rad (by positivity)))
  simp only [sq, ← exp_add, exp_le_exp]
  nlinarith [h.small,h.len]

private lemma error :
    hs (weightRow R L f (total R L t F c) - h.stack) ≤
      d R L * (2*(10^12+4)*P * exp (-(α * L))) := by
  let X := total R L t F c
  let Y := ∑ n ∈ terms L, atom R L t F c n
  let Z := ∑ n ∈ terms L \ s, h.brick n
  have sub : weightRow R L f (X - Y) =
      weightRow R L f X - (h.stack + Z) := by
    unfold stack Y Z
    rw [add_comm, sum_sdiff h.sub]
    ext
    simp [brick,weightRow,Matrix.sum_apply,mul_sum,mul_sub]
  change hs (weightRow R L f X - _) ≤ _
  rw [show weightRow R L f X - h.stack = weightRow R L f (X - Y) + Z by rw [sub]; abel]
  exact (hs_add ..).trans ((mul_le_mul_of_nonneg_left
    (add_le_add h.cost_tail h.discarded) (by norm_num)).trans_eq (by ring))

end Scene

public theorem weighted (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1/16) :
    ∃ δ > 0, ∀ᶠ L in atTop, WeightedDetects α δ L := by
  obtain ⟨m,mp,mf⟩ := Scene.floor_phi
  obtain ⟨δ,dp,go⟩ := force (show 0 < α * (m/4)^2 / 8 by positivity)
    (2 * (4^2 * P^4))
  have large : Tendsto (fun L => α * L) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have small : Tendsto (fun L => 2 * (10^12 + 4) * P * exp (-(α * L))) atTop
      (nhds 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_exp_neg_atTop_nhds_zero.comp large).const_mul (2 * (10^12 + 4) * P))
  refine ⟨δ,dp,?_⟩
  filter_upwards [eventually_ge_atTop 1, large.eventually (eventually_ge_atTop 1),
    small.eventually (ge_mem_nhds (sq_pos_of_pos dp))] with L hL hal err
  intro R hR t F c f s hi lo pays I K hK col
  let h : Scene α R L t c f s F := ⟨⟨hL,hR⟩,pays,ha,ha',hal,hi,lo⟩
  specialize go (A := h.stack) (X := weightRow R L f (total R L t F c)) zero_lt_one
  simp only [Fintype.card_fin,one_pow,mul_one] at go
  have cost := h.error.trans (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))
  obtain ⟨z,nz,_,hm⟩ := go (h.signal mp mf) h.fourth (by rw [mul_comm]; exact cost)
    False False.elim K hK col
  exact ⟨z,nz,hm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
