module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cost estimate for localization, abstract algebra

Sandwich a matrix between two controls shifting by labels a (source)
and -b (target). Split the matrix into a sum of cell rectangles.
Near rectangles: a≈b, i.e. controlling the differences has low cost.
Recenter by some label r; the global shift through that label commutes
with the matrix and cancels, leaving two restricted controls, by a-r
and by r-b, with the original matrix in between. The control cost
sums favorably even with many blocks, via a valence bound.

Far rectangles: assumed cheap from an external estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Localize.Estimate

variable {R : Type*} [Semiring R]

structure Cost (c : R → ℝ) : Prop where
  nonneg (x) : 0 ≤ c x
  zero : c 0 = 0
  add (x y) : c (x+y) ≤ c x + c y
  mul (x y) : c (x*y) ≤ c x + c y

variable {c : R → ℝ}

theorem Cost.sum (hc : Cost c) {ι : Type*} (s : Finset ι) (f : ι → R) :
    c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hc.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hc.add ..).trans (add_le_add le_rfl ih)

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

structure Shifts (B : Blocks ι R) (m : R) (u : G → R) : Prop where
  zero : u 0 = 1
  add (x y) : u (x+y) = u x * u y
  proj (x i) : Commute (u x) (B.p i)
  mid (x) : Commute (u x) m

variable {B : Blocks ι R} {m : R} {u : G → R}

theorem recenter (hu : Shifts B m u) (a b : ι → G) (r : G) (s t : Set ι) :
    B.control (fun i ↦ u (-b i)) * (B.sel t * m * B.sel s) * B.control (fun i ↦ u (a i)) =
      (B.control (fun i ↦ u (r - b i)) * B.sel t) * m *
        (B.control (fun i ↦ u (a i - r)) * B.sel s) := by
  let n := B.sel t * m * B.sel s
  have cn : Commute (u r) n :=
    ((B.commute_sel (hu.proj _) _).mul_right (hu.mid _)).mul_right (B.commute_sel (hu.proj _) _)
  have eq : n = u r * n * u (-r) := by
    rw [cn.eq,mul_assoc,← hu.add,add_neg_cancel,hu.zero,mul_one]
  change _ * n * _ = _
  rw [eq,← mul_assoc,← mul_assoc,B.control_mul _ (hu.proj _),mul_assoc,B.mul_control]
  have eqn (x y) : u (-x) * u y = u (y-x) := by rw [← hu.add,add_comm,sub_eq_add_neg]
  simp_rw [eqn]
  rw [(B.commute_control_sel (fun i ↦ hu.proj (a i - r) i) s).eq]
  simp only [n,mul_assoc]

theorem smallSub (hc : Cost c) (hu : Shifts B m u) (i : ι) (x y z : G) :
    c (u (x-z) * B.p i) ≤ c (u (x-y) * B.p i) + c (u (y-z) * B.p i) := by
  refine le_trans ?_ (hc.mul ..)
  rw [mul_assoc, ← mul_assoc (B.p i), ← (hu.proj _ _).eq,mul_assoc _ (B.p i),
    B.pp,← mul_assoc,← hu.add,sub_add_sub_cancel]

theorem smallControl (hc : Cost c) (v : ι → R) (s : Set ι) [Fintype s] {w : ι → ℝ}
    (h : ∀ i ∈ s, c (v i * B.p i) ≤ w i) :
    c (B.control v * B.sel s) ≤ ∑ i ∈ s.toFinset, w i := by
  rw [B.control_sel]
  exact (hc.sum ..).trans (Finset.sum_le_sum (fun i hi ↦ h i (Set.mem_toFinset.mp hi)))

open Classical in
def mass (w : ι → ℝ) (s : Set ι) := ∑ i, if i ∈ s then w i else 0

variable {w : ι → ℝ}

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (s : Set ι) : 0 ≤ mass w s :=
  Finset.sum_nonneg (fun i _ ↦ by split; exact hw i; exact le_rfl)

theorem mass_eq (w : ι → ℝ) (s : Set ι) [Fintype s] :
    mass w s = ∑ i ∈ s.toFinset, w i := by
  classical
  rw [mass, ← Finset.sum_filter]
  congr 1
  ext; simp

theorem sum_mass {X : Type*} [Fintype X] (q : ι → X) :
    ∑ x, mass w (q ⁻¹' {x}) = ∑ i, w i := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  simp

variable {a b : ι → G}

def Close (c : R → ℝ) (B : Blocks ι R) (u : G → R) (w : ι → ℝ) (x y : G) : Prop :=
  ∀ i, c (u (x - y) * B.p i) ≤ w i ∧ c (u (y - x) * B.p i) ≤ w i

theorem near (hc : Cost c) (hu : Shifts B m u)
    (hw : ∀ i, 0 ≤ w i) (s t : Set ι)
    (h : ∀ i ∈ s, ∀ j ∈ t, Close c B u w (a i) (b j)) :
    c (B.control (fun i ↦ u (-b i)) * (B.sel t * m * B.sel s) * B.control (fun i ↦ u (a i)))
      ≤ c m + 2 * mass w s + mass w t := by
  classical
  have hn : 0 ≤ c m + 2 * mass w s + mass w t :=
    add_nonneg (add_nonneg (hc.nonneg _) (mul_nonneg (by norm_num) (mass_nonneg hw _)))
      (mass_nonneg hw _)
  obtain rfl | ⟨i,hi⟩ := s.eq_empty_or_nonempty
  · simpa [hc.zero]
  obtain rfl | ⟨j,hj⟩ := t.eq_empty_or_nonempty
  · simpa [hc.zero]
  rw [recenter hu a b (a i)]
  apply (hc.mul ..).trans
  rw [add_comm (_ + 2 * _), ← add_assoc,mass_eq,mass_eq,Finset.mul_sum]
  refine add_le_add ((hc.mul ..).trans (add_le_add ?_ le_rfl)) ?_
  · exact smallControl hc _ _ (fun k hk ↦ (h i hi k hk k).1)
  · refine smallControl hc _ _ (fun k hk ↦ ?_)
    rw [two_mul]
    exact (smallSub hc hu _ _ (b j) _).trans (add_le_add (h k hk j hj k).1 (h i hi j hj k).2)

variable {X Y : Type*}

private theorem valence [Fintype X] [Fintype Y] (p : X → Y → Prop)
    [DecidableRel p] (q : ι → X) (hw : ∀ i, 0 ≤ w i) {V : ℝ}
    (hv : ∀ x, (Nat.card {y // p x y} : ℝ) ≤ V) :
    ∑ x, ∑ y, (if p x y then mass w (q ⁻¹' {x}) else 0) ≤ V * ∑ i, w i := by
  rw [← sum_mass q, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Nat.card_eq_fintype_card,Fintype.card_subtype] using hv x)
    (mass_nonneg hw _)

/-- The single-place localization estimate. Weight w already includes
the per-control tolerance. Only far rectangles need a direct estimate. -/
theorem bound [Finite X] [Finite Y] (hc : Cost c) (hu : Shifts B m u)
    (hw : ∀ i, 0 ≤ w i)
    (s : ι → X) (t : ι → Y) (p : X → Y → Prop)
    {V : ℝ} (hs : ∀ x, (Nat.card {y // p x y} : ℝ) ≤ V)
    (ht : ∀ y, (Nat.card {x // p x y} : ℝ) ≤ V)
    (hn : ∀ i j, p (s i) (t j) → Close c B u w (a i) (b j))
    {δ : ℝ} (hd : 0 ≤ δ)
    (hf : ∀ x y, ¬ p x y →
      c (B.control (fun i ↦ u (-b i)) * (B.sel (t ⁻¹' {y}) * m * B.sel (s ⁻¹' {x})) *
        B.control (fun i ↦ u (a i))) ≤ δ) :
    c (B.control (fun i ↦ u (-b i)) * m * B.control (fun i ↦ u (a i))) ≤
      (Nat.card X : ℝ) * (Nat.card Y : ℝ) * (c m + δ) + 3 * V * ∑ i, w i := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have eq : m = ∑ x, ∑ y, B.sel (t ⁻¹' {y}) * m * B.sel (s ⁻¹' {x}) := by
    simp only [← Finset.sum_mul,← Finset.mul_sum,B.sum_sel,mul_one,one_mul]
  conv_lhs => rw [eq]
  conv_lhs => simp only [Finset.mul_sum,Finset.sum_mul]
  apply (hc.sum ..).trans
  apply (Finset.sum_le_sum (fun _ _ ↦ hc.sum ..)).trans
  calc
    _ ≤ ∑ x, ∑ y, (c m + δ +
          2 * (if p x y then mass w (s ⁻¹' {x}) else 0) +
          (if p x y then mass w (t ⁻¹' {y}) else 0)) := by
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      split
      · rename_i hp
        apply (near hc hu hw _ _ _).trans
        · exact add_le_add (add_le_add (le_add_of_nonneg_right hd) le_rfl) le_rfl
        · rintro i (rfl : s i = x) j (rfl : t j = y)
          exact hn i j hp
      · rw [mul_zero,add_zero,add_zero]
        exact (hf _ _ ‹_›).trans (le_add_of_nonneg_left (hc.nonneg _))
    _ = (Nat.card X : ℝ) * (Nat.card Y : ℝ) * (c m + δ) +
        2 * (∑ x, ∑ y, (if p x y then mass w (s ⁻¹' {x}) else 0)) +
        (∑ y, ∑ x, (if p x y then mass w (t ⁻¹' {y}) else 0)) := by
      conv_rhs => rhs; rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,
        Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      ring
    _ ≤ _ := by linarith only [valence p s hw hs, valence (fun y x ↦ p x y) t hw ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Localize.Estimate
