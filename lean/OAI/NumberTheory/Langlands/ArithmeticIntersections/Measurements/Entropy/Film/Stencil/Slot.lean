module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Shape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.TestBasic
import Mathlib.Tactic.Linarith

/-!
# Slot recursion for token: rows

For count k we write 2^(D*k) times the original bit as a sum of slots 0..k by score.
At test time the higher scores have higher tag guarantees; the lower scores are quiet.
Widths follow the shape envelope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film
namespace Stencil

open Real (exp)

variable {O Ω : Type} [CommRing O] {P : Params O}
variable {s : Shape P} {u : Pin Ω O} {z : Zone} {k : ℕ}
variable {t : Test P Ω}

abbrev Slot (k : ℕ) := Fin (k+1)
abbrev Row (Ω O : Type) (k : ℕ) := Slot k → Ω → O

def target (s : Shape P) (u : Pin Ω O) (k : ℕ) : Ω → O := s.beam k • u.bit

structure Exact (s : Shape P) (u : Pin Ω O) (x : Row Ω O k) : Prop where
  total : ∑ j, x j = target s u k
  bound (j) : P.box.Bound (x j) (exp (s.width k j))

structure Clear (t : Test P Ω) (z : Zone) (j : Slot k) (w : Ω → O) : Prop where
  good : t.Good w
  tag : t.Tagged (z.lo k) (z.hi k) (weight j) w
  quiet : j.val < k → t.Quiet w

def Clean (t : Test P Ω) (z : Zone) (x : Row Ω O k) : Prop :=
  ∀ j, Clear t z j (x j)

lemma bitbound (P : Params O) {w : Ω → O} (h : IsBit w) : P.box.Bound w P.box.factor := by
  intro i
  rcases h i with e | e
  · rw [e]; exact .zero (zero_le_one.trans P.box.one_le_factor)
  · rw [e]; exact P.box.small_one

lemma target_bound (s : Shape P) (u : Pin Ω O) (k) :
    P.box.Bound (target s u k) ((s.beam k:ℝ)*P.box.factor) :=
  (bitbound P u.bit_is).smul_nat _

lemma target_fit (s : Shape P) (u : Pin Ω O) (k) :
    P.box.Bound (target s u k) (exp (s.width k k - 3)) :=
  (target_bound s u k).mono (s.beam_top k)

lemma Clean.quiet {x : Row Ω O k} (h : Clean t z x) (hx : Exact s u x)
    (hq : t.Quiet u.bit) (j) : t.Quiet (x j) := by
  by_cases hj : j.val < k
  · exact (h j).quiet hj
  have add : x j + ∑ i ∈ Finset.univ.erase j, x i = target s u k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans hx.total
  rw [eq_sub_of_add_eq add]
  refine Test.Quiet.sub (hq.smul_nat _) (.sum ?_)
  intro i hi
  have ne := (Finset.mem_erase.mp hi).1
  have hv : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have hi' := i.isLt
  have hj' := j.isLt
  exact (h i).quiet (by omega)

namespace Clear
variable {j : Slot k} {w v : Ω → O}

lemma zero : Clear t z j 0 := ⟨.zero, .zero, fun _ => .zero⟩

lemma const (c : O) : Clear t z j (fun _ => c) := ⟨.const _, .const _, fun _ => .const _⟩

lemma add (h : Clear t z j w) (h' : Clear t z j v) : Clear t z j (w+v) :=
  ⟨h.good.add h'.good, h.tag.add h'.tag, fun l => (h.quiet l).add (h'.quiet l)⟩

lemma sub (h : Clear t z j w) (h' : Clear t z j v) : Clear t z j (w-v) :=

  ⟨h.good.sub h'.good, h.tag.sub h'.tag, fun l => (h.quiet l).sub (h'.quiet l)⟩

lemma sum {I : Type} [Fintype I] {f : I → Ω → O} (h : ∀ i, Clear t z j (f i)) :
    Clear t z j (∑ i, f i) :=
  ⟨.sum (fun i _ => (h i).good), .sum (fun i _ => (h i).tag),
    fun l => .sum (fun i _ => (h i).quiet l)⟩

end Clear

/-- Modification of the third kernel input: to sum to 2^(D*k) times 3-2*bit. -/
def twist (s : Shape P) (x : Row Ω O k) : Row Ω O k :=
  fun j => (if j = Fin.last k then s.beam k • (3 : Ω → O) else 0) - (x j + x j)

section Twist
variable {x : Row Ω O k}

lemma Exact.twisted (h : Exact s u x) :
    ∑ j, twist s x j = s.beam k • (3-2*u.bit) := by
  simp only [twist, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h.total, target, two_mul,
    smul_sub, smul_add]

lemma Clean.twisted (s : Shape P) (h : Clean t z x) : Clean t z (twist s x) := by
  intro j
  refine Clear.sub ?_ ((h j).add (h j))
  split
  · exact Clear.const (s.beam k • (3 : O))
  · exact .zero

lemma quiet_twist (s : Shape P) {j} (h : t.Quiet (x j)) : t.Quiet (twist s x j) := by
  refine Test.Quiet.sub ?_ (h.add h)
  split
  · exact Test.Quiet.const (s.beam k • (3 : O))
  · exact .zero

lemma Exact.twist_bound (h : Exact s u x) (j) :
    P.box.Bound (twist s x j) (exp (s.width k j + 5)) := by
  have c : P.box.Bound (s.beam k • (3 : Ω → O)) (exp (s.width k k)) := by
    have one : P.box.Bound (s.beam k • (1 : Ω → O)) (exp (s.width k k - 3)) :=
      ((Frame.Bound.const P.box.small_one).smul_nat _).mono (s.beam_top k)
    rw [show (3 : Ω → O) = 1+1+1 by norm_num, smul_add, smul_add]
    exact ((one.add one).add one).mono (triple _)
  have c' : P.box.Bound (if j = Fin.last k then s.beam k • (3 : Ω → O) else 0)
      (exp (s.width k j)) := by
    split
    · subst j; exact c
    · exact .zero (Real.exp_pos _).le
  refine (c'.sub ((h.bound j).add (h.bound j))).mono ?_
  rw [Real.exp_add]
  have h5 : (3:ℝ) ≤ exp 5 := by linarith [Real.add_one_le_exp 5]
  linarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos (s.width k j)).le]

end Twist

section Collect

variable {I : Type} [Fintype I]

/-- Collect terms by score, with top score correction to make the identity exact. -/
def collect (s : Shape P) (u : Pin Ω O) (a : I → Slot k) (w : I → Ω → O) :
    Row Ω O k := fun j =>
  (∑ i, if j = a i then w i else 0) +
    if j = Fin.last k then (target s u k - ∑ i, w i) else 0

variable {a : I → Slot k} {w : I → Ω → O}

private lemma sum_fit {f : I → Ω → O} (hc : (Fintype.card I : ℝ) ≤ exp (s.bulk k))
    (j) (h : ∀ i, P.box.Bound (f i) (exp (s.width k j - 3 - s.bulk k))) :
    P.box.Bound (∑ i, f i) (exp (s.width k j - 3)) := by
  refine (Frame.Bound.sum_same (s := Finset.univ) (fun i _ => h i)).mono ?_
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]; linarith

lemma collect_exact (u : Pin Ω O) (hc : (Fintype.card I : ℝ) ≤ exp (s.bulk k))
    (h : ∀ i, P.box.Bound (w i) (exp (s.width k (a i) - 3 - s.bulk k))) :
    Exact s u (collect s u a w) := by
  constructor
  · unfold collect
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp
  intro j
  have l : P.box.Bound (∑ i, if j = a i then w i else 0) (exp (s.width k j - 3)) := by
    refine sum_fit hc _ ?_
    intro i; split
    · subst j; exact h i
    · exact .zero (Real.exp_pos _).le
  have r : P.box.Bound (∑ i, w i) (exp (s.width k k - 3)) := by
    apply sum_fit hc
    intro i
    apply (h i).exp_mono
    gcongr
    exact s.width_mono (Nat.le_of_lt_succ (a i).isLt)
  unfold collect
  split
  · subst j
    refine (l.add ((target_fit s u k).sub r)).mono ?_
    rw [← add_assoc]
    exact triple _
  · rw [add_zero]
    exact l.exp_mono (by linarith)

lemma collect_clean (hb : t.Good u.bit)
    (h : ∀ i, Clear t z (a i) (w i))
    (hid : ∀ d : Spot t.tube, ∑ i, d.op (t.ev (w i)) = d.op (t.ev (target s u k))) :
    Clean t z (collect s u a w) := by
  intro j
  refine Clear.add (.sum ?_) ?_
  · intro i; split
    · subst j; exact h i
    · exact .zero
  · split
    · subst j
      refine ⟨(hb.smul_nat _).sub (.sum (fun i _ => (h i).good)), ?_, by simp⟩
      intro d _ _
      rw [map_sub, map_sub, map_sum, map_sum, hid d, sub_self]
      exact zero_mem _
    · exact .zero

end Collect

lemma leaf (s : Shape P) (u : Pin Ω O) (z : Zone) (hk : k ≤ slotCount) :
    ∃ x : Row Ω O k, Exact s u x ∧
      ∀ t : Test P Ω, t.Ready z.a s.D u → Clean t z x := by
  cases k with
  | zero =>
    refine ⟨(fun _ => target s u 0), ⟨by simp [Slot], ?_⟩, ?_⟩
    · intro j
      have hz : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
      rw [hz]
      exact (target_fit s u 0).exp_mono (by linarith)
    · intro t h j
      refine ⟨h.bit.smul_nat _, ?_, by simp⟩
      have hz : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
      rw [hz, weight_zero]
      exact fun _ _ _ => t.tag.init _
  | succ k =>
    let i : Fin slotCount := ⟨k,hk⟩
    let d := s.beam k • u.noise i
    let y := target s u (k+1) + d
    have bd (j) : P.box.Bound d (exp (s.width (k+1) j - 3)) :=
      ((bitbound P (u.noise_is i)).smul_nat _).mono (s.beam_leaf hk j)
    refine ⟨(fun j => (if j = Fin.last (k+1) then y else 0) -
      (if j = 0 then d else 0)), ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.sum_sub_distrib]; simp [y]
    · intro j
      refine Frame.Bound.mono (.sub ?_ ?_) (triple _)
      · split
        · subst j; exact (target_fit s u (k+1)).add (bd (k+1))

        · exact .zero (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      · split
        · exact bd _
        · exact .zero (Real.exp_pos _).le
    · intro t h j
      have gd := (h.noise i).smul_nat (s.beam k)
      apply Clear.sub
      · split
        · subst j
          refine ⟨(h.bit.smul_nat _).add gd, ?_, by simp⟩
          have eq : y = (fun _ : Ω => (s.beam k : O)) * (2^s.D*u.bit + u.noise i) := by
            unfold y d target
            rw [s.beam_succ, nsmul_eq_mul, nsmul_eq_mul, mul_add]
            push_cast
            rw [mul_assoc]
            rfl
          rw [eq, Zone.lo, Zone.hi, ite_eq_left hk, ite_eq_left hk]
          exact ((h.tag i).const_mul _).lower (weight_leaf hk)
        · exact .zero
      · split
        · subst j
          refine ⟨gd, ?_, fun _ => (h.quiet i).smul_nat _⟩
          rw [Fin.val_zero, weight_zero]
          exact fun _ _ _ => t.tag.init _
        · exact .zero

/-- Trim scores below half the count at the root. -/
def keep (x : Row Ω O k) : Ω → O :=
  ∑ j, if 2*j.val < k then 0 else x j

private lemma keep_eq {x : Row Ω O k} (h : Exact s u x) :
    keep x = target s u k - ∑ j, if 2*j.val < k then x j else 0 := by
  rw [← h.total, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma Exact.keep_bound {x : Row Ω O k} (h : Exact s u x) :
    P.box.Bound (keep x) ((P.box.factor+1) * s.beam k) := by
  rw [keep_eq h, mul_comm, mul_add, mul_one]
  refine (target_bound s u k).sub ?_
  have fit (j : Slot k) : P.box.Bound (if 2*j.val < k then x j else 0)
      (exp (s.length k - s.x k)) := by
    split
    · next hj => exact (h.bound j).exp_mono (s.trimmed hj)
    · exact .zero (Real.exp_pos _).le
  refine (Frame.Bound.sum_same (s := Finset.univ) (fun j _ => fit j)).mono ?_
  simp only [Slot, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (s.count k) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, add_sub_cancel, s.exp_length]

lemma at_root {m} (hm : 0 < m) {x : Row Ω O (root m)} (h : Clean t z x) (hx : Exact s u x) :
    t.Good (keep x) ∧ t.Tagged (m*z.a) (m*z.b) m (keep x) ∧
    t.Quiet (keep x - target s u (root m)) := by
  obtain ⟨l,r⟩ := z.target hm
  refine ⟨.sum ?_, .sum ?_, ?_⟩
  · intro j _
    split
    · exact .zero
    · exact (h j).good
  · intro j _
    split
    · exact .zero
    · next hj => exact ((h j).tag.shrink l r).lower (weight_root (not_lt.mp hj))
  · rw [keep_eq hx, sub_right_comm, sub_self]
    refine Test.Quiet.sub .zero (.sum ?_)
    intro j _
    split
    · exact (h j).quiet (by omega)
    · exact .zero

end Stencil

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
