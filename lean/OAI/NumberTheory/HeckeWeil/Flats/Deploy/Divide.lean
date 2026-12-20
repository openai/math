module

public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Ballot

/-! # Recursive bisection -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale.Theater

open Script Seg

variable {c : Scale} {n : ℕ}

open Ballot

/-- Transcript of `dT` bisections. -/
@[oom_inline] abbrev Tree (c : Scale) (n : ℕ) := Fin c.dT → Bits n

def start : Casting c n := fun _ => ⟨0, by oom⟩

@[wire_rule] def halve (g : Casting c n) (x : Bits n) : Casting c n :=
  fun j => slotOf c (2 * (g j).val + if x j then 1 else 0)

@[wire_rule] def levels (x : Tree c n) :=
  run c.dT (start (c := c)) (fun i g => halve g (x i))

/-- Key: current tick and page (dummy for inactive). -/
@[wire_rule] def keys (r : c.Roster n) (g : Casting c n) : Keys c n :=
  fun s j => if s ≤ (r.jobs j).size then some (g j, ((r.jobs j).src s).1) else none

/-- Check transcript; return casting at leaves. -/
def assign (r : c.Roster n) (x : Tree c n) : Prop × Casting c n :=
  let all := levels x
  (∀ i, x i = post (keys r (all i.castSucc)) (x i), all (Fin.last _))

lemma assign_gates (hn : n ≤ c.taskCost) :
    Gates (fun q : c.Roster n × Tree c n => assign q.1 q.2) (c.E / c.J ^ 7) := by
  unfold assign; wire [post_gates hn]; oom

variable (r : c.Roster n)

lemma assign_unique : ∃! x, (assign r x).1 := by
  choose cut good uniq using (fun g => posted (keys r g))
  let path := run c.dT start (fun _ g => halve g (cut g))
  have recu (i : Fin c.dT) : path i.succ = halve (path i.castSucc) (cut (path i.castSucc)) :=
    run_succ ..
  let x := fun i : Fin c.dT => cut (path i.castSucc)
  have e : levels x = path := by
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [recu, levels, run_succ]
      exact congrArg (fun g => halve g (x i)) ih
  refine ⟨x, fun i => ?_, fun y hy => ?_⟩
  · rw [e]; exact good _
  · have yi (i) : y i = cut (levels y i.castSucc) := uniq _ _ (hy i)
    have e' : levels y = path := by
      funext i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [recu, levels, run_succ]
        change halve (levels y _) _ = _
        rw [yi, ih]
    simpa only [e'] using funext yi

lemma sum_visits (g : Casting c n) (t : Tick c) (p : c.Page) :
    (∑ s, visits (keys r g) s (some (t, p))) = load r g t p := by
  unfold visits load
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [keys, Job.uses]
  by_cases h : g j = t <;> simp [h]

/-- Bound child load by summing discrepancy over positions. -/
lemma fork (hn : n ≤ c.taskCost) (g : Casting c n) (x : Bits n)
    (posted : x = post (keys r g) x)
    (fit : ∀ j, 2 * (g j).val + 1 < c.T)
    (t : Tick c) (p : c.Page) :
    ∃ s : Tick c, 2 * c.h * load r (halve g x) t p ≤
      (c.h + 2) * load r g s p + c.maxInputs * (10 * c.h ^ 3) := by
  let s : Tick c := ⟨t.val / 2, by omega⟩
  let b := decide (t.val % 2 = 1)
  have iff (j) : halve g x j = t ↔ g j = s ∧ x j = b := by
    have := fit j
    rw [Fin.ext_iff, Fin.ext_iff (a := g j)]
    cases hj : x j
    · have f : 2 * (g j).val < c.T := by omega
      simp [halve, hj, slotOf, f, s, b]; omega
    · simp [halve, hj, slotOf, this, s, b]; omega
  use s
  rw [← sum_visits, ← sum_visits]
  have eq (i) : visits (keys r (halve g x)) i (some (t, p)) =
      wins (keys r g) x i b (some (s, p)) := by
    unfold visits wins
    apply sum_congr rfl
    intro j _
    simp only [keys]
    by_cases a : i ≤ (r.jobs j).size <;>
      simp only [a, ite_true, ite_false, Option.some.injEq, Prod.mk.injEq, iff] <;>
      split_ifs <;> tauto
  have total := sum_le_sum (s := univ) fun i _ =>
    discrepancy _ _ hn posted i b (some (s, p))
  rw [mul_left_comm c.maxInputs 10]
  simpa only [← eq, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] using total

/-- Allowance per level for scaled loads (load × number of ticks at that level). -/
@[oom_hint] def rent (c : Scale) := c.T ^ 2 / c.s

lemma maximum (c : Scale) : c.quota + c.dT * rent c ≤ c.T ^ 2 := by
  unfold quota
  have : c.dT * rent c ≤ c.T ^ 2 / c.r ^ ⌜1100⌝ := by oom
  have := Nat.div_le_self (c.T ^ 2) (c.r ^ ⌜1100⌝)
  omega

lemma scale_load {i u v : ℕ} (hi : i < c.dT)
    (small : 2 ^ i * u ≤ c.quota + i * rent c)
    (split : 2 * c.h * v ≤ (c.h + 2) * u + c.maxInputs * (10 * c.h ^ 3)) :
    2 ^ (i + 1) * v ≤ c.quota + (i + 1) * rent c := by
  have cap : c.quota + i * rent c ≤ c.T ^ 2 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _).trans (maximum c)
  have bound : 2 * c.T ^ 2 + 2 ^ i * (c.maxInputs * (10 * c.h ^ 3)) ≤ c.h * (rent c) := by oom
  rw [pow_succ]
  apply le_of_mul_le_mul_left _ (show 0 < c.h by oom)
  linarith only [Nat.mul_le_mul_left (2 ^ i) split,
    Nat.mul_le_mul_left c.h small, small, cap, bound]

/-- Correct transcript ensures balanced casting if quota respected. -/
lemma balanced (hn : n ≤ c.taskCost) (x : Tree c n) (h : (assign r x).1)
    (hload : ∀ p, (∑ j, (r.jobs j).uses p) ≤ c.quota) :
    Balanced r (assign r x).2 := by
  intro t p
  have bound (i : Fin (c.dT + 1)) :
      (∀ j, (levels x i j).val < 2 ^ i.val) ∧
      (∀ t, 2 ^ i.val * load r (levels x i) t p ≤ c.quota + i.val * rent c) := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨fun _ => Nat.zero_lt_one, fun t => ?_⟩
      rw [Fin.val_zero, pow_zero, one_mul, zero_mul, add_zero]
      refine le_trans ?_ (hload p)
      exact sum_le_sum fun j _ => by split; exact le_rfl; exact Nat.zero_le _
    | succ i ih =>
      let g := levels x i.castSucc
      have fit (j) : 2 * (g j).val + 1 < 2 ^ (i.val + 1) := by
        have : (g j).val < 2 ^ i.val := ih.1 j
        rw [pow_succ]; omega
      have cap : 2 ^ (i.val + 1) ≤ c.T := by oom
      rw [Fin.val_succ, show levels x i.succ = halve g (x i) from run_succ ..]
      constructor
      · intro j
        have b : 2 * (g j).val + (if x i j then 1 else 0) < 2 ^ (i.val + 1) := by
          have := fit j; split <;> omega
        simp only [halve, slotOf, dite_eq_left (b.trans_le cap)]
        exact b
      · intro t
        obtain ⟨s, sp⟩ := fork r hn g (x i) (h i) (fun j => (fit j).trans_le cap) t p
        exact scale_load i.isLt (ih.2 s) sp
  have q := (bound (Fin.last _)).2 t
  rw [Fin.val_last, ← c.T_eq] at q
  exact le_of_mul_le_mul_left ((q.trans (maximum c)).trans_eq (pow_two _)) (by oom)

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Theater
