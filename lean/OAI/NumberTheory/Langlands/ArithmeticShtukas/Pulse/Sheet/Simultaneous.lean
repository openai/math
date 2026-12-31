module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.BiteCost
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Rebate
import OAI.NumberTheory.Langlands.Digit.Geometry.Chase
import OAI.NumberTheory.Langlands.Digit.Geometry.Gap
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

/-!
# Simultaneous charge by an intersection

The cost of a sum of cuts can be bounded below by using a common test
lattice, here the intersection at duration L (before heat and projection).
This is the local estimate behind the disjoint-case height saving.

Only need a predecessor one turn earlier. Order the pieces by lower
endpoint and account for a rebate at each piece's own insertion step.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

open Digit Digit.Geometry.Chase Fr LatticeModifications.Period MeasureTheory Real Set

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (S : Sheet ι κ) {p : Nat.Primes} {θ : Equiv.Perm ι}
  {g b : GL ι ℚ_[p.val]} {U : Fr p.val ι} {T : ℝ}

local notation "G" => physical p.val (Rel g b)
local notation "P" => logP p.val

local notation "M" => fun i => path (oneAt S i) p.val θ U g
local notation "X" => fun i => Fr.path g b (M i)

public lemma Short.width {a z : ℝ} (h : Short a z) (p : Nat.Primes) :
    z - a ≤ logP p.val := by
  have le : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  apply le_trans _ (log_le_log (by norm_num) le)
  exact h.2.trans (le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num)))

variable [Fr.API p.val] [ShellAPI] [PPower p.val (Rel g b)]

private lemma sup_paid (split : FrSplit U g) (i : κ) (h : Short (S.lo i) (S.hi i))
    (bounds : Bounds g b (M i) T) (high : P * exp (S.hi i-P) ≤ T)
    (y) (win : (G).Window 0 T y)
    (earlier : ∀ j, S.lo j < S.lo i → y ≤ X j T) :
    S.rebate p θ i ≤ (G).cost (y ⊔ X i T) := by
  have ht : 0 ≤ T := (mul_pos (logP_pos _) (exp_pos _)).le.trans high
  rw [rebate, credit]
  split
  case isFalse =>
    have wx := (path_ray bounds).window ⟨ht,le_rfl⟩
    simpa using (window_sup win wx).cost_lower
  next cov =>
    have w := h.width p
    have cover (r : ℝ) (hr : r ∈ Ioc (S.lo i) (S.hi i)) (_ : r ∈ univ) :
        ∃ Z : Sheet ι Unit, 0 < Z.count (r-P) (θ (S.color i)) ∧
          y ≤ Fr.path g b (Z.path p.val θ U g) T := by
      obtain ⟨j,e,mem⟩ := (S.count_pos ..).mp (cov r hr)
      have lt := mem.1.trans_le (by linarith [hr.2] : r-P ≤ S.lo i)
      exact ⟨S.oneAt j, (count_single_pos ..).mpr ⟨e,mem⟩, earlier j lt⟩
    apply le_trans _ (prev_cost bounds w high split win MeasurableSet.univ cover)
    simp only [indicator_univ, sub_eq_add_neg, exp_add, gold]
    rw [integral_const_mul, integral_mul_const, ← intervalIntegral.integral_of_le h.1.le,
      integral_exp]
    exact le_of_eq (by ring)

omit [Fintype κ] [ShellAPI] [PPower p.val (Rel g b)] in
private lemma piece_ray (i : κ) (bounds : Bounds g b (M i) T) :
    (G).Ray T (S.len i) (X i) := by
  have h := path_ray bounds
  dsimp only at h
  rwa [Sheet.rate, oneAt, total_single] at h

private lemma walk (split : FrSplit U g) (h : ∀ i, Short (S.lo i) (S.hi i))
    (bounds : ∀ i, Bounds g b (M i) T)
    (B : ℝ) (high : ∀ i, P * exp (S.hi i-P) ≤ B)
    (s : Finset κ) (lower : ∀ i ∈ s, ∀ j, S.lo j < S.lo i → j ∈ s) :
    ∃ V, Walk G T V ∧
      (∀ i ∈ s, ∀ t, V t ≤ X i t) ∧
      ∀ t ∈ Icc 0 T,
        (G).cost (V t) ≤ t * ∑ i ∈ s, S.len i ∧
        (B ≤ t → (G).cost (V t) ≤ t * (∑ i ∈ s, S.len i) - ∑ i ∈ s, S.rebate p θ i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      exact ⟨_, walk_std, by simp, by simp [Geometry.cost_std]⟩
    obtain ⟨i,hi,last⟩ := s.exists_max_image S.lo ne
    let r := s.erase i
    have lr : ∀ k ∈ r, ∀ j, S.lo j < S.lo k → j ∈ r := by
      intro k hk j le
      have hk' := (Finset.mem_erase.mp hk).2
      exact Finset.mem_erase.mpr ⟨ne_of_apply_ne _ (le.trans_le (last k hk')).ne, lower k hk' j le⟩
    obtain ⟨V,w,tight,c⟩ := ih r (Finset.erase_ssubset hi) lr
    have ray := S.piece_ray i (bounds i)
    refine ⟨_,w.inf (walk_ray ray), ?_, ?_⟩
    · intro j hj t
      by_cases e : j = i
      · subst j; exact inf_le_right
      · exact inf_le_left.trans (tight j (Finset.mem_erase.mpr ⟨e,hj⟩) t)
    intro t ht
    have vx := ray.window ht
    have vt := w.win ht.1 ht.2
    have cost : (G).cost (V t ⊓ X i t) + (G).cost (V t ⊔ X i t) =
        (G).cost (V t) + t * S.len i := by
      rw [(G).cost_inf_add_cost_sup vt.valid vx.valid, ray.cost ht]
    rw [← s.add_sum_erase S.len hi, ← s.add_sum_erase (S.rebate p θ) hi]
    constructor
    · have nn : 0 ≤ (G).cost (V t ⊔ X i t) := by simpa using (window_sup vt vx).cost_lower
      linarith only [cost, (c t ht).1, nn]
    · intro le
      have earlier : ∀ j, S.lo j < S.lo i → V t ≤ X j t := fun j lt =>
        tight j (Finset.mem_erase.mpr ⟨ne_of_apply_ne _ lt.ne, lower i hi j lt⟩) t
      have pay := S.sup_paid split i (h i) ((bounds i).mono ht.2) ((high i).trans le) _ vt earlier
      linarith only [cost, (c t ht).2 le, pay]

/-- Test for the simultaneous height charge. `B` may be fixed,
`L` large, `T` arbitrarily large after. -/
public theorem simultaneous (split : FrSplit U g)
    (h : ∀ i, Short (S.lo i) (S.hi i))
    (bounds : ∀ i, Bounds g b (M i) T)
    {B L : ℝ} (hB : 0 ≤ B) (high : ∀ i, logP p.val * exp (S.hi i-logP p.val) ≤ B)
    (hL : B ≤ L) (hT : L ≤ T) :
    ∃ z, (G).Window 0 L z ∧
      (G).dSq (G).std z ≤ L^2*S.total - 2*(L-B)*S.refund p θ ∧
      ∀ i, (G).dSq z (X i T) ≤ (T-L)^2*S.len i + (G).dSq (G).std z := by
  obtain ⟨V,w,tight,c⟩ := S.walk split h bounds B high Finset.univ (by simp)
  have win := w.win (hB.trans hL) hT
  refine ⟨_,win,w.rebate hB hL hT ?_ ?_,?_⟩
  · exact fun t ht => (c t ⟨ht.1, ht.2.trans hT⟩).1
  · exact fun t ht => (c t ⟨hB.trans ht.1, ht.2.trans hT⟩).2 ht.1
  · intro i
    have ray := S.piece_ray i (bounds i)
    exact pursue ray (hB.trans hL) hT le_rfl win.valid
      ((G).gap_of_le win.valid (ray.window ⟨hB.trans hL,hT⟩).valid (tight i (Finset.mem_univ _) L))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
