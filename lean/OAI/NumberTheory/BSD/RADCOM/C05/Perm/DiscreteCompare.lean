module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Discrete
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Combination

/-!
# Separated signs have large Rademacher width: discrete maximum principle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations.Discrete
open scoped BigOperators
open Real PermCharge

open Finset
variable {S I : Type} [Fintype I] [DecidableEq I]

def rademacher (W : (S → ℝ) → ℝ) (b : I → S → ZMod 2) : ℝ :=
  𝔼 z : I → ZMod 2, W (∑ i, signVal (z i) • signVec (b i))

def combine (b : I → S → ZMod 2) (z : I → ZMod 2) : (I → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x := ∑ i, (x i * signVal (z i)) • signVec (b i)
  map_add' := by simp [add_mul, add_smul, sum_add_distrib]
  map_smul' := by simp [mul_assoc, mul_smul, smul_sum]

def sym (b : I → S → ZMod 2) (G : (S → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  𝔼 z : I → ZMod 2, G (combine b z x)

variable {W G : (S → ℝ) → ℝ}

theorem Width.sym_le (h : Width W) (b : I → S → ZMod 2)
    {M : ℝ} (hM : 0 ≤ M) {x} (hx : ∀ i, |x i| ≤ M) :
    sym b W x ≤ M * rademacher W b := by
  let u := M * rademacher W b
  have c : Convex ℝ {x | sym b W x ≤ u} := by
    rintro y (hy : sym b W y ≤ u) y' (hy' : sym b W y' ≤ u) r s hr hs hrs
    calc
      sym b W (r • y + s • y') ≤ r * sym b W y + s * sym b W y' := by
        unfold sym
        rw [mul_expect, mul_expect, ← expect_add_distrib]
        apply expect_le_expect
        intro z _
        rw [map_add, map_smul, map_smul]
        apply (h.add ..).trans
        rw [h.smul, h.smul, abs_of_nonneg hr, abs_of_nonneg hs]
      _ ≤ r * u + s * u := by gcongr
      _ = u := by rw [← add_mul, hrs, one_mul]
  have mem : x ∈ convexHull ℝ (Set.univ.pi (fun _ : I => {-M, M})) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
    exact abs_le.mp (hx i)
  refine convexHull_min ?_ c mem
  rintro y hy
  change sym b W y ≤ M * rademacher W b
  have this (i) : ∃ e, y i = M * signVal e := by
    rcases hy i (Set.mem_univ _) with a|a
    · exact ⟨1, by simp [a]⟩
    · exact ⟨0, by simpa using a⟩
  choose e he using this
  rw [sym, rademacher, mul_expect]
  apply le_of_eq
  refine Fintype.expect_equiv (Equiv.addLeft e) _ _ fun z => ?_
  have k : combine b z y = M • ∑ i, signVal ((e + z) i) • signVec (b i) := by
    simp [combine, he, signVal_add, smul_sum, smul_smul, mul_assoc]
  rw [k, h.smul, abs_of_nonneg hM]
  rfl

def delta (i : I) : I → ℝ := fun j => if i = j then 1 else 0

theorem dd_sym (b : I → S → ZMod 2) (x) (i) :
    dd (sym b G) x (delta i) =
      𝔼 z, dd G (combine b z x) (signVec (b i)) := by
  rw [dd]
  unfold sym
  rw [mul_expect, ← expect_add_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun z _ => ?_
  have k : combine b z (delta i) = signVal (z i) • signVec (b i) := by
    simp [combine, delta, ite_mul, ite_smul]
  rw [map_add, map_sub, k, dd]
  rcases eq_zero_or_one (z i) with h|h
  · simp [h]
  · simp [h, sub_eq_add_neg, add_comm]

/-- Coordinates where there is room for an unbiased step. -/
def live (M : ℝ) (x : I → ℝ) := univ.filter fun i => |x i| ≤ M - 1

def ss (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

theorem dd_ss (x : I → ℝ) (i) : dd ss x (delta i) = 2 := by
  simp only [dd, ss, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  have k : 2 = ∑ j, 2 * (delta i j)^2 := by simp [delta]
  exact (sum_congr rfl (fun _ _ => by ring)).trans k.symm

/-- Maximum principle on a cube. A strictly positive trace of discrete
second differences while the squared radius is at most R forces the
function to oscillate by at least R times the trace rate / 4. -/
theorem cube [Nonempty I] (V : (I → ℝ) → ℝ)
    {M R c B : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (upper : ∀ x, (∀ i, |x i| ≤ M) → V x ≤ V 0 + B)
    (tr : ∀ x, (∀ i, |x i| ≤ M) → ss x ≤ R →
      Fintype.card I * (4*c) ≤ ∑ i ∈ live M x, dd V x (delta i)) :
    c * R ≤ B := by
  by_contra! lt
  -- Improve V - c * ss by at least c each step.
  suffices ∀ n : ℕ, ∃ x, (∀ i, |x i| ≤ M) ∧ V 0 + c * (ss x + n) ≤ V x by
    obtain ⟨n,hn⟩ := exists_nat_gt R
    obtain ⟨x,hx,k⟩ := this n
    have hss : 0 ≤ ss x := sum_nonneg fun _ _ => sq_nonneg _
    linarith [upper x hx, mul_nonneg hc.le hss, mul_lt_mul_of_pos_left hn hc]
  intro n
  induction n with
  | zero => exact ⟨0, by simp [hM, ss]⟩
  | succ n ih =>
    obtain ⟨x,hx,k⟩ := ih
    have hss : ss x ≤ R := by
      apply le_of_mul_le_mul_left _ hc
      linarith [upper x hx, show 0 ≤ c * n by positivity]
    obtain ⟨i, hi, d⟩ : ∃ i ∈ live M x, 4*c ≤ dd V x (delta i) := by
      have t := tr x hx hss
      suffices (live M x).Nonempty by
        by_contra! h
        apply not_lt_of_ge t
        apply (sum_lt_sum_of_nonempty this h).trans_le
        rw [sum_const, nsmul_eq_mul]
        gcongr
        apply card_le_univ
      by_contra! h
      rw [h, sum_empty] at t
      have : 0 < Fintype.card I := Fintype.card_pos
      exact not_lt_of_ge t (by positivity)
    have m := abs_le.mp (mem_filter.mp hi).2
    have mx₁ (j) : |(x + delta i) j| ≤ M := by
      by_cases e : i = j
      · subst j; simp [delta, abs_le]; constructor <;> linarith
      · simpa [delta,e] using hx j
    have mx₂ (j) : |(x - delta i) j| ≤ M := by
      by_cases e : i = j
      · subst j; simp [delta, abs_le]; constructor <;> linarith
      · simpa [delta,e] using hx j
    push_cast
    by_contra! h
    unfold dd at d
    have s := dd_ss x i
    unfold dd at s
    linarith [h _ mx₁, h _ mx₂, congrArg (c * ·) s]

variable {b : I → S → ZMod 2}

theorem Separates.live_half {M m : ℝ} (h : Separates b univ m) (hM : 2 ≤ M)
    {x} (hx : ss x ≤ M^2 * m / 8) :
    Separates b (live M x) (m/2) := by
  apply h.reduce
  suffices ((univ.filter fun i => i ∉ live M x).card : ℝ) * (M/2)^2 ≤ ss x by
    apply le_of_mul_le_mul_right _ (show 0 < (M/2)^2 by positivity)
    linarith
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro i _
  split
  · rename_i e
    have k : M - 1 < |x i| := by simpa [live] using e
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact sq_nonneg _

variable [Fintype S] [Nonempty I] {d : ℝ}
local notation "N" => (Fintype.card I : ℝ)

private theorem estimate [DecidableEq S] (h : Width W) (hd : 0 < d)
    (sep : Separates b univ (d * N))
    (a : S → ZMod 2) (T : ℕ) (M : ℝ) (g : Regular W (shifts S) G)
    {w : ℝ} (hw : 0 < w) (wle : w ≤ W (signVec a)) (ht : 0 < T)
    (err : ∀ x, |G x - W x| ≤ T * w / 8) (hM : 2 ≤ M)
    (small : M * rademacher W b ≤ T * w / 8) :
    (d*T*w/32) * (M^2 * (d*N)/8) ≤ T^2 * (M * rademacher W b) := by
  apply cube (sym b (pot G (signVec a) T)) (by linarith : 0 ≤ M) (by positivity)
  · intro x hx
    calc
      _ ≤ sym b (pot G (signVec a) T) 0 + T^2 * sym b W x := by
        unfold sym
        rw [mul_expect, ← expect_add_distrib]
        apply expect_le_expect
        intro z _
        rw [map_zero]
        exact pot_le g.lip ..
      _ ≤ _ := by gcongr; exact h.sym_le b (by linarith) hx
  · intro x hx hr
    have k := sep.live_half hM hr
    have p : 0 ≤ d*N/2 := by positivity
    have tr := expect_le_expect (s := (univ : Finset (I → ZMod 2))) fun z _ =>
      g.trace_pot h err a T (combine b z x) p k
    rw [← mul_expect, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect,
        expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm] at tr
    simp_rw [dd_sym]
    have e : sym b W x ≤ T * w / 8 := (h.sym_le b (by linarith) hx).trans small
    have e₂ : T*w ≤ 2*T*W (signVec a) - 4*(T*w/8 + sym b W x) := by
      linarith [mul_le_mul_of_nonneg_left wle (Nat.cast_nonneg T)]
    have q := (mul_le_mul_of_nonneg_left e₂ p).trans tr
    linarith only [q]

theorem Width.compare (h : Width W) (hd : 0 < d) (hd' : d ≤ 1)
    (sep : Separates b univ (d * N)) (a : S → ZMod 2) :
    d^2 / 256 * W (signVec a) * √N ≤ rademacher W b := by
  classical
  let w := W (signVec a)
  rcases (h.nonneg (signVec a)).eq_or_lt with e|hw
  · rw [← e, mul_zero, zero_mul]
    exact expect_nonneg fun _ _ => h.nonneg _
  change 0 < w at hw
  obtain ⟨G,B,g,err⟩ := h.exists_regular finite_shifts
  have np : 0 < N := by exact_mod_cast Fintype.card_pos
  obtain ⟨T,t⟩ := exists_nat_gt (max (8*B/w) (2*√N))
  obtain ⟨e,s⟩ := max_le_iff.mp t.le
  have tp : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) s
  let M := T / √N
  have mh : 2 ≤ M := (le_div_iff₀ (by positivity)).mpr s
  have mp : 0 < M := lt_of_lt_of_le (by norm_num) mh
  have mt : M * √N = T := div_mul_cancel₀ _ (by positivity)
  rw [div_le_iff₀ hw] at e
  by_contra! k
  have k' : M * rademacher W b < d^2/256 * w * T := by
    rw [← mt, mul_left_comm _ M]
    exact mul_lt_mul_of_pos_left k mp
  have small : M * rademacher W b ≤ T*w/8 := by
    apply k'.le.trans
    rw [show T*w/8 = (32:ℝ)/256 * w * T by ring]
    gcongr
    exact (pow_le_one₀ hd.le hd').trans (by norm_num)
  have q := estimate h hd sep a T M g hw le_rfl (by exact_mod_cast tp)
    (fun x => (err x).trans (by linarith)) mh small
  have mt' : M^2 * N = T^2 := by rw [← mt, mul_pow, sq_sqrt np.le]
  rw [mul_left_comm (M^2), mt'] at q
  linarith only [q, mul_lt_mul_of_pos_left k' (show 0 < (T:ℝ)^2 by positivity)]

end OAI.NumberTheory.BSD.RADCOM.Permutations.Discrete
