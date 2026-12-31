module

public import OAI.NumberTheory.Langlands.BallField
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Constant-lifting in characteristic p
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.unitBall

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p]

private def Constant (p : ℕ) (x : unitBall K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ x ^ p ^ n = x

omit [Fact p.Prime] [CharP K p] in
private lemma fixed_mul {x : unitBall K} {n : ℕ} (h : x ^ p ^ n = x)
    (m : ℕ) : x ^ p ^ (n*m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

omit [Fact p.Prime] [CharP K p] in
private lemma together {x y : unitBall K} (hx : Constant p x) (hy : Constant p y) :
    ∃ n : ℕ, 0 < n ∧ x ^ p ^ n = x ∧ y ^ p ^ n = y := by
  obtain ⟨n,hn,hx⟩ := hx
  obtain ⟨m,hm,hy⟩ := hy
  exact ⟨_, Nat.mul_pos hn hm, fixed_mul hx m, by rw [mul_comm]; exact fixed_mul hy n⟩

private lemma contract {n : ℕ} (hn : 0 < n) {x y : unitBall K} {r : ℝ}
    (hr : r < 1) (hxy : dist x y ≤ r) :
    dist (x ^ p ^ n) (y ^ p ^ n) ≤ r * dist x y := by
  rw [dist_eq_norm, ← sub_pow_char_pow, norm_pow_eq, ← dist_eq_norm]
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  refine (pow_le_pow_of_le_one dist_nonneg (hxy.trans hr.le)
    (show 2 ≤ p^n from hq)).trans ?_
  rw [sq]; gcongr

private lemma unique {x y : unitBall K} (hx : Constant p x) (hy : Constant p y)
    (h : residue K x = residue K y) : x = y := by
  obtain ⟨n,hn,hx,hy⟩ := together hx hy
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero, ← dist_eq_norm] at h
  by_contra hne
  have le := contract (p := p) hn h (x := x) (y := y) le_rfl
  rw [hx,hy] at le
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hne) h).not_ge le

variable [CompleteSpace K]

private lemma lift_exists {x : resField K} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    ∃ y : unitBall K, residue K y = x ∧ Constant p y := by
  obtain ⟨a,rfl⟩ := residue_surjective K x
  let f (y : unitBall K) := y ^ p ^ n
  let r := dist (f a) a
  have hr : r < 1 := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero, ← dist_eq_norm] at hx
    exact hx
  let s := Metric.closedBall a r
  have hs : Set.MapsTo f s s := by
    intro y hy
    calc
      dist (f y) a ≤ max (dist (f y) (f a)) r := dist_triangle_max _ _ _
      _ ≤ r := max_le ((contract hn hr hy).trans
        ((mul_le_of_le_one_left dist_nonneg hr.le).trans hy)) le_rfl
  have hc : ContractingWith ⟨r, dist_nonneg⟩ (hs.restrict f s s) := by
    refine ⟨hr, LipschitzWith.of_dist_le_mul fun x y => contract hn hr ?_⟩
    exact (dist_triangle_max _ a _).trans
      (max_le x.2 ((dist_comm _ _).trans_le y.2))
  obtain ⟨y,hy,hf,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hs hc
    (Metric.mem_closedBall_self (show 0 ≤ r from dist_nonneg)) (edist_ne_top _ _)
  refine ⟨y, ?_, n, hn, hf⟩
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero, ← dist_eq_norm]
  exact lt_of_le_of_lt hy hr

public lemma exists_section_of_periodic
    (h : ∀ x : resField K, ∃ n : ℕ, 0 < n ∧ x ^ p ^ n = x) :
    ∃ s : resField K →+* unitBall K, ∀ x, residue K (s x) = x := by
  have hex (x : resField K) : ∃ y : unitBall K, residue K y = x ∧ Constant p y := by
    obtain ⟨_,hn,hx⟩ := h x
    exact lift_exists hn hx
  choose f hf hc using hex
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · exact unique (hc _) ⟨1, Nat.succ_pos _, one_pow _⟩ (by simp [hf])
  · intro x y
    obtain ⟨n,hn,hx,hy⟩ := together (hc x) (hc y)
    exact unique (hc _) ⟨n,hn,by rw [mul_pow,hx,hy]⟩ (by simp [hf])
  · exact unique (hc _) ⟨1, Nat.succ_pos _, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
      (by simp [hf])
  · intro x y
    obtain ⟨n,hn,hx,hy⟩ := together (hc x) (hc y)
    exact unique (hc _) ⟨n,hn,by rw [add_pow_char_pow,hx,hy]⟩ (by simp [hf])

omit [CompleteSpace K] in
public lemma section_unique_periodic (s : resField K →+* unitBall K)
    (hs : ∀ t, residue K (s t) = t) (x : unitBall K) (n : ℕ) (hn : 0 < n)
    (hx : x ^ p ^ n = x) :
    s (residue K x) = x :=
  unique ⟨n, hn, by rw [← map_pow, ← map_pow, hx]⟩ ⟨n,hn,hx⟩ (hs _)

end OAI.NumberTheory.Langlands.unitBall
