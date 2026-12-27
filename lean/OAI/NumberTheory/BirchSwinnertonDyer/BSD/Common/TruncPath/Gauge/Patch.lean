module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Words

/-!
# Word ball patching

Given weighted samples in a finite group, partition into bounded diameter
patches such that most samples are away from the boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open Filter Topology

namespace Gauge
open Finset
open scoped Classical

variable {G : Type*} [Group G] (L : Gauge G)

def dist (x y) := L.size (x⁻¹ * y)

lemma dist_self (x) : L.dist x x = 0 := by simp [dist,size,L.one]

lemma dist_comm (x y) : L.dist x y = L.dist y x := by
  unfold dist size
  rw [← L.inv, mul_inv_rev, inv_inv]

lemma dist_triangle (x y z) : L.dist x z ≤ L.dist x y + L.dist y z := by
  unfold dist size
  rw [← Nat.cast_add, Nat.cast_le]
  simpa [mul_assoc] using L.mul (x⁻¹*y) (y⁻¹*z)

def Safe (d : ℝ) (f : G → G) (x : G) : Prop :=
  ∀ y, L.dist x y ≤ d → f y = f x

variable [Fintype G]

def vol (r : ℝ) : ℝ := ∑ x, if L.size x ≤ r then 1 else 0

lemma total (r : ℝ) (x : G) :
    (∑ y, if L.dist x y ≤ r then (1:ℝ) else 0) = L.vol r :=
  Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun z => if L.size z ≤ r then (1:ℝ) else 0)


lemma vol_lower {r : ℝ} (hr : 0 ≤ r) : 1 ≤ L.vol r := by
  unfold vol
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) (mem_univ (1:G)))
  simp [size,L.one,hr]

lemma vol_upper (r : ℝ) : L.vol r ≤ Nat.card G := calc
  _ ≤ ∑ _x : G, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
  _ = _ := by simp [Nat.card_eq_fintype_card]


lemma radius {d : ℝ} (hd : 0 ≤ d) {t B : ℕ} (ht : 0 < t)
    (hb : L.vol (2*d*t*(B+1)) ≤ 2^B) :
    ∃ r : ℝ, 0 ≤ r ∧ r+d ≤ 2*d*t*(B+1) ∧
      L.vol (r+2*d) ≤ (1+(t:ℝ)⁻¹)*L.vol r := by
  have tt : 0 < (t:ℝ) := by positivity
  by_contra! bad
  have k (i : ℕ) (hi : i ≤ t*(B+1)) :
      (1+(t:ℝ)⁻¹)^i ≤ L.vol (2*d*i) := by
    induction i with
    | zero => rw [pow_zero]; exact L.vol_lower (by positivity)
    | succ i ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ']
      have b : (i:ℝ)+1 ≤ t*(B+1) := by exact_mod_cast hi
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
        (bad _ (by positivity) (by nlinarith)).le
  have kt : 2 ≤ (1+(t:ℝ)⁻¹)^t := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [inv_pos.mpr tt]) _)
    rw [mul_inv_cancel₀ tt.ne']; norm_num
  apply lt_irrefl ((2:ℝ)^B)
  calc
    _ < (2:ℝ)^(B+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    _ ≤ (1+(t:ℝ)⁻¹)^(t*(B+1)) := by rw [pow_mul]; gcongr
    _ ≤ _ := (k _ le_rfl).trans (by push_cast; rw [← mul_assoc]; exact hb)


def fixBall (f : G → G) (r : ℝ) (z : G) (x : G) :=
  if L.dist x z ≤ r then z else f x

omit [Fintype G] in
lemma safe_inner (f : G → G) {d r : ℝ} (hd : 0 ≤ d) {z x}
    (h : L.dist x z ≤ r) :
    L.Safe d (L.fixBall f (r+d) z) x := by
  intro y hy
  have hyz : L.dist y z ≤ r+d := (L.dist_triangle y x z).trans (by rw [L.dist_comm y x]; linarith)
  simp [fixBall, hyz, show L.dist x z ≤ r+d by linarith]

omit [Fintype G] in
lemma safe_outer (f : G → G) {d r : ℝ} (hd : 0 ≤ d) {z x} (h : ¬ L.dist x z ≤ r+2*d)
    (k : L.Safe d f x) : L.Safe d (L.fixBall f (r+d) z) x := by
  intro y hy
  have hyz : ¬ L.dist y z ≤ r+d := by linarith [L.dist_triangle x y z]
  simp [fixBall, hyz, show ¬ L.dist x z ≤ r+d by linarith, k y hy]

def score (d : ℝ) (f : G → G) (x : G) : ℝ :=
  if L.Safe d f x then 1 else 0


lemma avg (f : G → G) {d : ℝ} (hd : 0 ≤ d) (r : ℝ) (x : G) :
    L.vol r - L.vol (r+2*d) * L.score d f x ≤
      ∑ z, (L.score d (L.fixBall f (r+d) z) x - L.score d f x) := by
  rw [← L.total r x, ← L.total (r+2*d) x, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  unfold score
  by_cases h : L.dist x z ≤ r
  · simp [h,show L.dist x z ≤ r+2*d by linarith,L.safe_inner f hd h]
  rw [_root_.ite_eq_right h]
  by_cases h' : L.dist x z ≤ r+2*d
  · rw [_root_.ite_eq_left h']
    split_ifs <;> norm_num
  rw [_root_.ite_eq_right h']
  by_cases k : L.Safe d f x
  · simp [k,L.safe_outer f hd h' k]
  · simp [k]; split <;> norm_num


variable {I : Type*} [Fintype I]

lemma best {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (u : I → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f, (∀ x, L.dist x (f x) ≤ r+d) ∧
      L.vol r * ∑ i, w i ≤ L.vol (r+2*d) * ∑ i, L.score d f (u i) * w i := by
  let P (f : G → G) := ∀ x, L.dist x (f x) ≤ r+d
  have : Nonempty {f // P f} := ⟨id,fun x => by dsimp; rw [L.dist_self]; positivity⟩
  obtain ⟨⟨f,hf⟩,mx⟩ := Finite.exists_max
    (fun f : {f // P f} => ∑ i, L.score d f.1 (u i) * w i)
  refine ⟨f,hf,sub_nonpos.mp ?_⟩
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  simp_rw [← mul_assoc, ← sub_mul]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (L.avg f hd r (u i)) (hw i))).trans ?_
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_nonpos fun z _ => ?_
  have k : P (L.fixBall f (r+d) z) := by
    intro x; unfold fixBall; split
    · assumption
    · exact hf x
  simp_rw [sub_mul,sum_sub_distrib]
  exact sub_nonpos.mpr (mx ⟨_,k⟩)


/-- Patches with small weighted boundary loss. -/
theorem patch {d : ℝ} (hd : 0 ≤ d) {t B : ℕ} (ht : 0 < t)
    (hb : L.vol (2*d*t*(B+1)) ≤ 2^B)
    (u : I → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f : G → G, (∀ x, L.dist x (f x) ≤ 2*d*t*(B+1)) ∧
      ∑ i with ¬ L.Safe d f (u i), w i ≤ (t:ℝ)⁻¹ * ∑ i, w i := by
  obtain ⟨r,hr,rd,v⟩ := L.radius hd ht hb
  obtain ⟨f,hf,h⟩ := L.best hd hr u w hw
  refine ⟨f,fun x => (hf x).trans rd, ?_⟩
  simp only [score,ite_mul,one_mul,zero_mul,← sum_filter] at h
  set p := fun i => L.Safe d f (u i)
  rw [← sum_filter_add_sum_filter_not univ p] at h ⊢
  set a := ∑ i with p i, w i
  set b := ∑ i with ¬ p i, w i
  have ha : 0 ≤ a := sum_nonneg fun i _ => hw i
  have hb' : 0 ≤ b := sum_nonneg fun i _ => hw i
  have k : a+b ≤ (1+(t:ℝ)⁻¹)*a := by
    apply le_of_mul_le_mul_left _ (show 0 < L.vol r by linarith [L.vol_lower hr])
    rw [← mul_assoc,mul_comm (L.vol r) (1+_)]
    exact h.trans (mul_le_mul_of_nonneg_right v ha)
  change b ≤ _
  nlinarith only [k,hb',show 0 ≤ (t:ℝ)⁻¹ by positivity]

/-- Version with a cardinality bound on the whole group. -/
theorem patches {d : ℝ} (hd : 0 ≤ d) {t B : ℕ} (ht : 0 < t) (hb : Nat.card G ≤ 2^B)
    (u : I → G) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f : G → G, (∀ x, L.dist x (f x) ≤ 2*d*t*(B+1)) ∧
      ∑ i with ¬ L.Safe d f (u i), w i ≤ (t:ℝ)⁻¹ * ∑ i, w i :=
  L.patch hd ht ((L.vol_upper _).trans (by exact_mod_cast hb)) u w hw

end Gauge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
