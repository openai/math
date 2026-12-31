module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Thin

/-!
# Weighted orders

Lowest Taylor weights about a point. Used to read jet dials and
detect divisibility by polynomial grids.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

def focus (x : μ → K) : Poly μ →ₐ[K] Poly μ :=
  aeval (fun i => X i + C (x i))

lemma focus_X (x : μ → K) (i : μ) : focus x (X i) = X i + C (x i) := by simp [focus]
lemma focus_C (x : μ → K) (a : K) : focus x (C a) = C a := by simp [focus]

lemma defocus (x : μ → K) (f : Poly μ) : focus (-x) (focus x f) = f := by
  have : (focus (-x)).comp (focus x) = AlgHom.id _ _ := by
    ext i : 1
    simp [focus_X]
  exact DFunLike.congr_fun this f

lemma focus_ne (x : μ → K) {f : Poly μ} (hf : f ≠ 0) : focus x f ≠ 0 := by
  intro h
  exact hf (by rw [← defocus x f,h,map_zero])

lemma focus_bar (x : μ → K) (i : μ) : focus x (bar i (x i)) = X i := by
  rw [bar,map_sub,focus_X,focus_C,add_sub_cancel_right]

variable [Fintype μ]

def moment (w : μ → ℝ) (e : μ →₀ ℕ) : ℝ := ∑ i, w i * e i

lemma moment_add (w : μ → ℝ) (e e' : μ →₀ ℕ) :
    moment w (e+e') = moment w e + moment w e' := by
  simp [moment,mul_add,Finset.sum_add_distrib]

lemma moment_single (w : μ → ℝ) (i : μ) (k : ℕ) :
    moment w (Finsupp.single i k) = w i * k := by
  classical
  unfold moment
  rw [Fintype.sum_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j h; simp [h]

def High (x : μ → K) (w : μ → ℝ) (s : ℝ) (f : Poly μ) : Prop :=
  ∀ e ∈ (focus x f).support, s ≤ moment w e

open Classical in
def deep (x : μ → K) (w : μ → ℝ) (f : Poly μ) : ℝ :=
  if hf : f ≠ 0 then (focus x f).support.inf'
    (support_nonempty.mpr (focus_ne x hf)) (moment w) else 0

variable {x : μ → K} {w : μ → ℝ} {f g : Poly μ} {s t : ℝ}

lemma moment_nonneg (hw : 0 ≤ w) (e : μ →₀ ℕ) : 0 ≤ moment w e :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)

lemma moment_le (hw : 0 ≤ w) (i : μ) (e : μ →₀ ℕ) : w i * e i ≤ moment w e :=
  Finset.single_le_sum (f := fun j => w j * e j)
    (fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _)) (Finset.mem_univ _)

namespace High

lemma mono (hf : High x w t f) (h : s ≤ t) : High x w s f :=
  fun e he => h.trans (hf e he)

lemma zero : High x w s 0 := by simp [High]

lemma nonneg (hw : 0 ≤ w) : High x w 0 f := fun _ _ => moment_nonneg hw _

lemma add (hf : High x w s f) (hg : High x w s g) : High x w s (f+g) := by
  classical
  intro e he
  rw [map_add] at he
  rcases Finset.mem_union.mp (support_add he) with h|h
  · exact hf _ h
  · exact hg _ h

lemma neg (hf : High x w s f) : High x w s (-f) := by simpa [High] using hf

lemma sub (hf : High x w s f) (hg : High x w s g) : High x w s (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : High x w s f) (hg : High x w t g) : High x w (s+t) (f*g) := by
  classical
  intro e he
  rw [map_mul] at he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  rw [moment_add]
  exact add_le_add (hf a ha) (hg b hb)

lemma of_dvd (hf : High x w s f) (hw : 0 ≤ w) (h : f ∣ g) : High x w s g := by
  obtain ⟨q,rfl⟩ := h
  simpa using hf.mul (nonneg (f:=q) hw)

end High

lemma high_iff (hf : f ≠ 0) : High x w s f ↔ s ≤ deep x w f := by
  rw [deep,dite_eq_left hf,Finset.le_inf'_iff]
  rfl

lemma high_deep : High x w (deep x w f) f := by
  rcases eq_or_ne f 0 with rfl|hf
  · exact High.zero
  · exact (high_iff hf).mpr le_rfl

lemma deep_nonneg (hw : 0 ≤ w) : 0 ≤ deep x w f := by
  rcases eq_or_ne f 0 with rfl|hf
  · simp [deep]
  · exact (high_iff hf).mp (High.nonneg hw)

lemma deep_reached (x : μ → K) (w : μ → ℝ) (hf : f ≠ 0) :
    ∃ e ∈ (focus x f).support, deep x w f = moment w e := by
  rw [deep,dite_eq_left hf]
  exact Finset.exists_mem_eq_inf' _ _

lemma deep_bar (x : μ → K) (w : μ → ℝ) (i : μ) :
    deep x w (bar i (x i)) = w i := by
  obtain ⟨e,h,eq⟩ := deep_reached x w (bar_ne i (x i))
  rw [focus_bar,support_X,Finset.mem_singleton] at h
  rw [eq,h,moment_single,Nat.cast_one,mul_one]

lemma deep_mul (x : μ → K) (w : μ → ℝ) (hf : f ≠ 0) (hg : g ≠ 0) :
    deep x w (f*g) = deep x w f + deep x w g := by
  classical
  refine le_antisymm ?_ ((high_iff (mul_ne_zero hf hg)).mp (high_deep.mul high_deep))
  let base (f : Poly μ) := (focus x f).support.filter (deep x w f = moment w ·)
  have hb {f : Poly μ} (hf : f ≠ 0) : (base f).Nonempty := by
    obtain ⟨e,he,eq⟩ := deep_reached x w hf
    exact ⟨e,Finset.mem_filter.mpr ⟨he,eq⟩⟩
  obtain ⟨a,ha,b,hh,h⟩ := UniqueSums.uniqueAdd_of_nonempty (hb hf) (hb hg)
  obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',eb⟩ := Finset.mem_filter.mp hh
  rw [ea,eb,← moment_add]
  apply high_deep
  rw [map_mul,mem_support_iff,coeff_mul,Finset.sum_eq_single_of_mem (a,b) (by simp)]
  · exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb')
  rintro ⟨i,j⟩ hij hn
  simp only
  by_contra hne
  have hi := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hj := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hij : i+j = a+b := Finset.mem_antidiagonal.mp hij
  have pair : deep x w f = moment w i ∧ deep x w g = moment w j := by
    have eq := congrArg (moment w) hij
    rw [moment_add,moment_add,← ea,← eb] at eq
    constructor <;> linarith only [eq,high_deep (w:=w) i hi,high_deep (w:=w) j hj]
  obtain ⟨rfl,rfl⟩ := h (Finset.mem_filter.mpr ⟨hi,pair.1⟩)
    (Finset.mem_filter.mpr ⟨hj,pair.2⟩) hij
  exact hn rfl

lemma deep_one (x : μ → K) (w : μ → ℝ) : deep x w 1 = 0 := by
  have e := deep_mul x w one_ne_zero one_ne_zero
  rw [one_mul] at e
  linarith only [e]

lemma deep_pow (x : μ → K) (w : μ → ℝ) (hf : f ≠ 0) (k : ℕ) :
    deep x w (f^k) = k * deep x w f := by
  induction k with
  | zero => simp [deep_one]
  | succ k ih =>
    rw [pow_succ,deep_mul _ _ (pow_ne_zero _ hf) hf,ih,Nat.cast_succ,add_mul,one_mul]

lemma peel (hf : f ≠ 0) (h : High x w s (f*g)) (ht : deep x w f + t ≤ s) :
    High x w t g := by
  rcases eq_or_ne g 0 with rfl|hg
  · exact High.zero
  · rw [high_iff (mul_ne_zero hf hg), deep_mul _ _ hf hg] at h
    exact (high_iff hg).mpr (le_of_add_le_add_left (ht.trans h))

omit [Fintype μ] in
lemma exponent_of_dvd (i : μ) (k : ℕ) (h : bar i (x i) ^ k ∣ f)
    {e : μ →₀ ℕ} (he : e ∈ (focus x f).support) : k ≤ e i := by
  have h' := map_dvd (focus x) h
  rw [map_pow,focus_bar] at h'
  exact (X_pow_dvd ..).mp h' _ he

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
