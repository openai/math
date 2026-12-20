module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Deck
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Deck

open Filter Topology

variable {ι : Type*} (l : Filter ι) (D : ι → Deck)

/-- Convergence to zero in second mean. -/
def Tiny (f : ∀ i, (D i).α → ℝ) : Prop :=
  Tendsto (fun i => (D i).avg fun a => f i a ^ 2) l (𝓝 0)

/-- Bounded in second mean. -/
def Bdd (f : ∀ i, (D i).α → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ((D i).avg fun a => f i a ^ 2) ≤ C

/-- All moments bounded. -/
def Moments (f : ∀ i, (D i).α → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ i in l, ((D i).avg fun a => |f i a| ^ n) ≤ C

theorem small_zero : Tiny l D (fun _ _ => 0) := by
  simpa [Tiny] using tendsto_const_nhds (x := (0:ℝ)) (f := l)

theorem moments_const (c : ℝ) : Moments l D (fun _ _ => c) :=
  fun n => ⟨|c| ^ n, .of_forall fun i => ((D i).avg_const _).le⟩

variable {l D} {f g h : ∀ i, (D i).α → ℝ}

theorem Tiny.congr (hf : Tiny l D f) (he : ∀ i a, f i a = g i a) : Tiny l D g :=
  (show f = g from funext fun i => funext (he i)) ▸ hf

theorem Moments.congr (hf : Moments l D f) (he : ∀ i a, f i a = g i a) : Moments l D g :=
  (show f = g from funext fun i => funext (he i)) ▸ hf

theorem Moments.bdd (hf : Moments l D f) : Bdd l D f := by
  simpa only [Bdd, sq_abs] using hf 2

theorem Tiny.bdd (hf : Tiny l D f) : Bdd l D f :=
  ⟨1, hf.eventually (ge_mem_nhds zero_lt_one)⟩

theorem Tiny.neg (hf : Tiny l D f) : Tiny l D (fun i a => -f i a) := by
  simpa only [Tiny, neg_sq]

theorem Moments.neg (hf : Moments l D f) : Moments l D (fun i a => -f i a) := by
  simpa only [Moments, abs_neg]

theorem small_of_le {b : ι → ℝ}
    (hle : ∀ᶠ i in l, ((D i).avg fun a => f i a ^ 2) ≤ b i)
    (hb : Tendsto b l (𝓝 0)) :
    Tiny l D f :=
  squeeze_zero' (.of_forall fun i => (D i).avg_nonneg fun _ => sq_nonneg _) hle hb

theorem Tiny.add (hf : Tiny l D f) (hg : Tiny l D g) :
    Tiny l D (fun i a => f i a + g i a) := by
  refine small_of_le (.of_forall fun i => (D i).avg_add_sq_le ..) ?_
  unfold Tiny at hf hg
  simpa only [add_zero, mul_zero] using (hf.add hg).const_mul 4

theorem Tiny.sub (hf : Tiny l D f) (hg : Tiny l D g) :
    Tiny l D (fun i a => f i a - g i a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Tiny.const_mul (c : ℝ) (hf : Tiny l D f) :
    Tiny l D (fun i a => c * f i a) := by
  unfold Tiny at *
  simpa only [mul_pow, avg_const_mul, mul_zero] using hf.const_mul (c ^ 2)

theorem Tiny.mul_const (c : ℝ) (hf : Tiny l D f) :
    Tiny l D (fun i a => f i a * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem Tiny.sub_trans (hf : Tiny l D (fun i a => f i a - g i a))
    (hg : Tiny l D (fun i a => g i a - h i a)) :
    Tiny l D (fun i a => f i a - h i a) :=
  (hf.add hg).congr fun _ _ => sub_add_sub_cancel ..

theorem Tiny.sub_symm (hf : Tiny l D (fun i a => f i a - g i a)) :
    Tiny l D (fun i a => g i a - f i a) :=
  hf.neg.congr fun _ _ => neg_sub ..

theorem Moments.add (hf : Moments l D f) (hg : Moments l D g) :
    Moments l D (fun i a => f i a + g i a) := by
  intro n
  obtain ⟨c, hc⟩ := hf n
  obtain ⟨e, he⟩ := hg n
  refine ⟨2 ^ n * (c + e), ?_⟩
  filter_upwards [hc, he] with i hi hj
  exact ((D i).avg_add_pow_le ..).trans <|
    mul_le_mul_of_nonneg_left (add_le_add hi hj) (pow_nonneg (by norm_num) _)

theorem Moments.sub (hf : Moments l D f) (hg : Moments l D g) :
    Moments l D (fun i a => f i a - g i a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Moments.mul (hf : Moments l D f) (hg : Moments l D g) :
    Moments l D (fun i a => f i a * g i a) := by
  intro n
  obtain ⟨c, hc⟩ := hf (n * 2)
  obtain ⟨e, he⟩ := hg (n * 2)
  refine ⟨c + e, ?_⟩
  filter_upwards [hc, he] with i hi hj
  apply le_trans _ (add_le_add hi hj)
  rw [← avg_add]
  apply avg_le
  intro a
  rw [abs_mul, mul_pow, pow_mul, pow_mul]
  linarith only [sq_nonneg (|f i a| ^ n - |g i a| ^ n),
    sq_nonneg (|f i a| ^ n), sq_nonneg (|g i a| ^ n)]

theorem Moments.pow (hf : Moments l D f) (n : ℕ) :
    Moments l D (fun i a => f i a ^ n) := by
  intro m
  simpa only [abs_pow, pow_mul] using hf (n * m)

section
variable {κ : Type*} {s : Finset κ} {x : κ → ∀ i, (D i).α → ℝ}

theorem moments_sum (hx : ∀ k ∈ s, Moments l D (x k)) :
    Moments l D (fun i a => ∑ k ∈ s, x k i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact moments_const _ _ _
  | insert k s h ih =>
    rw [Finset.forall_mem_insert] at hx
    simp only [Finset.sum_insert h]
    exact hx.1.add (ih hx.2)

theorem small_sum (hx : ∀ k ∈ s, Tiny l D (x k)) :
    Tiny l D (fun i a => ∑ k ∈ s, x k i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact small_zero ..
  | insert k s h ih =>
    rw [Finset.forall_mem_insert] at hx
    simp only [Finset.sum_insert h]
    exact hx.1.add (ih hx.2)
end

private theorem of_sq {x : ι → ℝ} (hx : Tendsto (fun i => (x i)^2) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using hx.sqrt

theorem Tiny.avg_zero (hf : Tiny l D f) :
    Tendsto (fun i => (D i).avg (f i)) l (𝓝 0) :=
  of_sq <| squeeze_zero (fun _ => sq_nonneg _) (fun _ => avg_sq_le ..) hf

theorem Tiny.avg_abs_zero (hf : Tiny l D f) :
    Tendsto (fun i => (D i).avg fun a => |f i a|) l (𝓝 0) := by
  have h' : Tiny l D (fun i a => |f i a|) := by simpa only [Tiny, sq_abs]
  exact h'.avg_zero

theorem Tiny.avg_mul_zero (hf : Tiny l D f) (hg : Bdd l D g) :
    Tendsto (fun i => (D i).avg fun a => f i a * g i a) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := hg
  unfold Tiny at hf
  apply of_sq
  have hh := hf.mul_const c
  rw [zero_mul] at hh
  refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hh
  filter_upwards [hc] with i hi
  exact (avg_mul_sq_le ..).trans <| mul_le_mul_of_nonneg_left hi (avg_nonneg _ fun _ => sq_nonneg _)

theorem cross_compare {f' g' : ∀ i, (D i).α → ℝ}
    (df : Tiny l D fun i a => f i a - f' i a)
    (dg : Tiny l D fun i a => g i a - g' i a)
    (hf : Bdd l D f') (hg : Bdd l D g') :
    Tendsto (fun i => (D i).avg (fun a => f i a * g i a) -
      (D i).avg (fun a => f' i a * g' i a)) l (𝓝 0) := by
  have h := ((df.avg_mul_zero dg.bdd).add (df.avg_mul_zero hg)).add (dg.avg_mul_zero hf)
  rw [add_zero, add_zero] at h
  apply h.congr
  intro i
  rw [← avg_add, ← avg_add, ← avg_sub]
  exact avg_congr _ fun _ => by ring

theorem moments_compare (hf : Moments l D f) (hg : Moments l D g)
    (h : Tiny l D fun i a => f i a - g i a) (n : ℕ) :
    Tendsto (fun i => (D i).avg (fun a => f i a ^ n) -
      (D i).avg (fun a => g i a ^ n)) l (𝓝 0) := by
  have hb : Moments l D (fun i a =>
      ∑ k ∈ Finset.range n, f i a ^ k * g i a ^ (n - 1 - k)) :=
    moments_sum fun k _ => (hf.pow k).mul (hg.pow _)
  apply (h.avg_mul_zero hb.bdd).congr
  intro i
  rw [← avg_sub]
  exact avg_congr _ fun _ => (mul_comm ..).trans (geom_sum₂_mul ..)

end OAI.NumberTheory.BSD.RADCOM.C05.Deck
