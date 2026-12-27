module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Negligible

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal

/-!
# Archimedean matrix estimates

Elementary closure algebra of the four levels of archimedean estimates.

* `Cheap` and `Heavy` are subrings (log-radius polylog and polynomial respectively).
* `Tiny` and `Ultra` are ideals (radius exponentially small in n² and faster than
  exponentially in any polynomial respectively).
-/

namespace Ops

variable {p : Nat.Primes} {O : Ops p} {I J : Type*} {n : I → ℕ}
variable {a b c : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Fintype (c i)]
variable {X Y : ∀ i, Matrix (a i) (b i) O.R}
variable {S : ∀ i, Matrix (a i) (c i) O.R} {T : ∀ i, Matrix (c i) (b i) O.R}

theorem Cheap.iff : O.Cheap n X ↔
    ∃ d : ℕ, O.Achieves n X (fun i ↦ polylog d (n i)) :=
  Iff.rfl

theorem Cheap.reindex (hx : O.Cheap n X) (f : J → I) :
    O.Cheap (fun j ↦ n (f j)) (fun j ↦ X (f j)) := by
  obtain ⟨d, h⟩ := Cheap.iff.mp hx
  exact ⟨d, h.reindex f⟩

theorem Tiny.iff : O.Tiny n X ↔
    ∃ d : ℝ, 0 < d ∧ O.Achieves n X (fun i ↦ -d * (n i : ℝ)^2) :=
  Iff.rfl

theorem Tiny.reindex (hx : O.Tiny n X) (f : J → I) :
    O.Tiny (fun j ↦ n (f j)) (fun j ↦ X (f j)) := by
  obtain ⟨d, hd, h⟩ := Tiny.iff.mp hx
  exact ⟨d, hd, h.reindex f⟩

theorem Heavy.iff : O.Heavy n X ↔
    ∃ d : ℕ, O.Achieves n X (fun i ↦ (n i : ℝ)^d) :=
  Iff.rfl

theorem Heavy.reindex (hx : O.Heavy n X) (f : J → I) :
    O.Heavy (fun j ↦ n (f j)) (fun j ↦ X (f j)) := by
  obtain ⟨d, h⟩ := Heavy.iff.mp hx
  exact ⟨d, h.reindex f⟩

theorem Ultra.iff : O.Ultra n X ↔
    ∀ d : ℕ, O.Achieves n X (fun i ↦ -((n i : ℝ)^d)) :=
  Iff.rfl

theorem Ultra.reindex (hx : O.Ultra n X) (f : J → I) :
    O.Ultra (fun j ↦ n (f j)) (fun j ↦ X (f j)) := by
  obtain h := Ultra.iff.mp hx
  exact fun d ↦ (h d).reindex f

variable [Laws O]


theorem Cheap.zero : O.Cheap n (fun i ↦ (0 : Matrix (a i) (b i) O.R)) :=
  ⟨1, Achieves.zero⟩

theorem Cheap.neg (hx : O.Cheap n X) : O.Cheap n (fun i ↦ -X i) := by
  obtain ⟨d, h⟩ := Cheap.iff.mp hx
  exact ⟨d, h.neg⟩

theorem Tiny.zero : O.Tiny n (fun i ↦ (0 : Matrix (a i) (b i) O.R)) :=
  ⟨1, one_pos, Achieves.zero⟩

theorem Tiny.neg (hx : O.Tiny n X) : O.Tiny n (fun i ↦ -X i) := by
  obtain ⟨d, hd, h⟩ := Tiny.iff.mp hx
  exact ⟨d, hd, h.neg⟩

theorem Heavy.zero : O.Heavy n (fun i ↦ (0 : Matrix (a i) (b i) O.R)) :=
  ⟨0, Achieves.zero⟩

theorem Heavy.neg (hx : O.Heavy n X) : O.Heavy n (fun i ↦ -X i) := by
  obtain ⟨d, h⟩ := Heavy.iff.mp hx
  exact ⟨d, h.neg⟩

theorem Ultra.zero : O.Ultra n (fun i ↦ (0 : Matrix (a i) (b i) O.R)) :=
  fun _ ↦ Achieves.zero

theorem Ultra.neg (hx : O.Ultra n X) : O.Ultra n (fun i ↦ -X i) := by
  obtain h := Ultra.iff.mp hx
  exact fun d ↦ (h d).neg

theorem Cheap.add (hx : O.Cheap n X) (hy : O.Cheap n Y) : O.Cheap n (fun i ↦ X i + Y i) := by
  obtain ⟨d, hx⟩ := Cheap.iff.mp hx
  obtain ⟨e, hy⟩ := Cheap.iff.mp hy
  refine Cheap.iff.mpr ⟨max d e + 1, hx.add hy ?_⟩
  filter_upwards [event_polylog_one n d, event_polylog_one n e, event_polylog_add n d e]
    with i h h' h''
  constructor <;> linarith only [h,h',h'']

theorem Tiny.add (hx : O.Tiny n X) (hy : O.Tiny n Y) : O.Tiny n (fun i ↦ X i + Y i) := by
  obtain ⟨d, hd, hx⟩ := Tiny.iff.mp hx
  obtain ⟨e, he, hy⟩ := Tiny.iff.mp hy
  obtain ⟨g, hg, hg'⟩ := exists_between (lt_min hd he)
  refine Tiny.iff.mpr ⟨g, hg, hx.add hy ?_⟩
  filter_upwards [event_nat n 1,
    event_linear_sq n 1 (sub_pos.mpr (lt_min_iff.mp hg').1),
    event_linear_sq n 1 (sub_pos.mpr (lt_min_iff.mp hg').2)]
  intro i h₁ h₂ h₃
  constructor <;> linarith only [h₁,h₂,h₃]


theorem Heavy.add (hx : O.Heavy n X) (hy : O.Heavy n Y) : O.Heavy n (fun i ↦ X i + Y i) := by
  obtain ⟨d, hx⟩ := Heavy.iff.mp hx
  obtain ⟨e, hy⟩ := Heavy.iff.mp hy
  refine Heavy.iff.mpr ⟨max d e + 1, hx.add hy ?_⟩
  filter_upwards [event_nat n 1, event_pow_add n d e] with i hi h
  constructor
  · exact (add_le_add le_rfl (one_le_pow₀ hi)).trans h
  · rw [add_comm]; exact (add_le_add (one_le_pow₀ hi) le_rfl).trans h

theorem Ultra.add (hx : O.Ultra n X) (hy : O.Ultra n Y) : O.Ultra n (fun i ↦ X i + Y i) := by
  rw [Ultra.iff] at hx hy ⊢
  intro k
  refine (hx (max k 0 + 1)).add (hy (max k 0 + 1)) ?_
  filter_upwards [event_pow_add n k 0] with i h
  rw [pow_zero] at h
  constructor <;> linarith only [h]

theorem Tiny.cheap (hx : O.Tiny n X) : O.Cheap n X := by
  obtain ⟨d, hd, hx⟩ := Tiny.iff.mp hx
  refine Cheap.iff.mpr ⟨1, hx.mono (Eventually.of_forall fun i ↦ ?_)⟩
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hd]) (sq_nonneg _)).trans (polylog_nonneg ..)


theorem Cheap.heavy (hx : O.Cheap n X) : O.Heavy n X := by
  obtain ⟨d, hx⟩ := Cheap.iff.mp hx
  refine Heavy.iff.mpr ⟨2, hx.mono ?_⟩
  simpa only [one_mul] using event_polylog_sq n d one_pos

omit [Laws O] in
theorem Ultra.tiny (hx : O.Ultra n X) : O.Tiny n X := by
  refine ⟨1, one_pos, ?_⟩
  simpa only [neg_one_mul] using hx 2

theorem Cheap.mul (hs : O.Cheap n S) (ht : O.Cheap n T) :
    O.Cheap n (fun i ↦ S i * T i) := by
  obtain ⟨d, hs⟩ := Cheap.iff.mp hs
  obtain ⟨e, ht⟩ := Cheap.iff.mp ht
  exact Cheap.iff.mpr ⟨max d e + 1, hs.mul ht (event_polylog_add n d e)⟩

theorem Heavy.mul (hs : O.Heavy n S) (ht : O.Heavy n T) :
    O.Heavy n (fun i ↦ S i * T i) := by
  obtain ⟨d, hs⟩ := Heavy.iff.mp hs
  obtain ⟨e, ht⟩ := Heavy.iff.mp ht
  exact Heavy.iff.mpr ⟨max d e + 1, hs.mul ht (event_pow_add n d e)⟩


theorem Tiny.mul_cheap (hs : O.Tiny n S) (ht : O.Cheap n T) :
    O.Tiny n (fun i ↦ S i * T i) := by
  obtain ⟨d, hd, hs⟩ := Tiny.iff.mp hs
  obtain ⟨e, ht⟩ := Cheap.iff.mp ht
  refine Tiny.iff.mpr ⟨d/2, by positivity, hs.mul ht ?_⟩
  filter_upwards [event_polylog_sq n e (half_pos hd)] with i h
  linarith only [h]

theorem Cheap.mul_tiny (hs : O.Cheap n S) (ht : O.Tiny n T) :
    O.Tiny n (fun i ↦ S i * T i) := by
  obtain ⟨e, hs⟩ := Cheap.iff.mp hs
  obtain ⟨d, hd, ht⟩ := Tiny.iff.mp ht
  refine Tiny.iff.mpr ⟨d/2, by positivity, hs.mul ht ?_⟩
  filter_upwards [event_polylog_sq n e (half_pos hd)] with i h
  linarith only [h]

theorem Ultra.mul_heavy (hs : O.Ultra n S) (ht : O.Heavy n T) :
    O.Ultra n (fun i ↦ S i * T i) := by
  rw [Ultra.iff] at hs ⊢
  obtain ⟨e, ht⟩ := Heavy.iff.mp ht
  intro k
  specialize hs (max k e + 1)
  refine hs.mul ht ?_
  filter_upwards [event_pow_add n k e] with i h
  linarith only [h]

theorem Heavy.mul_ultra (hs : O.Heavy n S) (ht : O.Ultra n T) :
    O.Ultra n (fun i ↦ S i * T i) := by
  rw [Ultra.iff] at ht ⊢
  obtain ⟨e, hs⟩ := Heavy.iff.mp hs
  intro k
  specialize ht (max k e + 1)
  refine hs.mul ht ?_
  filter_upwards [event_pow_add n k e] with i h
  linarith only [h]


theorem Cheap.wiring [∀ i, DecidableEq (b i)] (h : ∀ i, O.Wiring (X i)) :
    O.Cheap n X := by
  refine ⟨1, (Negligible.zero n).of_le fun i ↦ ?_⟩
  exact (Laws.cost_mono _ (polylog_nonneg ..)).trans (Laws.cost_wire (h i)).le

omit [Laws O] in
theorem Wiring.one {a : Type} [DecidableEq a] : O.Wiring (1 : Matrix a a O.R) := by
  intro r
  exact .inr ⟨r, fun j ↦ by simp [Matrix.one_apply, eq_comm]⟩

theorem Cheap.one [∀ i, DecidableEq (a i)] :
    O.Cheap n (fun i ↦ (1 : Matrix (a i) (a i) O.R)) :=
  Cheap.wiring (fun _ ↦ Wiring.one)

theorem Achieves.scalar [∀ i, DecidableEq (a i)] {r s : I → ℝ}
    (h : ∀ᶠ i in comap n atTop, |r i| ≤ Real.exp (s i)) :
    O.Achieves n (fun i ↦ r i • (1 : Matrix (a i) (a i) O.R)) s := by
  refine (Negligible.zero n).mono (h.mono fun i hi ↦ ?_)
  exact (Laws.cost_smul _ (by simpa using hi)).trans (Laws.cost_wire Wiring.one).le


/-- Scalar bound corresponding to Cheap. -/
def Cheaply (n : I → ℕ) (r : I → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in comap n atTop, |r i| ≤ Real.exp (polylog d (n i))

/-- Scalar bound corresponding to Heavy. -/
def Heavily (n : I → ℕ) (r : I → ℝ) : Prop :=
  ∃ d : ℕ, ∀ᶠ i in comap n atTop, |r i| ≤ Real.exp ((n i : ℝ)^d)

variable {r : I → ℝ}

theorem Cheaply.const (n : I → ℕ) (c : ℝ) : Cheaply n (fun _ ↦ c) := by
  refine ⟨1, ?_⟩
  filter_upwards [event_log n |c|] with i h
  rw [polylog, pow_one]
  linarith only [h,Real.add_one_le_exp (Real.log (n i))]

theorem Cheaply.heavily (h : Cheaply n r) : Heavily n r := by
  obtain ⟨d, h⟩ := h
  refine ⟨2, ?_⟩
  filter_upwards [h,event_polylog_sq n d one_pos] with _ h h'
  rw [one_mul] at h'
  exact h.trans (Real.exp_le_exp.mpr h')

theorem Heavily.const (n : I → ℕ) (c : ℝ) : Heavily n (fun _ ↦ c) :=
  (Cheaply.const ..).heavily

theorem Cheap.scalar [∀ i, DecidableEq (a i)] (h : Cheaply n r) :
    O.Cheap n (fun i ↦ r i • (1 : Matrix (a i) (a i) O.R)) := by
  obtain ⟨d,h⟩ := h
  exact Cheap.iff.mpr ⟨d,Achieves.scalar h⟩


theorem Heavy.scalar [∀ i, DecidableEq (a i)] (h : Heavily n r) :
    O.Heavy n (fun i ↦ r i • (1 : Matrix (a i) (a i) O.R)) := by
  obtain ⟨d,h⟩ := h
  exact Heavy.iff.mpr ⟨d,Achieves.scalar h⟩

theorem Cheap.rsmul (hx : O.Cheap n X) (h : Cheaply n r) :
    O.Cheap n (fun i ↦ r i • X i) := by
  classical
  let : ∀ i, Fintype (a i) := fun _ ↦ Fintype.ofFinite _
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    (Cheap.scalar (O := O) (a := a) h).mul hx

theorem Cheap.qsmul (hx : O.Cheap n X) (q : ℚ) :
    O.Cheap n (fun i ↦ q • X i) := by
  simpa only [Rat.cast_smul_eq_qsmul] using hx.rsmul (Cheaply.const n q)

theorem Cheap.nsmul (hx : O.Cheap n X) (k : ℕ) :
    O.Cheap n (fun i ↦ k • X i) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hx.rsmul (Cheaply.const n k)

theorem Tiny.rsmul (hx : O.Tiny n X) (h : Cheaply n r) :
    O.Tiny n (fun i ↦ r i • X i) := by
  classical
  let : ∀ i, Fintype (a i) := fun _ ↦ Fintype.ofFinite _
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    (Cheap.scalar (O := O) (a := a) h).mul_tiny hx

theorem Tiny.qsmul (hx : O.Tiny n X) (q : ℚ) :
    O.Tiny n (fun i ↦ q • X i) := by
  simpa only [Rat.cast_smul_eq_qsmul] using hx.rsmul (Cheaply.const n q)

theorem Tiny.nsmul (hx : O.Tiny n X) (k : ℕ) :
    O.Tiny n (fun i ↦ k • X i) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hx.rsmul (Cheaply.const n k)

theorem Heavy.rsmul (hx : O.Heavy n X) (h : Heavily n r) :
    O.Heavy n (fun i ↦ r i • X i) := by
  classical
  let : ∀ i, Fintype (a i) := fun _ ↦ Fintype.ofFinite _
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    (Heavy.scalar (O := O) (a := a) h).mul hx

theorem Heavy.qsmul (hx : O.Heavy n X) (q : ℚ) :
    O.Heavy n (fun i ↦ q • X i) := by
  simpa only [Rat.cast_smul_eq_qsmul] using hx.rsmul (Heavily.const n q)

theorem Heavy.nsmul (hx : O.Heavy n X) (k : ℕ) :
    O.Heavy n (fun i ↦ k • X i) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hx.rsmul (Heavily.const n k)

theorem Ultra.rsmul (hx : O.Ultra n X) (h : Heavily n r) :
    O.Ultra n (fun i ↦ r i • X i) := by
  classical
  let : ∀ i, Fintype (a i) := fun _ ↦ Fintype.ofFinite _
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    (Heavy.scalar (O := O) (a := a) h).mul_ultra hx

theorem Ultra.qsmul (hx : O.Ultra n X) (q : ℚ) :
    O.Ultra n (fun i ↦ q • X i) := by
  simpa only [Rat.cast_smul_eq_qsmul] using hx.rsmul (Heavily.const n q)

theorem Ultra.nsmul (hx : O.Ultra n X) (k : ℕ) :
    O.Ultra n (fun i ↦ k • X i) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hx.rsmul (Heavily.const n k)


theorem Cheap.sub (hx : O.Cheap n X) (hy : O.Cheap n Y) :
    O.Cheap n (fun i ↦ X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Cheap.sum {s : Finset J} {X : J → ∀ i, Matrix (a i) (b i) O.R}
    (h : ∀ j ∈ s, O.Cheap n (X j)) :
    O.Cheap n (fun i ↦ ∑ j ∈ s, X j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Cheap.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun _ hm ↦ h _ (by simp [hm])))

theorem Tiny.sub (hx : O.Tiny n X) (hy : O.Tiny n Y) :
    O.Tiny n (fun i ↦ X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Tiny.sum {s : Finset J} {X : J → ∀ i, Matrix (a i) (b i) O.R}
    (h : ∀ j ∈ s, O.Tiny n (X j)) :
    O.Tiny n (fun i ↦ ∑ j ∈ s, X j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Tiny.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun _ hm ↦ h _ (by simp [hm])))

theorem Heavy.sub (hx : O.Heavy n X) (hy : O.Heavy n Y) :
    O.Heavy n (fun i ↦ X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Heavy.sum {s : Finset J} {X : J → ∀ i, Matrix (a i) (b i) O.R}
    (h : ∀ j ∈ s, O.Heavy n (X j)) :
    O.Heavy n (fun i ↦ ∑ j ∈ s, X j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Heavy.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun _ hm ↦ h _ (by simp [hm])))

theorem Ultra.sub (hx : O.Ultra n X) (hy : O.Ultra n Y) :
    O.Ultra n (fun i ↦ X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Ultra.sum {s : Finset J} {X : J → ∀ i, Matrix (a i) (b i) O.R}
    (h : ∀ j ∈ s, O.Ultra n (X j)) :
    O.Ultra n (fun i ↦ ∑ j ∈ s, X j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Ultra.zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun _ hm ↦ h _ (by simp [hm])))


section
variable {K : I → Type*} [∀ i, Fintype (K i)]
    {X : ∀ i, K i → Matrix (a i) (b i) O.R}

private theorem log_le (n : I → ℕ) (k : ℕ) :
    ∀ᶠ i in comap n atTop, k * Real.log (n i) ≤ polylog 2 (n i) := by
  filter_upwards [event_log n k] with i h
  rw [polylog, sq]
  exact mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)

theorem Cheap.sum_fiber
    (h : O.Cheap (fun i : Sigma K ↦ n i.1) (fun i ↦ X i.1 i.2))
    (k : ℕ) (hcard : ∀ᶠ i in comap n atTop, Fintype.card (K i) ≤ n i ^ k) :
    O.Cheap n (fun i ↦ ∑ j, X i j) := by
  obtain ⟨d, h⟩ := Cheap.iff.mp h
  refine Cheap.iff.mpr ⟨max d 2 + 1,
    Achieves.sum (s := fun i ↦ polylog d (n i)) h k hcard ?_⟩
  filter_upwards [log_le n k, event_polylog_add n d 2] with i h h'
  exact (add_le_add le_rfl h).trans h'

theorem Tiny.sum_fiber
    (h : O.Tiny (fun i : Sigma K ↦ n i.1) (fun i ↦ X i.1 i.2))
    (k : ℕ) (hcard : ∀ᶠ i in comap n atTop, Fintype.card (K i) ≤ n i ^ k) :
    O.Tiny n (fun i ↦ ∑ j, X i j) := by
  obtain ⟨d, hd, h⟩ := Tiny.iff.mp h
  refine Tiny.iff.mpr ⟨d/2, by positivity,
    Achieves.sum (s := fun i ↦ -d * (n i : ℝ)^2) h k hcard ?_⟩
  filter_upwards [log_le n k,event_polylog_sq n 2 (half_pos hd)]
  intros; linarith


theorem Heavy.sum_fiber
    (h : O.Heavy (fun i : Sigma K ↦ n i.1) (fun i ↦ X i.1 i.2))
    (k : ℕ) (hcard : ∀ᶠ i in comap n atTop, Fintype.card (K i) ≤ n i ^ k) :
    O.Heavy n (fun i ↦ ∑ j, X i j) := by
  obtain ⟨d, h⟩ := Heavy.iff.mp h
  refine Heavy.iff.mpr ⟨max d 2 + 1,
    Achieves.sum (s := fun i ↦ (n i : ℝ)^d) h k hcard ?_⟩
  filter_upwards [log_le n k,event_polylog_sq n 2 one_pos,event_pow_add n d 2]
  intros; linarith

theorem Ultra.sum_fiber
    (h : O.Ultra (fun i : Sigma K ↦ n i.1) (fun i ↦ X i.1 i.2))
    (k : ℕ) (hcard : ∀ᶠ i in comap n atTop, Fintype.card (K i) ≤ n i ^ k) :
    O.Ultra n (fun i ↦ ∑ j, X i j) := by
  rw [Ultra.iff] at h ⊢
  intro d
  refine Achieves.sum (s := fun i ↦ -((n i : ℝ)^(max d 2 + 1))) (h _) k hcard ?_
  filter_upwards [log_le n k,event_polylog_sq n 2 one_pos,event_pow_add n d 2]
  intros; linarith

end

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
