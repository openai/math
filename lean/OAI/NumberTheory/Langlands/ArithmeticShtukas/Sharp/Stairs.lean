module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Tests

/-!
# Gap identities and station criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

open Finset

@[simp] lemma suffix_neg (x : Weight n) (j) :
    suffixSum (-x) j = - suffixSum x j := by
  simp [suffixSum]

@[simp] lemma suffix_add (x y : Weight n) (j) :
    suffixSum (x + y) j = suffixSum x j + suffixSum y j := by
  simp [suffixSum, sum_add_distrib]

lemma cumulative (t : Weight n) (i : Fin n) :
    ∑ j ∈ Iic i, gap t j = t i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    unfold gap at *
    by_cases h : i.val = 0
    · rw [show Iic i = {i} by ext; simp; omega]
      simp [prev, h]
    let k : Fin n := ⟨i.val-1, by omega⟩
    have val : k.val = i.val-1 := rfl
    have hk : k < i := by omega
    rw [show Iic i = insert i (Iic k) by ext; simp; omega,
      sum_insert (by simpa using hk), ih k hk]
    simp [prev, h, k]

def dot (x y : Weight n) : ℝ := ∑ i, x i * y i

lemma dot_gaps (t x : Weight n) :
    dot t x = ∑ j, gap t j * suffixSum x j := by
  simp_rw [suffixSum, mul_sum]
  symm
  rw [sum_comm' (s' := Iic) (t' := univ)]
  · simp [← sum_mul, cumulative, dot]
  · simp

lemma suffix_ext {x y : Weight n} (h : ∀ j, suffixSum x j = suffixSum y j) : x = y := by
  ext i
  have v : dot (Pi.single i 1) x = dot (Pi.single i 1) y := by
    simp [dot_gaps, h]
  simpa [dot, Pi.single_apply] using v

/-- Suffix positive cone, minus zero. -/
structure Up (x : Weight n) : Prop where
  nonneg : ∀ j, 0 ≤ suffixSum x j
  ne : x ≠ 0

lemma Up.pos {x : Weight n} (up : Up x) : ∃ j, 0 < suffixSum x j := by
  by_contra! h
  exact up.ne <| suffix_ext fun j => by simpa [suffixSum] using (h j).antisymm (up.nonneg j)

lemma Up.grows {x : Weight n} (up : Up x) {ι : Type*} {t : ι → Weight n} {L : Filter ι}
    (sep : ∀ i, Tendsto (fun s => gap (t s) i) L atTop) :
    Tendsto (fun s => dot (t s) x) L atTop := by
  obtain ⟨j, hj⟩ := up.pos
  refine tendsto_atTop_mono' L ?_ ((sep j).atTop_mul_const hj)
  filter_upwards [eventually_all.mpr fun i => (sep i).eventually (eventually_ge_atTop 0)]
    with s hs
  rw [dot_gaps]
  exact single_le_sum (fun i _ => mul_nonneg (hs i) (up.nonneg i)) (mem_univ j)

/-- Work in an integral direction k. -/
def work (k : Lag n) := dot (fun i => (k i : ℝ))

lemma work_add (k : Lag n) (x y : Weight n) :
    work k (x+y) = work k x + work k y := by
  simp [work, dot, mul_add, sum_add_distrib]

lemma work_neg (k : Lag n) (x : Weight n) : work (-k) x = -work k x := by
  simp [work, dot]

def slope : Lag n := fun i => i.val + 1

lemma slope_gap (i : Fin n) : gap (fun j => (slope j : ℝ)) i = 1 := by
  by_cases h : i.val = 0
  · simp [gap, prev, slope, h]
  · simp [gap, prev, slope, h, Nat.cast_sub (show 1 ≤ i.val by omega)]

lemma Up.rises {x : Weight n} (up : Up x) : 0 < work slope x := by
  obtain ⟨j, hj⟩ := up.pos
  rw [work, dot_gaps]
  simp only [slope_gap, one_mul]
  exact sum_pos' (fun i _ => up.nonneg i) ⟨j, mem_univ _, hj⟩

def tailLag (j : Fin n) : Lag n := fun i => if j ≤ i then 1 else 0

lemma tail_work (j : Fin n) (x : Weight n) :
    work (tailLag j) x = suffixSum x j := by
  simp [work, tailLag, dot, suffixSum, ← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

namespace Trial

private lemma order {R : ℝ} (hR : 0 < R) (k : Lag n)
    (nn : ∀ i, 0 ≤ gap (fun j => k j * R) i) : 0 ≤ k ∧ Monotone k := by
  have eqn := cumulative (fun j => k j * R)
  constructor
  · intro i
    have h : 0 ≤ k i * R := (sum_nonneg fun j _ => nn j).trans (eqn i).le
    have := nonneg_of_mul_nonneg_left h hR
    exact_mod_cast this
  · intro i j hij
    have h : k i * R ≤ k j * R := by
      rw [← eqn i, ← eqn j]
      exact sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hij) (fun a _ _ => nn a)
    exact_mod_cast le_of_mul_le_mul_right h hR

variable {t : Trial n}

lemma station (s : Stop n) (hd : ∀ i, |t.δ s i| < t.ε)
    (hg : ∀ i, 2 * t.ε ≤ gap (t.time s) i) :
    t.Station s := by
  have pos := t.ε_pos
  have y := order t.P_pos s.2 (fun i => le_trans (by positivity) (hg i))
  suffices h : ∀ i, 0 ≤ gap (fun j => s.1 j * t.Q) i from
    ⟨(order t.Q_pos s.1 h).1, (order t.Q_pos s.1 h).2, y.1, y.2, hd⟩
  intro i
  have d j := abs_lt.mp (hd j)
  specialize hg i
  unfold gap prev at *
  unfold δ at d
  by_cases h : i.val = 0
  · rw [ite_eq_left h] at *
    linarith [d i]
  rw [ite_eq_right h] at *
  linarith [d i, d ⟨i.val-1, by omega⟩]

variable {L : Filter (Stop n)}

lemma Returns.shift (ret : t.Returns L) (h) (close : ∀ i, |t.δ h i| < t.ε) :
    ∀ᶠ s in L, t.Station (s - h) := by
  have d i : ∀ᶠ s in L, |t.δ (s-h) i| < t.ε := by
    have tend := ((ret.close i).sub_const (t.δ h i)).abs
    filter_upwards [tend.eventually (gt_mem_nhds (by simpa using close i))]
      with s hs
    have eqn : t.δ (s-h) i = t.δ s i - t.δ h i := by
      simp [δ, time]; ring
    rwa [eqn]
  have g i : ∀ᶠ s in L, 2 * t.ε ≤ gap (t.time (s-h)) i := by
    filter_upwards [(ret.sep i).eventually
      (eventually_ge_atTop (2*t.ε + gap (t.time h) i))] with s hs
    have eqn : gap (t.time (s-h)) i = gap (t.time s) i - gap (t.time h) i := by
      simp [gap, prev, time]
      split <;> ring
    rw [eqn]
    exact le_sub_iff_add_le.mpr hs
  filter_upwards [eventually_all.mpr d, eventually_all.mpr g] with s hd hg
  exact station _ hd hg

lemma Returns.station (ret : t.Returns L) : ∀ᶠ s in L, t.Station s := by
  simpa using ret.shift 0 (by simp [δ, time, t.ε_pos])

lemma Returns.multiple (ret : t.Returns L) (m : ℕ) :
    ∀ᶠ s in L, t.Station (m • s) := by
  have d i : ∀ᶠ s in L, |t.δ (m • s) i| < t.ε := by
    have tend := ((ret.close i).const_mul (m : ℝ)).abs
    filter_upwards [tend.eventually (gt_mem_nhds (by simpa using t.ε_pos))]
      with s hs
    rw [show t.δ (m • s) i = m * t.δ s i by simp [δ, time]; ring]
    exact hs
  filter_upwards [eventually_all.mpr d, ret.station] with s hd stat
  exact ⟨fun i => smul_nonneg (Nat.zero_le m) (stat.nonneg_l i),
    fun _ _ h => nsmul_le_nsmul_right (stat.mono_l h) m,
    fun i => smul_nonneg (Nat.zero_le m) (stat.nonneg_k i),
    fun _ _ h => nsmul_le_nsmul_right (stat.mono_k h) m, hd⟩

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
