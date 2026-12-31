module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tile induction for finitely additive rectangular costs

Elementary numeric device in the coverage argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Filter Topology

/-- An ordered nondegenerate pair of endpoints in the time window. -/
@[ext]
structure Cell (ℓ : ℝ) where
  lo : ℝ
  hi : ℝ
  low : 0 ≤ lo
  pos : lo < hi
  high : hi ≤ ℓ

namespace Cell

variable {ℓ : ℝ}

def full (h : 0 < ℓ) : Cell ℓ := ⟨0, ℓ, le_rfl, h, le_rfl⟩

def width (i : Cell ℓ) := i.hi - i.lo

lemma width_pos (i : Cell ℓ) : 0 < i.width := sub_pos.2 i.pos

instance : PartialOrder (Cell ℓ) where
  le i j := j.lo ≤ i.lo ∧ i.hi ≤ j.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Cell.ext (k.1.antisymm h.1) (h.2.antisymm k.2)

structure Join (i j k : Cell ℓ) : Prop where
  lo : k.lo = i.lo
  hi : k.hi = j.hi
  mid : i.hi = j.lo

lemma Join.width {i j k : Cell ℓ} (h : Join i j k) : k.width = i.width + j.width := by
  simp only [Cell.width, h.lo, h.hi, h.mid]; ring


lemma Join.left_le {i j k : Cell ℓ} (h : Join i j k) : i ≤ k :=
  ⟨h.lo.le, h.mid.le.trans (j.pos.le.trans h.hi.ge)⟩

lemma Join.right_le {i j k : Cell ℓ} (h : Join i j k) : j ≤ k :=
  ⟨h.lo.le.trans (i.pos.le.trans h.mid.le), h.hi.ge⟩

lemma subdiv {δ : ℝ} (hδ : 0 < δ) (p : Cell ℓ → Prop)
    (step : ∀ i j k, Join i j k → p i → p j → p k)
    (small : ∀ i, i.width < δ → p i) (i : Cell ℓ) : p i := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (i.width / δ) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing i with
  | zero => exact small _ (by simpa using hn)
  | succ n ih =>
    let m := (i.lo + i.hi) / 2
    have h : i.lo < m := by dsimp [m]; linarith [i.pos]
    have h' : m < i.hi := by dsimp [m]; linarith [i.pos]
    refine step ⟨_, _, i.low, h, h'.le.trans i.high⟩ ⟨_, _, i.low.trans h.le, h', i.high⟩
      i ⟨rfl, rfl, rfl⟩ (ih _ ?_) (ih _ ?_) <;>
      { dsimp [Cell.width, m] at *; rw [pow_succ] at hn; linarith }

def Adds (f : Cell ℓ → ℝ) : Prop := ∀ ⦃i j k⦄, Join i j k → f k = f i + f j


lemma Adds.mono {f : Cell ℓ → ℝ} (add : Adds f) (nonneg : ∀ i, 0 ≤ f i) : Monotone f := by
  intro i j h
  have a := h.1
  have b := h.2
  let k : Cell ℓ := ⟨j.lo, i.hi, j.low, a.trans_lt i.pos, i.high⟩
  calc
    f i ≤ f k := by
      rcases a.eq_or_lt with a|a
      · rw [show k = i from Cell.ext a rfl]
      · let i' : Cell ℓ := ⟨_, _, j.low, a, i.pos.le.trans i.high⟩
        rw [add (show Join i' i k from ⟨rfl,rfl,rfl⟩)]
        exact le_add_of_nonneg_left (nonneg _)
    _ ≤ f j := by
      rcases b.eq_or_lt with b|b
      · rw [show k = j from Cell.ext rfl b]
      · let i' : Cell ℓ := ⟨_, _, i.low.trans i.pos.le, b, j.high⟩
        rw [add (show Join k i' j from ⟨rfl,rfl,rfl⟩)]
        exact le_add_of_nonneg_right (nonneg _)

structure Bi (f : Cell ℓ → Cell ℓ → ℝ) : Prop where
  x (s) ⦃i j k⦄ : Join i j k → f k s = f i s + f j s
  y (i) : Adds (f i)

/-- Thin tiles; lag support box. -/
structure Thin (r : ℝ) (i j : Cell ℓ) : Prop where
  rpos : 0 < r
  rlt : r < 1
  ylt : j.width < min (-Real.log r) (min ℓ (Real.log 2) / 4)
  xlt : i.width < (1-r)*j.width


lemma Bi.nonneg {f : Cell ℓ → Cell ℓ → ℝ} (bi : Bi f) (hℓ : 0 < ℓ)
    {r : ℝ} (rpos : 0 < r) (rlt : r < 1) (i₀ j₀)
    (small : ∀ i j, Thin r i j → i ≤ i₀ → j ≤ j₀ → 0 ≤ f i j) :
    0 ≤ f i₀ j₀ := by
  have h : 0 < min (-Real.log r) (min ℓ (Real.log 2)/4) := by
    exact lt_min (neg_pos.2 (Real.log_neg rpos rlt)) (by positivity)
  refine subdiv h (fun j => j ≤ j₀ → 0 ≤ f i₀ j) ?_ ?_ j₀ le_rfl
  · intro i j k hj x y g
    rw [bi.y i₀ hj]
    exact add_nonneg (x (hj.left_le.trans g)) (y (hj.right_le.trans g))
  · intro j hj g
    refine subdiv (mul_pos (sub_pos.mpr rlt) j.width_pos)
      (fun i => i ≤ i₀ → 0 ≤ f i j) ?_ ?_ i₀ le_rfl
    · intro i l k hk x y d
      rw [bi.x j hk]
      exact add_nonneg (x (hk.left_le.trans d)) (y (hk.right_le.trans d))
    · intro i hi d
      exact small _ _ ⟨rpos, rlt, hj, hi⟩ d g


lemma Bi.linear {f : Cell ℓ → Cell ℓ → ℝ} (bi : Bi f) (hℓ : 0 < ℓ)
    (small : ∀ r i j, Thin r i j →
      r^5 * (j.width / ℓ) * f i (full hℓ) ≤ f i j)
    (i j) : f i j = j.width / ℓ * f i (full hℓ) := by
  let g (r : ℝ) (i j) := f i j - r^5 * (j.width / ℓ) * f i (full hℓ)
  have a (r) : Bi (g r) := by
    constructor
    · intro l _ _ _ h
      simp only [g, bi.x _ h]
      ring
    · intro l _ _ _ h
      simp only [g, h.width, bi.y _ h]
      ring
  have p (k) : 0 ≤ g 1 i k := by
    have : Continuous (fun x => g x i k) := by unfold g; fun_prop
    refine ge_of_tendsto (this.continuousWithinAt (s := Set.Iio 1) (x := 1)) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by simp)] with r hr
    exact (a r).nonneg hℓ hr.1 hr.2 _ _ fun _ _ thin _ _ => sub_nonneg.2 (small _ _ _ thin)

  have h := ((a 1).y i).mono p (show j ≤ full hℓ from ⟨j.low, j.high⟩)
  rw [show g 1 i (full hℓ) = 0 by simp [g, Cell.width, full, hℓ.ne']] at h
  simpa [g] using sub_eq_zero.1 (le_antisymm h (p _))

lemma Bi.le_zero {f g : Cell ℓ → Cell ℓ → ℝ} (bi : Bi f) (bg : Bi g) (hℓ : 0 < ℓ)
    (i₀ j₀) (C : ℝ)
    (small : ∀ r i j, Thin r i j → i ≤ i₀ → j ≤ j₀ →
      f i j ≤ C * (1-r^5) * g i j) :
    f i₀ j₀ ≤ 0 := by
  suffices f i₀ j₀ ≤ C * (1-(1:ℝ)^5) * g i₀ j₀ by simpa
  have : Continuous (fun x => C*(1-x^5)*g i₀ j₀) := by fun_prop
  refine ge_of_tendsto (this.continuousWithinAt (s := Set.Iio 1) (x := 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by simp)] with r hr
  have b : Bi (fun i j => C*(1-r^5)*g i j-f i j) := by
    constructor
    · intro l _ _ _ h
      rw [bg.x _ h, bi.x _ h]
      ring
    · intro l _ _ _ h
      dsimp
      rw [bg.y _ h, bi.y _ h]
      ring
  exact sub_nonneg.1 (b.nonneg hℓ hr.1 hr.2 _ _ fun _ _ thin i j =>
    sub_nonneg.2 (small _ _ _ thin i j))


/-! ## Thin box geometry -/

def band (i : Cell ℓ) : Set ℝ := Set.Ico i.lo i.hi

open Real

/-- Delays forcing phase transfer from i to j with winding m,
strictly. -/
def safe (i j : Cell ℓ) (m : ℤ) : Set ℝ :=
  Set.Ioo (i.hi-j.hi + m*ℓ) (i.lo-j.lo + m*ℓ)

variable {i j : Cell ℓ}

lemma safe_inner {tx d : ℝ} {m : ℤ} (lo : i.lo ≤ tx) (hi : tx ≤ i.hi)
    (hd : d ∈ safe i j m) :
    tx-d + m*ℓ ∈ Set.Ioo j.lo j.hi := by
  constructor
  · linarith [hd.2]
  · linarith [hd.1]

lemma winding_unique {tx ty : ℝ} {m k : ℤ} (lo : i.lo ≤ tx) (hi : tx ≤ i.hi)
    (hy : ty ∈ Set.Icc 0 ℓ)
    (hd : tx-ty + k*ℓ ∈ safe i j m) :
    k = m ∧ ty ∈ Set.Ioo j.lo j.hi := by
  obtain ⟨a,b⟩ := safe_inner lo hi hd
  have hl : 0 < ℓ := i.low.trans_lt (i.pos.trans_le i.high)
  rcases lt_trichotomy k m with h | rfl | h
  · have : (k:ℝ)+1 ≤ m := by exact_mod_cast h
    nlinarith [hy.1,j.high]
  · exact ⟨rfl, by linarith, by linarith⟩
  · have : (m:ℝ)+1 ≤ k := by exact_mod_cast h
    nlinarith [hy.2,j.low]


variable {r : ℝ}

lemma Thin.fit (h : Thin r i j) (m : ℤ) {T : ℝ} (hT : 0 < T) :
    r^4*T*j.width <
      (i.lo-j.lo + m*ℓ - (i.hi-j.hi + m*ℓ))*(r^2*T) := by
  have x := h.xlt
  have a := h.rpos
  calc
    _ = (r^2*j.width)*(r^2*T) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      calc
        _ ≤ r*j.width := by
          exact mul_le_mul_of_nonneg_right (by nlinarith [h.rlt]) j.width_pos.le
        _ < _ := by unfold width at *; linarith

lemma Thin.x_narrow (h : Thin r i j) : i.width < -log r := by
  refine h.xlt.trans (lt_of_le_of_lt ?_ (lt_min_iff.1 h.ylt).1)
  nlinarith [h.rpos,j.width_pos]

lemma Thin.height (h : Thin r i j) (k : ℤ) :
    r * exp (k*ℓ - i.lo) < exp (k*ℓ - i.hi) := by
  have := h.x_narrow
  unfold width at this
  rw [← exp_log h.rpos, ← exp_add]
  exact exp_lt_exp.mpr (by linarith)


lemma Thin.flip (h : Thin r i j) {k l : ℤ} {d : ℝ}
    (hd : i.hi-j.hi + ((l - k : ℤ):ℝ)*ℓ ≤ d) :
    exp (-d) * (r^2 * exp (l*ℓ - j.lo)) < r * exp (k*ℓ - i.lo) := by
  have a := (lt_min_iff.1 h.ylt).1
  have b := i.width_pos
  unfold width at a b
  push_cast at hd
  rw [← exp_log h.rpos, pow_two]
  repeat rw [← exp_add]
  exact exp_lt_exp.mpr (by linarith)

/-! ## Selecting fixed phase intervals -/


lemma fixed_cells (hℓ : 0 < ℓ) {w : ℝ} (hw : 0 < w) :
    ∃ s : Finset (Cell ℓ), ∀ z : ℝ,
      ∃ j ∈ s, ∃ k : ℤ, z < k*ℓ - j.hi ∧ k*ℓ - j.lo < z+w := by
  let U (i : Cell ℓ) : Set ℝ := Set.Ioo (i.hi-w/2) (i.lo+w/2)
  have cover : Set.Icc 0 ℓ ⊆ ⋃ i, U i := by
    intro t ht
    let i : Cell ℓ := ⟨max 0 (t-w/4), min ℓ (t+w/4), le_max_left ..,
      max_lt (lt_min hℓ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)),
      min_le_left ..⟩
    apply Set.mem_iUnion.2
    refine ⟨i, ?_, ?_⟩
    · linarith [show i.hi ≤ t+w/4 from min_le_right ..]
    · linarith [show t-w/4 ≤ i.lo from le_max_right ..]
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  refine ⟨s, fun z => ?_⟩
  obtain ⟨k,hk⟩ := (existsUnique_sub_zsmul_mem_Ico hℓ (-z-w/2) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  obtain ⟨i,hi,lo,hi'⟩ := Set.mem_iUnion₂.1 (hs ⟨hk.1,hk.2.le⟩)
  refine ⟨i,hi,-k,?_⟩
  push_cast
  constructor <;> linarith

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
