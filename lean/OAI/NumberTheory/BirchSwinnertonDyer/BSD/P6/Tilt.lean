module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RMat.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import Mathlib.Order.CountableDenseLinearOrder


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

namespace RMat

variable {X Y Z : RList}

/-- Hard gap gain. -/
def gap (X Y : RList) (k : ℕ) (i : Y) (j : X) : ℝ :=
  if Y.d i < k * X.d j then X.d j else 0

lemma gap_nonneg (k : ℕ) (i : Y) (j : X) : 0 ≤ gap X Y k i j := by
  unfold gap; split <;> positivity

lemma gap_le (k : ℕ) (i : Y) (j : X) :
    gap X Y k i j ≤ X.d j := by
  unfold gap; split
  · exact le_rfl
  · positivity

lemma gap_mono {k l : ℕ} (h : k ≤ l) (i : Y) (j : X) :
    gap X Y k i j ≤ gap X Y l i j := by
  by_cases h' : Y.d i < k * X.d j
  · simp [gap, h', h'.trans_le (Nat.mul_le_mul_right _ h)]
  · rw [gap, _root_.ite_eq_right h']; exact gap_nonneg ..

lemma gap_triangle {m n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ m * n) (i : Z) (j : Y) (k : X) :
    gap X Z r i k ≤ gap Y Z m i j + gap X Y n j k := by
  by_cases hy : Y.d j < n * X.d k
  · exact le_add_of_nonneg_of_le (gap_nonneg ..) (by
      rw [gap.eq_def X Y, _root_.ite_eq_left hy]; exact gap_le ..)
  rw [gap.eq_def X Y, _root_.ite_eq_right hy, add_zero]
  by_cases hz : Z.d i < r * X.d k
  · have h : Z.d i < m * Y.d j :=
      hz.trans_le ((Nat.mul_le_mul_right _ hr).trans (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (not_lt.mp hy)))
    rw [gap, _root_.ite_eq_left hz, gap, _root_.ite_eq_left h, Nat.cast_le]
    exact (Nat.le_mul_of_pos_left _ hn).trans (not_lt.mp hy)
  · rw [gap, _root_.ite_eq_right hz]; exact gap_nonneg ..

lemma pay_gap {k : ℕ} (hk : 1 ≤ k) (i : Y) (j : X) :
    X.r j - (Y.r i : ℝ) ≤ gap X Y k i j := by
  apply le_trans _ (gap_mono hk i j)
  rw [gap, one_mul]
  split
  · exact (sub_le_self _ (by positivity)).trans (Nat.cast_le.mpr (X.r_le _))
  · rename_i h
    exact sub_nonpos.mpr (Nat.cast_le.mpr (Nat.sqrt_le_sqrt (not_lt.mp h)))

omit [CostCat C] in
/-- Pointwise re-scaling by levels. -/
def tilt (f : RMat W X Y) (n : X → ℝ) (o : Y → ℝ) : RMat W X Y :=
  fun i j => Real.exp (o i - n j) • f i j

omit [CostCat C] in
lemma tilt_apply (f : RMat W X Y) (n : X → ℝ) (o : Y → ℝ) (i : Y) (j : X) :
    f.tilt n o i j = Real.exp (o i - n j) • f i j :=
  rfl

section
omit [CostCat C]

variable (n n' : X → ℝ) (o o' : Y → ℝ)

@[simp] lemma zero_tilt : (0 : RMat W X Y).tilt n o = 0 := by
  ext; simp [tilt_apply]

lemma add_tilt (f g : RMat W X Y) :
    (f + g).tilt n o = f.tilt n o + g.tilt n o := by
  ext; simp [tilt_apply]

@[simp] lemma neg_tilt (f : RMat W X Y) :
    (-f).tilt n o = -(f.tilt n o) := by
  ext; simp [tilt_apply]

lemma sub_tilt (f g : RMat W X Y) :
    (f - g).tilt n o = f.tilt n o - g.tilt n o := by
  simp [sub_eq_add_neg, add_tilt]

lemma t_tilt (f : RMat W X Y) :
    f.t.tilt o n = (f.tilt (-n) (-o)).t := by
  ext; simp [tilt_apply, sub_eq_add_neg, add_comm]

lemma diag_tilt (a : End W) :
    (diag X a).tilt n n = diag X a := by
  classical
  ext i j
  rw [tilt_apply, diag_apply]
  split
  · subst j; simp
  · simp

lemma tilt_tilt (f : RMat W X Y) :
    (f.tilt n o).tilt n' o' = f.tilt (n + n') (o + o') := by
  ext
  rw [tilt_apply, tilt_apply, tilt_apply, smul_smul, ← Real.exp_add]
  simp only [Pi.add_apply]
  ring_nf

@[simp] lemma tilt_zero (f : RMat W X Y) : f.tilt 0 0 = f := by
  ext; simp [tilt_apply]

@[simp] lemma tilt_tilt_neg (f : RMat W X Y) :
    (f.tilt n o).tilt (-n) (-o) = f := by simp [tilt_tilt]

@[simp] lemma tilt_neg_tilt (f : RMat W X Y) :
    (f.tilt (-n) (-o)).tilt n o = f := by simp [tilt_tilt]

lemma tilt_injective :
    Function.Injective (fun f : RMat W X Y => f.tilt n o) :=
  Function.LeftInverse.injective (g := fun f : RMat W X Y => f.tilt (-n) (-o)) (tilt_tilt_neg n o)

end

lemma mul_tilt (f : RMat W Y Z) (g : RMat W X Y)
    (n : X → ℝ) (m : Y → ℝ) (o : Z → ℝ) :
    (f * g).tilt n o = f.tilt m o * g.tilt n m := by
  ext i k
  rw [tilt_apply, mul_apply, mul_apply, ← tsum_const_smul'']
  apply tsum_congr
  intro j
  rw [tilt_apply, tilt_apply, smul_mul_smul_comm, ← Real.exp_add, sub_add_sub_cancel]

end RMat

variable [CostLinear ℝ C]

namespace Decays

variable {I : Type*} {u p g : I → ℝ} {a : ℝ} {f : I → End (Formal.of W)}

/-- To multiply by exp(l) and boost the gain by g, it suffices that
`l + δ*g` have arbitrarily small slope in the original gain. -/
lemma boost (hf : Decays u a p f) (l : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ c : ℝ, 0 < c → ∃ M : ℝ, ∀ i, l i + δ * g i ≤ c * p i + M) :
    Decays u a (fun i => p i + g i) (fun i => Real.exp (l i) • f i) := by
  obtain ⟨b, c, _, hc, hw⟩ := hf.pm
  obtain ⟨M, hm⟩ := h _ (half_pos hc)
  apply of_pm (fun i => add_nonneg (hp i) (hg i)) (lt_min (half_pos hc) hδ)
  refine (hw.smul (c := fun i => Real.exp (l i)) (v := l) (by
    simp [abs_of_pos (Real.exp_pos _)])).of_le_add (Poly.const _ M) fun i => ?_
  linarith [hm i,
    mul_le_mul_of_nonneg_right (min_le_left (c / 2) δ) (hp i),
    mul_le_mul_of_nonneg_right (min_le_right (c / 2) δ) (hg i)]

end Decays

lemma mul_sqrt_le (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : ℕ, A * d.sqrt ≤ c * d + M := by
  refine ⟨A ^ 2 / (4 * c), by positivity, fun d => ?_⟩
  have h : (d.sqrt : ℝ) ^ 2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h hc.le) _)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (2 * c * d.sqrt - A)]

namespace RMat

variable {X Y : RList}

lemma r_mul_le {i : X} {j : Y} {k : ℕ} (h : k ^ 2 * X.d i ≤ Y.d j) :
    (k : ℝ) * X.r i ≤ Y.r j := by
  norm_cast
  exact Nat.le_sqrt'.mpr (by rw [mul_pow]; exact
    (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans h)

end RMat

lemma RList.r_sqrt_le (X : RList) (i : X) : (X.r i : ℝ) ≤ Real.sqrt (X.d i) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' (X.d i))

lemma RList.sqrt_le_r (X : RList) (i : X) : Real.sqrt (X.d i) ≤ X.r i + 1 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast (X.lt_sq_r i).le⟩

/-- Levels `-s * √d`. -/
def RList.level (X : RList) (s : ℝ) (i : X) : ℝ :=
  -s * Real.sqrt (X.d i)

namespace RMat

variable {X Y : RList} {a s t : ℝ} {f : RMat W X Y}

private lemma boost_aux {k : ℕ} (hf : Decay a (gap X Y k) f)
    (hs : s ≤ 2) (ht : 1 ≤ t)
    {g : Y → X → ℝ} (hn : ∀ i j, 0 ≤ g i j) (hg : ∀ i j, g i j ≤ gain X Y i j)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ i j, k * X.d j ≤ Y.d i →
      s * X.r j - t * Y.r i + δ * g i j ≤ 0) :
    Decay a (fun i j => gap X Y k i j + g i j)
      (f.tilt (X.level s) (Y.level t)) := by
  refine Decays.boost (g := fun p : Y × X => g p.1 p.2) hf
    (fun p => Y.level t p.1 - X.level s p.2)
    (fun _ => gap_nonneg ..) (fun _ => hn ..) hδ ?_
  intro c hc
  obtain ⟨M, hM, H⟩ := mul_sqrt_le 3 hc
  refine ⟨M + 2, ?_⟩
  rintro ⟨i, j⟩
  dsimp only [RList.level]
  rw [neg_mul, neg_mul, neg_sub_neg]
  have hh : s * Real.sqrt (X.d j) - t * Real.sqrt (Y.d i) ≤ s * X.r j - t * Y.r i + 2 := by
    nlinarith only [hs, ht, X.r_sqrt_le j, Y.r_sqrt_le i, X.sqrt_le_r j]
  suffices s * X.r j - t * Y.r i + δ * g i j ≤ c * gap X Y k i j + M by
    linarith only [hh,this]
  rw [gap]
  split
  · apply le_trans _ (H (X.d j))
    change _ ≤ 3 * (X.r j : ℝ)
    unfold gain at hg
    linarith [hg i j, mul_le_mul_of_nonneg_right hδ' (hn i j),
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (X.r j)),
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (Y.r i))]
  · rename_i hi
    simpa using (h i j (not_lt.mp hi)).trans hM

lemma Decay.tilt_band (hf : Decay a (gap X Y 1) f)
    (hs : s ∈ Set.Icc 1 2) :
    Decay a (fun i j => gap X Y 1 i j + band X Y i j)
      (f.tilt (X.level s) (Y.level s)) := by
  apply boost_aux hf hs.2 hs.1 band_nonneg band_le zero_lt_one le_rfl
  intro i j h
  rw [one_mul] at h
  have h' : 0 ≤ (Y.r i : ℝ) - X.r j :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.sqrt_le_sqrt h))
  rw [band, abs_of_nonneg h']
  linarith [mul_le_mul_of_nonneg_right hs.1 h']

lemma Decay.tilt_up (hf : Decay a (gap X Y 1) f)
    (hs : 1 ≤ s) (ht : t ≤ 2) (hst : s < t) :
    Decay a (fun i j => gap X Y 1 i j + gain X Y i j)
      (f.tilt (X.level s) (Y.level t)) := by
  refine boost_aux hf (hst.le.trans ht) (hs.trans hst.le) gain_nonneg (fun _ _ => le_rfl)
    (half_pos (sub_pos.mpr hst)) (by linarith) ?_
  intro i j h
  rw [one_mul] at h
  have h' : 0 ≤ (Y.r i : ℝ) - X.r j :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.sqrt_le_sqrt h))
  unfold gain
  linarith [mul_nonneg (show 0 ≤ s + t by linarith) h']

lemma Decay.tilt_strong (hf : Decay a (gap X Y 100) f)
    (hs : s ≤ 2) (ht : 1 ≤ t) :
    Decay a (fun i j => gap X Y 100 i j + gain X Y i j)
      (f.tilt (X.level s) (Y.level t)) := by
  refine boost_aux hf hs ht gain_nonneg (fun _ _ => le_rfl)
    (show 0 < (1 : ℝ) / 4 by norm_num) (by norm_num) ?_
  intro i j h
  have h' := r_mul_le (k := 10) h
  push_cast at h'
  unfold gain
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (X.r j)),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (Y.r i))]

end RMat

/-! ## Depth parameter comparison -/

lemma RList.moderate_d (X : RList) {I : Type*} {u : I → ℝ} {x : I → X}
    (hx : Moderate u (fun i => X.r (x i))) :
    Moderate u (fun i => X.d (x i)) := by
  refine ((hx.add (.const _ 1)).pow 2).of_le' (fun i => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (X.lt_sq_r (x i)).le

namespace RMat

variable (X Y : RList)

lemma moderate_ry :
    Moderate (size X Y) (fun p => Y.r p.1) :=
  (Poly.refl (size X Y)).of_le' (fun _ =>
    (abs_of_nonneg (ell_nonneg _)).trans_le (le_add_of_nonneg_right (ell_nonneg _)))

lemma moderate_rx :
    Moderate (size X Y) (fun p => X.r p.2) :=
  (Poly.refl (size X Y)).of_le' (fun _ =>
    (abs_of_nonneg (ell_nonneg _)).trans_le (le_add_of_nonneg_left (ell_nonneg _)))

lemma moderate_dy :
    Moderate (size X Y) (fun p => Y.d p.1) :=
  Y.moderate_d (moderate_ry X Y)

lemma moderate_dx :
    Moderate (size X Y) (fun p => X.d p.2) :=
  X.moderate_d (moderate_rx X Y)

end RMat
end BSD.P6

namespace BSD.P6.Route

abbrev Slope : Type := Set.Icc (1 : ℝ) 2

private def incl : (ℤ ×ₗ ℤ) ↪o Slope :=
  letI : Countable (ℤ ×ₗ ℤ) := inferInstanceAs (Countable (ℤ × ℤ))
  letI : Nontrivial Slope := Set.nontrivial_coe_sort.mpr
    ⟨1, ⟨le_rfl, by norm_num⟩, 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
  Classical.choice (Order.embedding_from_countable_to_dense ..)

/-- A countable supply of separated slope ramps. -/
@[no_expose] def ramp (k i : ℤ) : Slope :=
  incl (toLex (k,i))

lemma ramp_strictMono (k : ℤ) : StrictMono (ramp k) :=
  fun _ _ h => incl.strictMono (.right _ h)

lemma ramp_sep {k l : ℤ} (h : k < l) (i j : ℤ) : ramp k i < ramp l j :=
  incl.strictMono (.left _ _ h)

lemma ramp_range (k i : ℤ) : (ramp k i : ℝ) ∈ Set.Ioo (1:ℝ) 2 :=
  ⟨(ramp k (i-1)).prop.1.trans_lt (ramp_strictMono _ (by omega)),
    (show (ramp k i:ℝ) < _ from ramp_strictMono k (show i < i+1 by omega)).trans_le
      (ramp k (i+1)).prop.2⟩

end BSD.P6.Route

end OAI.NumberTheory.BirchSwinnertonDyer
