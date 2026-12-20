module
public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.RankCircuits.Cash

public section

open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory
namespace OAI.NumberTheory.BSD.C07

/-- Reach from `a` to `b` by short steps. -/
lemma short_steps {P : ℝ → Prop} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hstart : P a)
    (hstep : ∀ x y, a ≤ x → x < y → y ≤ b → y - x ≤ δ → P x → P y) :
    P b := by
  have aux (n : ℕ) : P (min (a + n * δ) b) := by
    induction n with
    | zero => simpa [min_eq_left hab]
    | succ n ih =>
      push_cast
      rcases lt_or_eq_of_le (show min (a + n * δ) b ≤ min (a + ((n:ℝ) + 1) * δ) b
        from by cash) with h|h
      · exact hstep _ _ (by cash) h (min_le_right ..) (by cash) ih
      · rwa [← h]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  simpa [min_eq_right (show b ≤ a + n * δ by cash)] using aux n

/-- Compare lower and upper slope tests against a common antitone `f`. -/
lemma increment_comparison {a b : ℝ} {F G f : ℝ → ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b))
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y - x) * f y ≤ F y - F x)
    (hG : ∀ x y, a ≤ x → x ≤ y → y ≤ b → G y - G x ≤ (y - x) * f x) :
    G b - G a ≤ F b - F a := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hs : f b ≤ f a := hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  let δ := ε / (f a - f b + 1)
  have hδ : 0 < δ := by cash
  have hδ' : δ * (f a - f b) ≤ ε := by cash
  suffices G b - G a ≤ F b - F a + δ * (f a - f b) from
    this.trans (by gcongr)
  apply short_steps (P := fun x => G x - G a ≤ F x - F a + δ * (f a - f x)) hab hδ
  · simp
  intro x y hx hxy hy hsmall ih
  have hm : f y ≤ f x :=
    hf ⟨hx, hxy.le.trans hy⟩ ⟨hx.trans hxy.le, hy⟩ hxy.le
  cash only [hm, hsmall, ih, hF x y hx hxy.le hy, hG x y hx hxy.le hy]

lemma integral_increments {a b : ℝ} {f : ℝ → ℝ}
    (hf : AntitoneOn f (Icc a b))
    (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (∫ z in a..y, f z) - (∫ z in a..x, f z) ∈
      Icc ((y - x) * f y) ((y - x) * f x) := by
  have int (s t) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      IntervalIntegrable f volume s t := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hf.mono (Icc_subset_Icc hs ht)
  have ixy := int x y hx hxy hy
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (int a x le_rfl hx (hxy.trans hy)) ixy, add_sub_cancel_left]
  have vol (c : ℝ) : (y - x) * c = ∫ _z in x..y, c := by simp
  rw [vol, vol]
  constructor
  · apply intervalIntegral.integral_mono_on hxy intervalIntegrable_const ixy
    exact fun z hz => hf (Icc_subset_Icc hx hy hz) ⟨hx.trans hxy, hy⟩ hz.2
  · apply intervalIntegral.integral_mono_on hxy ixy intervalIntegrable_const
    exact fun z hz => hf ⟨hx, hxy.trans hy⟩ (Icc_subset_Icc hx hy hz) hz.1

lemma integral_le_of_increments {a b : ℝ} {F f : ℝ → ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b))
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y - x) * f y ≤ F y - F x) :
    (∫ z in a..b, f z) ≤ F b - F a := by
  simpa only [intervalIntegral.integral_same, sub_zero] using
    increment_comparison (G := fun t => ∫ z in a..t, f z) hab hf hF
      (fun x y hx hxy hy => (integral_increments hf x y hx hxy hy).2)

lemma le_integral_of_increments {a b : ℝ} {F f : ℝ → ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b))
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F y - F x ≤ (y - x) * f x) :
    F b - F a ≤ (∫ z in a..b, f z) := by
  simpa only [intervalIntegral.integral_same, sub_zero] using
    increment_comparison (F := fun t => ∫ z in a..t, f z) hab hf
      (fun x y hx hxy hy => (integral_increments hf x y hx hxy hy).1) hF

lemma integral_of_increments {a b : ℝ} {F f : ℝ → ℝ}
    (hab : a ≤ b)
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F y - F x ∈ Icc ((y - x) * f y) ((y - x) * f x)) :
    F b - F a = ∫ z in a..b, f z := by
  have hf : AntitoneOn f (Icc a b) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hlt
    · exact le_rfl
    obtain ⟨h₁, h₂⟩ := hF x y hx.1 hxy hy.2
    exact le_of_mul_le_mul_left (h₁.trans h₂) (sub_pos.mpr hlt)
  exact le_antisymm
    (le_integral_of_increments hab hf (fun x y hx hxy hy => (hF x y hx hxy hy).2))
    (integral_le_of_increments hab hf (fun x y hx hxy hy => (hF x y hx hxy hy).1))

section

variable {L : Type*} [RankLat L] {x y : ℝ → L} {a b : ℝ}

lemma braid_increments (hx : MonotoneOn x (Icc a b)) (hy : AntitoneOn y (Icc a b))
    (r s : ℝ) (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
    len (⨆ t ∈ Icc a s, x t ⊓ y t) - len (⨆ t ∈ Icc a r, x t ⊓ y t) ∈
      Icc (len (x s ⊓ y s) - len (x r ⊓ y s))
        (len (x s ⊓ y r) - len (x r ⊓ y r)) := by
  let z (u : ℝ) := ⨆ t ∈ Icc a u, x t ⊓ y t
  have along (u t : ℝ) (ht : t ∈ Icc a u) : x t ⊓ y t ≤ z u :=
    le_iSup₂_of_le t ht le_rfl
  have hr' : r ∈ Icc a b := ⟨hr, hrs.trans hs⟩
  have hs' : s ∈ Icc a b := ⟨hr.trans hrs, hs⟩
  have hxrs := hx hr' hs' hrs
  have hzr : z r ≤ x r := iSup₂_le fun t ht =>
    inf_le_left.trans (hx ⟨ht.1, ht.2.trans hr'.2⟩ hr' ht.2)
  have hzrs : z r ≤ z s := iSup₂_le fun t ht => along s t ⟨ht.1, ht.2.trans hrs⟩
  rw [← gap_of_ge hzrs]
  constructor
  · have e : (x s ⊓ y s) ⊓ x r = x r ⊓ y s := by
      rw [inf_right_comm, inf_of_le_right hxrs]
    calc
      _ = gap (x s ⊓ y s) (x r) := by rw [gap_eq, e]
      _ ≤ _ := gap_mono (along s s ⟨hs'.1, le_rfl⟩) hzr
  · have hzs : z s ≤ (x s ⊓ y r) ⊔ z r := by
      refine iSup₂_le fun t ht => ?_
      rcases le_total t r with h|h
      · exact (along r t ⟨ht.1, h⟩).trans le_sup_right
      · have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.trans hs⟩
        exact (inf_le_inf (hx ht' hs' ht.2) (hy hr' ht' h)).trans le_sup_left
    calc
      _ ≤ gap ((x s ⊓ y r) ⊔ z r) (z r) := gap_mono_left hzs _
      _ = gap (x s ⊓ y r) (z r) := by
        rw [gap_of_ge le_sup_right, gap_eq_sup]
      _ ≤ gap (x s ⊓ y r) (x r ⊓ y r) := gap_anti_right _ (along r r ⟨hr, le_rfl⟩)
      _ = _ := gap_of_ge (inf_le_inf hxrs le_rfl)

lemma len_braid {f : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hx : MonotoneOn x (Icc 0 b)) (hy : AntitoneOn y (Icc 0 b))
    (hlen : ∀ r ∈ Icc 0 b, ∀ s ∈ Icc 0 b, len (x r ⊓ y s) = r * f s) :
    len (⨆ r ∈ Icc 0 b, x r ⊓ y r) = ∫ s in 0..b, f s := by
  let F (t : ℝ) := len (⨆ r ∈ Icc 0 t, x r ⊓ y r)
  have hz := left_mem_Icc.mpr hb
  have h0 : F 0 = 0 := by
    unfold F
    rw [Icc_self]
    simp [hlen 0 hz 0 hz]
  change F b = _
  rw [show F b = F b - F 0 by rw [h0, sub_zero]]
  apply integral_of_increments hb
  intro r s hr hrs hs
  have hr' : r ∈ Icc 0 b := ⟨hr, hrs.trans hs⟩
  have hs' : s ∈ Icc 0 b := ⟨hr.trans hrs, hs⟩
  rw [sub_mul, sub_mul, ← hlen s hs' s hs', ← hlen r hr' s hs',
    ← hlen s hs' r hr', ← hlen r hr' r hr']
  exact braid_increments hx hy r s hr hrs hs

end

end OAI.NumberTheory.BSD.C07
