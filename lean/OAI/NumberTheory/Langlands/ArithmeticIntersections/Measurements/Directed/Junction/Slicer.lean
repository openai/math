module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Estimates
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Overlapping windows for slope distributions

Use a seed with equally spaced unit atoms so every central window of the
spacing length has mass one. Tensor powers on top of that seed then have
known mass on the windows of interest by convolution. Apply to successive,
offset double windows; boundary shift is strict over the overlap (half the
rank).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open Filter MeasureTheory Set
open scoped Ac ENNReal

variable {C : Ac.{0}} [SemTensor C]

/-- Slope slicing interface at width step s. A double window
`[a,a+4s)`, and a shift across two steps. -/
structure Slicer (m : Caps C) (W : C) (s : ℝ) where
  μ : C → Measure ℝ
  finite X : IsFiniteMeasure (μ X)
  tensor X : μ (X ⊗ₒ W) = μ X ∗ μ W
  band : ∀ᵐ x ∂(μ W), x ∈ Icc (-s) s
  mass : μ W univ = ENNReal.ofReal (m.rank W)
  point a : ∃ X, μ X = Measure.dirac a
  pair X Y : ∃ Z, μ Z = μ X + μ Y
  slice (X : C) : ℝ → Slice X
  clean X a : (slice X a).Clean W
  rank X a : m.rank (slice X a).obj = (μ X).real (Ico a (a + 4*s))
  tight X a : -2*s ≤ a → a ≤ 0 → m.tight (slice X a).obj (4*s)
  allows X Y a o : Slice.Allows W o (slice X a) (slice Y (a-s))
  overlap X : m.rank (slice X 0).obj / 2 ≤ (μ X).real (Ico 0 (2*s)) →
    ∃ q, (slice X 0).Shift (slice X (-2*s)) q ∧ m.good q

namespace Slicer

variable {m : Caps C} {W : C} {s : ℝ} (S : Slicer m W s)

/-- Arbitrarily long interval of box regularity. -/
theorem comb (hs : 0 < s) (a : ℝ) (n : ℕ) :
    ∃ X, (∀ t, a - 2*s < t → t ≤ a + n*(2*s) → S.μ X (Ico t (t + 2*s)) = 1) ∧
      ∀ t, a + n*(2*s) < t → S.μ X (Ico t (t + 2*s)) = 0 := by
  induction n with
  | zero =>
    obtain ⟨X,h⟩ := S.point a
    refine ⟨X, ?_, ?_⟩
    · intro t ht ht'
      have : a ∈ Ico t (t + 2*s) := ⟨by simpa using ht', by linarith⟩
      simp [h, this]
    · intro t ht
      have : a ∉ Ico t (t + 2*s) := fun h => not_lt_of_ge h.1 (by simpa using ht)
      simp [h, this]
  | succ n ih =>
    obtain ⟨X,hx,hx'⟩ := ih
    let b := a + (n+1 : ℕ)*(2*s)
    have eb : b = a + n*(2*s) + 2*s := by unfold b; push_cast; ring
    obtain ⟨Y,hy⟩ := S.point b
    obtain ⟨Z,hz⟩ := S.pair X Y
    refine ⟨Z, ?_, ?_⟩
    · intro t h ht
      rcases le_or_gt t (a + n*(2*s)) with ht' | ht'
      · have : b ∉ Ico t (t + 2*s) := fun h => by linarith [h.2]
        simp [hz, hy, this, hx _ h ht']
      · have : b ∈ Ico t (t + 2*s) := ⟨ht, by linarith⟩
        simp [hz, hy, this, hx' _ ht']
    · intro t h
      change b < t at h
      have : b ∉ Ico t (t + 2*s) := fun hh => not_lt_of_ge hh.1 h
      simp [hz, hy, this, hx' t (by linarith)]

theorem period (hs : 0 < s) (N : ℕ) :
    ∃ X, ∀ (n : ℕ) (t : ℝ), |t| + n*s ≤ (N+2 : ℕ)*s →
      S.μ (pile W X n) (Ico t (t + 2*s)) = ENNReal.ofReal (m.rank W) ^ n := by
  obtain ⟨X,hX,-⟩ := S.comb hs (-((N+2 : ℕ)*s)) (N+2)
  refine ⟨X, fun n => ?_⟩
  induction n with
  | zero =>
    intro t ht
    rw [pow_zero]
    apply hX
    · push_cast at *; linarith [neg_le_abs t]
    · push_cast at *; linarith [le_abs_self t]
  | succ n ih =>
    intro t ht
    have := S.finite W
    have := S.finite (pile W X n)
    rw [pile_succ, S.tensor, Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
      Measure.prod_apply_symm (measurableSet_Ico.preimage measurable_add), pow_succ]
    refine (lintegral_congr_ae (g := fun _ => ENNReal.ofReal (m.rank W) ^ n) ?_).trans ?_
    · filter_upwards [S.band] with y hy
      refine Eq.trans ?_ (ih (t-y) ?_)
      · congr 1
        ext z
        change (t ≤ z+y ∧ z+y < t+2*s) ↔ (t-y ≤ z ∧ z < t-y + 2*s)
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      · have : |t-y| ≤ |t| + s := by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, neg_le_abs t, le_abs_self t]
        push_cast at *
        linarith
    · rw [lintegral_const, S.mass]

include S in
theorem template (hs : 0 < s) (hw : 0 < m.rank W) (x : Micro) :
    ∃ t : Template W x, t.Valid m (4*s) := by
  obtain ⟨X,hX⟩ := S.period hs (x.n+2)
  let f := pile W X
  have step (n : ℕ) (hn : n ≤ x.n+2) (t : ℝ) (h : |t| ≤ 2*s) :
      (S.μ (f n)).real (Ico t (t + 2*s)) = m.rank W ^ n := by
    rw [Measure.real, hX, ENNReal.toReal_pow, ENNReal.toReal_ofReal hw.le]
    have := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ x.n+2 by exact_mod_cast hn) hs.le
    push_cast
    linarith
  let v n := S.slice (f n)
  have rk (n) (hn : n ≤ x.n+2) (a : ℝ) (al : -2*s ≤ a) (ah : a ≤ 0) :
      m.rank (v n a).obj = 2 * m.rank W ^ n := by
    have := S.finite (f n)
    rw [S.rank, Measure.real, show a + 4*s = a + 2*s + 2*s by ring,
      ← Ico_union_Ico_eq_Ico (show a ≤ a + 2*s by linarith) (by linarith),
      measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.real,
      ← Measure.real, step _ hn, step _ hn, two_mul] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have lo : -2*s ≤ 0 := by linarith
  have rb := rk (x.n+1) (by omega) 0 lo le_rfl
  obtain ⟨q,hq,good⟩ := S.overlap (f (x.n+1)) (by
    have := step (x.n+1) (by omega) 0 (by rw [abs_zero]; linarith)
    rw [zero_add] at this
    rw [rb, this]; linarith)
  obtain ⟨g,hg⟩ := slots W X x.n
  have hop (x y : ℕ) (a b : ℝ) (h : b = a-s) (o : Bool) :
      Slice.Allows W o (v x a) (v y b) := h.symm ▸ S.allows _ _ a o
  obtain ⟨t,hb,hp,hm⟩ := Slice.template x g hg _ _
    (v (x.n+2) (-s)) (v x.n (-s)) (S.clean ..) (S.clean ..) hq
    (hop _ _ _ _ (by ring) _) (hop _ _ _ _ (by ring) _)
    (hop _ _ _ _ (by ring) _) (hop _ _ _ _ (by ring) _)
  have sm : -2*s ≤ -s := by linarith
  have sm' : -s ≤ 0 := by linarith
  refine ⟨t, ⟨?_, ?_, by rw [hb]; exact rb, ?_, ?_⟩⟩
  · rw [hb]
    refine ⟨?_, ?_, S.tight _ _ lo le_rfl, S.tight _ _ le_rfl lo, good⟩
    · exact rb.symm ▸ by positivity
    · exact (rk _ (by omega) _ le_rfl lo).trans rb.symm
  · rintro (_|_)
    · rw [hp]; exact S.tight _ _ sm sm'
    · rw [hm]; exact S.tight _ _ sm sm'
  · rw [hp]; exact rk _ le_rfl _ sm sm'
  · rw [hm]; exact rk _ (by omega) _ sm sm'

theorem hasTemplates (m : Caps C)
    (h : ∀ W s, 0 < s → m.Wire W s → Nonempty (Slicer m W s)) :
    HasTemplates m := by
  intro L hL
  refine ⟨4*L, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro W hw x
  have hs : 0 < L*n := by positivity
  obtain ⟨S⟩ := h W _ hs hw
  rw [mul_assoc]
  exact S.template hs hw.pos x

end Slicer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
