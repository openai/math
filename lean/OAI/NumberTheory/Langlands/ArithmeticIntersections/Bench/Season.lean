module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Jet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Tiny
import OAI.NumberTheory.Langlands.Search.IsSpike.Predict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid.Support

/-!
# Prediction lemmas for one payload scale
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
open Search Pave

variable {g n : ℕ} {S L : Type} [CompleteLattice L] [Ranked L]
  (b : Bench g n S L) (p : Cfg g n) (w : ℝ)

structure Season : Prop extends Tiny p w, valid : b.Valid w where
  rank_pos : 0 < den L
  split (d : Block) : d.Good w → ∀ s r, 0 ≤ r → Split (b.P.simplex d s r)
  shape (X s k) : IsSpike p (b.spike p w X s k)
  grid (X s) : Grid.Cogrid (b.spike p w X s)
  pair (X s k k') :
    (b.spike p w X s k).pair (b.spike p w X s k') =
      den L * p.σ ^ 2 * overlap g n k k'
  near (X s k) (y : ℝ) :
    p.δ * (offset g n k - 1) ≤ y →
    y ≤ p.δ * (offset g n k - 1 + pitch g n) →
    Near p (b.P.simplex (footprint p w (X+y)) s (slope p.v)) (b.spike p w X s k)

variable {b p w} (B : b.Season p w)

omit [Ranked L] in
lemma mask_range (X i s) : (b.mask p X i s).InRange 0 1 := b.P.simplex_inRange ..

omit [Ranked L] in
lemma onward_range (V X s) : (b.onward p V X s).InRange 0 1 := b.P.simplex_inRange ..

lemma slope_ok {V : Ax g → ℝ} (h : ∀ i, 0 < V i) : 0 ≤ slope V :=
  fun _ => inv_nonneg.mpr (h _).le

namespace Season
include B

lemma complement (i : Fin g) : 0 < 1 - p.v i.succ :=
  sub_pos.mpr (B.meter_lt _)

lemma mask_ok (i : Fin g) : (0 : Fin g → ℝ) ≤ Pi.single i (1 - p.v i.succ)⁻¹ := by
  intro j
  by_cases h : j = i
  · simpa [h] using inv_nonneg.mpr (B.complement i).le
  · simp [h]

variable [CutOK L]

lemma finish {r V} (hr : Fine p r V) (X s k) :
    1 - r ≤ predict p (b.onward p V X s) (b.spike p w X s k) := by
  refine (B.shape X s k).predict_high B.cpos B.rank_pos (onward_range ..)
    (B.simplex_high (B.marker _) (B.inner X) (B.fits X k) (slope_ok hr.pos)
      (fun _ => Or.inr rfl) (B.t.le.trans hr.t)
      (B.age.trans (mul_le_mul_of_nonneg_right hr.t (B.inner X).h_pos.le)) ?_)
  intro i
  unfold slope
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (hr.pos _) (B.meter_pos _), one_mul]
  exact hr.meter _

lemma paid (X i k) {s t : Fin g → S} (hit : t i = s i) :
    1 - tolerance n ≤ predict p (b.mask p X i s) (b.spike p w X t k) := by
  refine (B.shape X t k).predict_high B.cpos B.rank_pos (mask_range ..)
    (B.simplex_high (B.marker _) (B.inner X) (B.fits X k) (B.mask_ok i) ?_
      B.t.le B.age ?_)
  · intro j
    by_cases h : j = i
    · exact Or.inr (by rwa [h])
    · exact Or.inl (Pi.single_eq_of_ne h _)
  · intro j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
      unfold slope
      rw [← div_eq_mul_inv, ← one_div,
        div_le_div_iff₀ (B.complement _) (B.meter_pos _), one_mul]
      nlinarith [B.tsmall, B.meter i.succ, B.t]
    · rw [Pi.single_eq_of_ne h]
      exact mul_nonneg B.t.le (slope_ok B.meter_pos _)

lemma unpaid (X i k) {s t : Fin g → S} (miss : t i ≠ s i) :
    predict p (b.mask p X i s) (b.spike p w X t k) = 0 := by
  have hn := B.meter_pos i.succ
  have hu := B.complement i
  refine (B.shape X t k).predict_zero (mask_range ..)
    ((B.jet_disjoint (B.inner X).weak i miss hn.le hu.le (by linarith)).mono
      (B.simplex_narrow (B.marker _) (B.inner X) (B.fits X k) (slope_ok B.meter_pos)
        t i (B.meter_lt _).le (inv_mul_cancel₀ hn.ne').ge)
      (B.simplex_narrow (B.inner X) (B.inner X) le_rfl (B.mask_ok i)
        s i (sub_le_self _ hn.le) ?_))
  rw [Pi.single_eq_same, inv_mul_cancel₀ hu.ne']

lemma blanket_paid (X k s) {x : ℝ} (hx : inner p X ≤ blanket n w x) (t) :
    1 - tolerance n ≤ predict p (b.P.simplex (blanket n w x) t 0) (b.spike p w X s k) :=
  (B.shape X s k).predict_high B.cpos B.rank_pos (b.P.simplex_inRange ..)
    (B.simplex_high (B.marker _) (B.blanket_good x) ((B.fits X k).trans hx)
      le_rfl (fun _ => Or.inl rfl) B.t.le
      (B.age.trans (mul_le_mul_of_nonneg_left hx.2 B.t.le))
      (fun i => mul_nonneg B.t.le (slope_ok B.meter_pos i)))

lemma blanket_unpaid {X : ℝ} (hX : 2 ≤ X) (k s t) :
    predict p (b.P.simplex (blanket n w 0) t 0) (b.spike p w X s k) = 0 :=
  (B.shape X s k).predict_zero (b.P.simplex_inRange ..)
    ((B.disjoint (B.marker _).weak (B.blanket_good _).weak (B.blanket_far hX k)
      (B.both_area ..)).mono
        (B.simplex_support_le_rect (B.marker _).weak ..)
        (B.simplex_support_le_rect (B.blanket_good _).weak ..))

end Season
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
