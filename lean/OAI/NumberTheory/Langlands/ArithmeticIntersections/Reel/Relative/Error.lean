module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Ledger
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.TabTensor
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Strict tail error certificates

At a piece, cap displacements at h, clip to a width w below that,
use **strict** mass bounds at h-w.

Vertex error: from crop a to actual E, loss in contexts with
complementary cap w-h. If crop already clipped the contextual loss
is bounded by clipped gap times the strict complementary mass bound,
by modularity. After tensor this still holds as a loss bound; no
need to clip tensor products.

Works despite atoms: no continuity of strict bounds used.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open Geometry.Langlands

open BLine Set Filter Topology MeasureTheory Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

variable {w h j p q k : ℝ}

abbrev Pose (w h p : ℝ) (r x : S A) :=
  Allowance w (displacement r x) 1 h p

abbrev Context (w h k : ℝ) (μ : Measure ℝ) :=
  Allowance w μ 1 (w - h) k

variable {μ : Measure ℝ} {r e : S A} {s f : S B}

lemma pose (cap : e ≤ shift r h)
    (mass : (displacement r e).real (Ioi (h - w)) ≤ p) : Pose w h p r e :=
  ⟨zero_le_one, (ae_displacement_le ..).mpr cap, (one_mul _).trans_le mass⟩

lemma Pose.upper (x : Pose w h p r e) : e ≤ shift r h :=
  (ae_displacement_le ..).mp x.cap

lemma Pose.tensor (c : S.Convolution) (x : Pose w h p r e) (y : Pose w j q s f) :
    Pose w (h + j) (p * q) (S.mul r s) (S.mul e f) := by
  rw [Pose, c]
  simpa only [mul_one] using x.conv y

lemma Context.first [IsFiniteMeasure μ] (m : Context w (h + j) k μ)
    (x : Pose w j q s f) :
    Context w h (k * q) (μ.conv (displacement s f)) := by
  rw [Context, show w - h = w - (h + j) + j by ring]
  simpa only [mul_one] using m.conv x

lemma Context.second [IsFiniteMeasure μ] (m : Context w (h + j) k μ)
    (x : Pose w h p r e) :
    Context w j (k * p) (μ.conv (displacement r e)) :=
  (show Context w (j + h) k μ by rwa [add_comm]).first x

lemma Context.final (w : ℝ) : Context w w 1 (Measure.dirac 0) := by
  rw [Context, sub_self]
  exact Allowance.dirac ..

lemma Context.mass (m : Context w h k μ) : μ.real (Ioi (-h)) ≤ k := by
  simpa only [show w - h - w = -h by ring, one_mul] using m.strict

structure Error (w h p c : ℝ) (r e a : S A) : Prop where
  pose : Pose w h p r a
  loss {k : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Context w h k μ → tab μ r a e ≤ k * (c * w)

variable {a : S A} {b : S B} {c d : ℝ}

namespace Error

lemma tensor (conv : S.Convolution) (x : Error w h p c r e a) (y : Error w j q d s f b) :
    Error w (h + j) (p * q) (c * q + p * d) (S.mul r s) (S.mul e f) (S.mul a b) := by
  refine ⟨x.pose.tensor conv y.pose, fun m => (tab_tensor conv ..).trans ?_⟩
  exact (add_le_add (x.loss (m.first y.pose)) (y.loss (m.second x.pose))).trans_eq (by ring)

lemma self (x : Pose w h p r e) : Error w h p 0 r e e := by
  refine ⟨x, fun m => ?_⟩
  simpa only [gap_self, mul_zero, zero_mul] using tab_le _ x.upper e

lemma final (x : Error w w p c r e a) {t : S A} (ht : r ≤ t) :
    gap a t ≤ gap e t + c * w := by
  have l := x.loss (Context.final w)
  rw [tab_dirac, neg_zero, shift_zero, one_mul] at l
  rw [← sub_le_iff_le_add']
  exact (sub_le_sub_left (gap_mono_left inf_le_right _) _).trans ((debit_reference ht a e).trans l)


lemma clipped (x : Pose w h p r a) (lower : shift r (h - w) ≤ a)
    (cost : gap a (e ⊔ shift r (h - w)) ≤ c * w) :
    Error w h p c r e a := by
  refine ⟨x, ?_⟩
  intro k μ _ m
  have nn : 0 ≤ c * w := (gap_nonneg ..).trans cost
  calc
    _ ≤ ∫ t, (Ioi (-h)).indicator (fun _ => c * w) t ∂μ := by
      rw [tab_def]
      refine integral_mono_ae (integrable_debit ..)
        ((integrable_const _).indicator measurableSet_Ioi) ?_
      filter_upwards [m.cap] with t ht
      by_cases i : t ∈ Ioi (-h)
      · rw [indicator_of_mem i]
        refine (debit_reference (shift_mono_right _ (show h - w ≤ -t by linarith)) ..).trans
          (le_trans ?_ cost)
        rw [debit_eq, inf_sup_assoc_of_le e lower, gap, gap, ← inf_assoc, inf_idem]
      · rw [indicator_of_notMem i]
        change ¬ -h < t at i
        exact (debit_zero_of_le (x.upper.trans (shift_mono_right _ (by linarith))) e).le
    _ ≤ _ := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right m.mass nn

end Error


variable {ι : Type} {l : Filter ι}

/-- Upper contact. -/
abbrev Close (l : Filter ι) (u v : ι → S A) :=
  High l (fun i => gap (u i) (v i)) 0

lemma Close.tensor {u v : ι → S A} {u' v' : ι → S B}
    (x : Close l u v) (y : Close l u' v') :
    Close l (fun i => S.mul (u i) (u' i)) (fun i => S.mul (v i) (v' i)) := by
  have h := x.add y
  rw [add_zero] at h
  exact h.mono (fun i => by
    simpa only [S.gap_mul_left, S.gap_mul_right] using
      gap_triangle (S.mul (u i) (u' i)) (S.mul (v i) (u' i)) (S.mul (v i) (v' i)))

/-- Vertex upper error proxy at positive width. At zero width, just
an upper bound against moving reference (no return there needed). -/
structure Terminal (l : Filter ι) (w h p c : ℝ) (r e : S A) (R u : ι → S A) : Prop where
  proxy : 0 < w → ∃ a, Error w h p c r e a ∧ Close l u (fun _ => a)
  zero : w = 0 → Close l u (fun i => shift (R i) h)

variable {R u : ι → S A} {T v : ι → S B}


lemma Terminal.tensor (conv : S.Convolution) (x : Terminal l w h p c r e R u)
    (y : Terminal l w j q d s f T v) :
    Terminal l w (h + j) (p * q) (c * q + p * d) (S.mul r s) (S.mul e f)
      (fun i => S.mul (R i) (T i)) (fun i => S.mul (u i) (v i)) where
  proxy pos := by
    obtain ⟨a, xa, ca⟩ := x.proxy pos
    obtain ⟨b, yb, cb⟩ := y.proxy pos
    exact ⟨_, xa.tensor conv yb, ca.tensor cb⟩
  zero hw := by
    simpa only [S.shift_mul_shift] using (x.zero hw).tensor (y.zero hw)

lemma Terminal.final (hw : 0 ≤ w) (x : Terminal l w w p c r e R u)
    {t : S A} (ht : r ≤ t) {G : ι → S A} (hg : ∀ i, R i ≤ G i)
    (ret : 0 < w → Close l (fun _ => t) G) :
    High l (fun i => gap (u i) (G i)) (gap e t + c * w) := by
  rcases hw.eq_or_lt with z|pos
  · subst w
    have h := x.zero rfl
    simp only [shift_zero] at h
    rw [mul_zero, add_zero]
    exact (h.le (gap_nonneg ..)).mono (fun i => gap_anti_right (hg i) _)
  obtain ⟨a, xa, ca⟩ := x.proxy pos
  have h := ca.add ((High.const (gap a t)).add (ret pos))
  rw [zero_add, add_zero] at h
  exact (h.le (xa.final ht)).mono (fun i =>
    (gap_triangle (u i) a (G i)).trans (add_le_add le_rfl (gap_triangle a t _)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
