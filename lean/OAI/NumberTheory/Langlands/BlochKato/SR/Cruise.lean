module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Grows.Growth
public import OAI.NumberTheory.Langlands.BlochKato.SR.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Miss
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import Mathlib.Tactic.LinearCombination

/-!
# Exponential-rate bounds near witnesses

SR §47. If times have rates a,b ≤ -2 with a ≥ b and envelope losses
are bounded by a constant times exp n, then span has rate (a+1)/2
and spectral-field norm has rate 1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Real Filter
open scoped Topology

namespace Grows

variable {f g : ℝ → ℝ} {a b : ℝ}

lemma plus (h : Grows f a) (hg : Grows g a) :
    Grows (fun n => f n + g n) a :=
  (h.add hg).mono (by simp)

lemma minus (h : Grows f a) (hg : Grows g a) :
    Grows (fun n => f n - g n) a := by
  simpa [sub_eq_add_neg] using h.plus (hg.scale (-1))

lemma of_sq (h : Grows (fun n => f n ^ 2) (2*a)) :
    Grows f a := by
  intro b hb
  filter_upwards [h.bound (b := 2*b) (by linarith)] with n hn
  rw [mul_assoc, two_mul, exp_add, ← pow_two] at hn
  exact le_of_sq_le_sq (by rwa [sq_abs]) (exp_pos _).le

lemma root (h : Grows f a) (nn : ∀ n, 0 ≤ f n) :
    Grows (fun n => Real.sqrt (f n)) (a / 2) := by
  apply of_sq
  simp_rw [Real.sq_sqrt (nn _)]
  exact h.mono (by linarith)

lemma exp_arg : Grows (fun n => exp n) 1 := by simpa using e 1

end Grows

private lemma axis_rates {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {f : Concave X} {x : ℝ → X} {t : ℝ → ℝ} {o : X} {a C : ℝ}
    (h : Grows (fun n => dist o (x n)) 0)
    (ht : Grows t a) (pos : ∀ n, 0 < t n) (ha : a < 0)
    (hl : ∀ᶠ n in atTop, -(C * exp n) ≤ f.M (t n) (x n)) :
    Grows (fun n => f.M (t n) (x n)) 1 ∧
    Grows (fun n => dist (x n) (f.prox (t n) (x n))) ((a+1)/2) := by
  let B := |f.M 1 o| + halfDist o (f.prox 1 o)
  let W n := B + dist o (x n) ^ 2 / 2 + |C| * exp n
  have hw : Grows W 1 := by
    have := (Grows.c B).plus ((h.sq.div_const 2).mono (by simp))
    exact (this.mono zero_le_one).plus (Grows.exp_arg.scale_left _)
  have both : ∀ᶠ n in atTop, |f.M (t n) (x n)| ≤ W n ∧
      f.M (2*t n) (x n) - f.M (t n) (x n) ≤ W n := by
    filter_upwards [hl, (ht.vanish ha).eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with n hlo ht'
    have up : f.M (2*t n) (x n) ≤ B + dist o (x n) ^ 2 / 2 := by
      refine (f.M_mono (mul_pos two_pos (pos n)) (by linarith : 2*t n ≤ 1) _).trans ?_
      change f.M 1 (x n) ≤ B + halfDist o (x n)
      unfold B
      linear_combination half_support f one_pos o (x n) +
        halfDist_nonneg (x n) (f.prox 1 o) + le_abs_self (f.M 1 o)
    have bu : 0 ≤ B + dist o (x n) ^ 2 / 2 := by
      unfold B halfDist
      positivity
    unfold W
    constructor
    · apply abs_le.mpr
      constructor
      · linear_combination hlo + (exp n) * le_abs_self C + bu
      · refine ((f.M_mono (pos n) (by linarith [pos n] : t n ≤ 2*t n) _).trans up).trans ?_
        exact le_add_of_nonneg_right (by positivity)
    · linear_combination up + hlo + (exp n) * le_abs_self C
  refine ⟨hw.cover (both.mono (fun _ h => h.1)), ?_⟩
  apply Grows.of_sq
  refine ((((ht.mul hw).scale_left 4).mono (by linarith)).cover ?_)
  filter_upwards [both] with n hb
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 := half_double f (pos n) (x n)
  unfold halfDist at h1
  have := pos n
  linear_combination 2 * h1 + 4 * t n * hb.2

namespace Station

variable {D : Deck} {j : ℝ → Station D} {a b : ℝ}

structure Cruises (j : ℝ → Station D) (a b : ℝ) : Prop where
  small : a ≤ -2
  aspect : b ≤ a
  origin : ∃ o, Grows (fun n => dist o (j n).x) 0
  ar : Grows (fun n => (j n).a) a
  br : Grows (fun n => (j n).b) b
  hl : ∃ C, ∀ᶠ n in atTop, -(C * exp n) ≤ (j n).h
  vl : ∃ C, ∀ᶠ n in atTop, -(C * exp n) ≤ (j n).v

namespace Cruises

lemma horiz (h : Cruises j a b) :
    Grows (fun n => (j n).h) 1 ∧
    Grows (fun n => dist (j n).x (j n).p) ((a+1)/2) := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,hl⟩ := h.hl
  exact axis_rates ho h.ar (fun _ => ha _) (by linarith [h.small]) hl

lemma vert (h : Cruises j a b) :
    Grows (fun n => (j n).v) 1 ∧
    Grows (fun n => dist (j n).x (j n).q) ((b+1)/2) := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,hl⟩ := h.vl
  exact axis_rates ho h.br (fun _ => hb _) (by linarith [h.small,h.aspect]) hl

lemma span (h : Cruises j a b) :
    Grows (fun n => (j n).span) ((a+1)/2) :=
  (h.horiz.2.plus (h.vert.2.mono (by linarith [h.aspect]))).scale_left _

end Cruises

lemma h_below (k : Station D) : k.h ≤ D.d.h k.z := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ k.ha
  rw [horiz_eq]
  exact add_nonneg (add_nonneg (mul_nonneg k.ab_pos.le k.S_nonneg) k.vgap_nonneg)
    (halfDist_nonneg ..)

lemma v_below (k : Station D) : k.v ≤ D.d.v k.z := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ k.hb
  rw [vert_eq]
  exact add_nonneg (add_nonneg (mul_nonneg k.ab_pos.le k.S_nonneg) k.hgap_nonneg)
    (halfDist_nonneg ..)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w : D.X → H}

lemma field_bound (hw : HS.Trace D.d w 0) (o : D.X) :
    ∃ C, ∀ k : Station D, ‖w k.z‖ ≤ C - 2 * (k.h + k.v) + dist o k.z ^ 2 := by
  let i : Station D := ⟨1,1,o,one_pos,one_pos⟩
  refine ⟨‖w i.z‖ + 2 * i.M + i.S, fun k => ?_⟩
  have h := i.stable hw k.z_mem one_pos (by simp [i])
  rw [miss,val_eq,halfDist,show i.a=1 from rfl,show i.b=1 from rfl,show i.x=o from rfl] at h
  rw [dist_eq_norm_sub] at h
  linear_combination h + norm_sub_norm_le (w k.z) (w i.z) +
    2 * k.h_below + 2 * k.v_below

lemma Cruises.field (h : Cruises j a b) (hw : HS.Trace D.d w 0) :
    Grows (fun n => ‖w (j n).z‖) 1 := by
  obtain ⟨o,ho⟩ := h.origin
  have hz : Grows (fun n => dist o (j n).z) 0 := by
    apply (ho.plus (h.span.mono (by linarith [h.small]))).cover
    refine Eventually.of_forall fun n => ?_
    rw [abs_of_nonneg dist_nonneg]
    exact (dist_triangle ..).trans (add_le_add le_rfl (j n).dist_z)
  obtain ⟨C,hu⟩ := field_bound hw o
  apply ((((Grows.c C).mono zero_le_one).minus ((h.horiz.1.plus h.vert.1).scale_left 2)).plus
    (hz.sq.mono (by norm_num))).cover
  refine Eventually.of_forall fun n => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hu _

end Station

end OAI.NumberTheory.Langlands.BlochKato.SR
