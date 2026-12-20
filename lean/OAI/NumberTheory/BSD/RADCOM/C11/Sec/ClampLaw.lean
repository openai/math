module
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Detecting convolution via penalty limits

Use call differences at two strikes, allowing an extra linear part accounting for mass
escaping high. This detects finite slope measures uniquely; bounded convergence allows
convolution by fixed law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set Filter MeasureTheory
open scoped Topology

namespace SLaw

def CallDiffLimit (a : ℝ → SLaw) (b : SLaw) : Prop :=
  ∃ k : ℝ, ∀ s t, Tendsto (fun i => (a i).call s - (a i).call t)
    atTop (𝓝 (b.call s - b.call t + k * (t-s)))

namespace CallDiffLimit
variable {a a' : ℝ → SLaw} {b b' : SLaw}

lemma congr (h : CallDiffLimit a b) (e : a =ᶠ[atTop] a') : CallDiffLimit a' b := by
  obtain ⟨k,h⟩ := h
  exact ⟨k, fun s t => (h s t).congr' (by filter_upwards [e] with i hi; rw [hi])⟩

lemma unique (h : CallDiffLimit a b) (h' : CallDiffLimit a b') : b = b' := by
  obtain ⟨k,h⟩ := h
  obtain ⟨k',h'⟩ := h'
  have e (s t) := tendsto_nhds_unique (h s t) (h' s t)
  have lim (b : SLaw) (k : ℝ) : Tendsto (fun t => b.call t - b.call (t+1) + k)
      atTop (𝓝 k) := by
    have p : Tendsto (fun t => b.call (t+1)) atTop (𝓝 0) :=
      b.call_tail.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa using ((b.call_tail.sub p).add_const k)
  have kk : k = k' :=
    tendsto_nhds_unique_of_eventuallyEq (lim b k) (lim b' k')
      (Eventually.of_forall (fun t => by simpa using e t (t+1)))
  subst k'
  refine call_ext fun s => ?_
  simpa using tendsto_nhds_unique_of_eventuallyEq
    (b.call_tail.const_sub (b.call s)) (b'.call_tail.const_sub (b'.call s))
    (Eventually.of_forall fun t => add_right_cancel (e s t))

lemma mul (h : CallDiffLimit a b) {M : ℝ}
    (hm : ∀ᶠ i in atTop, (a i).mass ≤ M) (c : SLaw) :
    CallDiffLimit (fun i => c * a i) (c * b) := by
  obtain ⟨k,h⟩ := h
  refine ⟨c.mass * k, fun s t => ?_⟩
  let g (d : SLaw) (x : ℝ) := d.call (s-x) - d.call (t-x)
  have gi (d) : Integrable (g d) c.μ :=
    (c.call_mul_int d _).sub (c.call_mul_int d _)
  have e (d) : (c*d).call s - (c*d).call t = ∫ x, g d x ∂c.μ := by
    rw [call_mul, call_mul, ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..)]
  simp only [e]
  rw [mul_assoc, mass, ← smul_eq_mul, ← integral_const,
    ← integral_add (gi _) (integrable_const _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * |s-t|)
    (Eventually.of_forall fun _ => (gi _).1) ?_ (integrable_const _) ?_
  · filter_upwards [hm] with i hi
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    apply ((a i).call_lip (s-x) (t-x)).trans
    rw [sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    simpa [g] using h (s-x) (t-x)

end CallDiffLimit
end SLaw

namespace C11
open OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length]

structure Nest (D : Deg C.Cut ℝ) (u l r a b : C.Cut) : Prop where
  full : D.FullOn u
  outer : D.Segment l r
  inner : D.Segment a b
  la : l ≤ a
  br : b ≤ r

variable {D : Deg C.Cut ℝ} {u l r a b : C.Cut}

namespace Nest

lemma whole (h : D.FullOn u) (hab : D.Segment a b) :
    Nest D u ⊥ u a b :=
  ⟨h,h.whole,hab,bot_le,h.le hab.right⟩

variable [Clamp]
variable (h : Nest D u l r a b)
include h

lemma outer_pen {i} (hi : 0 ≤ i) : (D.penalizeSeg a b i).Segment l r :=
  (Clamp.penalizeSeg h.full a b hi).segment h.outer.left h.outer.right h.outer.le

lemma mass : ∀ᶠ i in atTop,
    ((D.penalizeSeg a b i).seg l r).mass ≤ len r - len l :=
  (eventually_ge_atTop 0).mono fun _ hi => (h.outer_pen hi).mass.le

lemma H_limit (t) :
    Tendsto (fun i => ((D.penalizeSeg a b i).onSeg l r).H t - i * len a)
      atTop (𝓝 ((D.onSeg a b).H t)) := by
  have p := Clamp.limit_full h.full h.inner.le h.inner.left h.inner.right t
  rw [h.inner.H_interval, sub_add_cancel] at p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with i hi
    rw [h.inner.H_le_iff]
    rintro x ⟨reg,xl,xr⟩
    rw [le_sub_iff_add_le]
    refine le_trans ?_ ((h.outer_pen hi).score_le
      (x := x) ⟨reg,h.la.trans xl,xr.trans h.br⟩ _)
    apply le_of_eq
    rw [Deg.score, Deg.score, Deg.penalizeSeg_deg, gap_of_le xl, gap_of_le xr]
    ring
  · filter_upwards [eventually_ge_atTop 0] with i hi
    refine sub_le_sub ?_ le_rfl
    rw [(h.outer_pen hi).H_le_iff]
    exact fun _ hx => (Clamp.penalizeSeg h.full a b hi).score_le_H _ hx.1

lemma limit :
    SLaw.CallDiffLimit (fun i => (D.penalizeSeg a b i).seg l r) (D.seg a b) := by
  refine ⟨len a - len l, fun s t => ?_⟩
  have e : (D.seg a b).call s - (D.seg a b).call t + (len a - len l)*(t-s) =
      (D.onSeg a b).H s - (D.onSeg a b).H t + (s-t) * len l := by
    rw [h.inner.call, h.inner.call, Deg.score, Deg.score]
    ring
  rw [e]
  refine (((h.H_limit s).sub (h.H_limit t)).add_const _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with i hi
  rw [(h.outer_pen hi).call, (h.outer_pen hi).call, Deg.score, Deg.score]
  ring

lemma mul {E : Deg C.Cut ℝ} {v l' r' a' b'} (k : Nest E v l' r' a' b')
    (c : SLaw) (e : ∀ i, 0 ≤ i →
      (E.penalizeSeg a' b' i).seg l' r' = c * (D.penalizeSeg a b i).seg l r) :
    E.seg a' b' = c * D.seg a b :=
  (k.limit.congr ((eventually_ge_atTop 0).mono e)).unique (h.limit.mul h.mass c)

end Nest
end C11
end OAI.NumberTheory.BSD.RADCOM
