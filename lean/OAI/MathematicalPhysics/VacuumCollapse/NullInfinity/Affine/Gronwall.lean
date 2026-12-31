module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEnds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gronwall at the end of an interval

For f with values in a Banach space:
if the derivative of f is bounded in norm by A' times the norm of f
with A' nonnegative, and A has a limit, f has a limit, nonzero unless
f itself is eventually zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set Filter Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise relative derivative bound, with weight of the form A'. -/
public structure Growth (A : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : Prop where
  df : HasDerivAt f (deriv f t) t
  dA : HasDerivAt A (deriv A t) t
  nonneg : 0 ≤ deriv A t
  bound : ‖deriv f t‖ ≤ deriv A t * ‖f t‖

namespace Growth

variable {f : ℝ → E} {A : ℝ → ℝ} {s t : ℝ}

public lemma of {w : E} {c : ℝ} (hd : HasDerivAt A c t) (hc : 0 ≤ c)
    (hf : HasDerivAt f w t) (hb : ‖w‖ ≤ c * ‖f t‖) : Growth A f t := by
  obtain rfl := hd.deriv
  obtain rfl := hf.deriv
  exact ⟨hf, hd, hc, hb⟩

lemma change (hst : s ≤ t) (h : ∀ u ∈ Icc s t, Growth A f u) :
    ‖f t - f s‖ ≤ (exp (A t - A s) - 1) * ‖f s‖ := by
  -- Compare the change against a barrier with a small strictness term;
  -- the barrier grows at derivative A'(barrier + initial size) + error.
  let N := ‖f s‖
  let e u := exp (A u - A s)
  let B ε u := e u * (N + ε * (u - s)) - N
  have lim : Tendsto (fun ε => B ε t) (𝓝[>] 0) (𝓝 ((e t - 1) * N)) := by
    have cont : Continuous (fun ε => B ε t) :=
      (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).sub
        continuous_const
    have : (e t - 1) * N = B 0 t := by simp [B, sub_mul]
    rw [this]
    exact cont.continuousWithinAt
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have dg (u) (hu : u ∈ Icc s t) : HasDerivAt (fun u => f u - f s) (deriv f u) u :=
    (h u hu).df.sub_const _
  have db (u) (hu : u ∈ Icc s t) :
      HasDerivAt (B ε) (deriv A u * (B ε u + N) + e u * ε) u := by
    dsimp [B]
    refine ((((h u hu).dA.sub_const (A s)).exp.mul
      ((((hasDerivAt_id' u).sub_const s).const_mul ε).const_add N)).sub_const N).congr_deriv ?_
    rw [mul_one, sub_add_cancel, mul_comm _ (deriv A u), mul_assoc]
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (f := fun u => f u - f s) (f' := deriv f)
    (fun u hu => (dg u hu).continuousAt.continuousWithinAt)
    (fun u hu => (dg u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by simp [B, e])
    (fun u hu => (db u hu).continuousAt.continuousWithinAt)
    (fun u hu => (db u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    ?_ (right_mem_Icc.mpr hst)
  intro u hu he
  have hz := h u (Ico_subset_Icc_self hu)
  refine hz.bound.trans_lt (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left ?_ hz.nonneg) (mul_pos (exp_pos _) hε))
  rw [← he]
  exact norm_le_norm_sub_add _ _

lemma bound_end (hst : s ≤ t) (h : ∀ u ∈ Icc s t, Growth A f u) :
    ‖f t‖ ≤ exp (A t - A s) * ‖f s‖ := by
  apply (norm_le_norm_sub_add (f t) (f s)).trans
  rw [← le_sub_iff_add_le, ← sub_one_mul]
  exact change hst h

variable {I : Set ℝ} {L : ℝ} (hi : I.OrdConnected) (hne : I.Nonempty)
variable (ha : Tendsto A (upperEnd I) (𝓝 L))
variable (h : ∀ᶠ t in upperEnd I, Growth A f t)
include hi hne ha h

/-- Thus late enough the change is as small as we like *relative*
to size at a chosen late time. -/
lemma localize {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in upperEnd I, ∀ᶠ t in upperEnd I,
      ‖f t - f s‖ ≤ ε * ‖f s‖ := by
  obtain ⟨a, haI, hg⟩ := (eventually_upperEnd hne).mp h
  have hlim : ∀ᶠ s in upperEnd I, exp (L - A s) - 1 < ε :=
    ((ha.const_sub L).rexp.sub_const 1).eventually_lt_const (by simpa using hε)
  filter_upwards [upperEnd_mem I, upperEnd_ge haI, hlim] with s hs has hls
  filter_upwards [upperEnd_mem I, upperEnd_ge hs,
    ((ha.sub_const (A s)).rexp.sub_const 1).eventually_lt_const hls] with t ht hst hl
  exact (change hst (fun u hu => hg u (hi.out hs ht hu) (has.trans hu.1))).trans
    (mul_le_mul_of_nonneg_right hl.le (norm_nonneg _))

public lemma vanishes (hf : Tendsto f (upperEnd I) (𝓝 0)) :
    ∀ᶠ t in upperEnd I, f t = 0 := by
  have := upperEnd_neBot hne
  filter_upwards [localize hi hne ha h (half_pos zero_lt_one)] with s hs
  have b := le_of_tendsto ((hf.sub_const (f s)).norm) hs
  rw [zero_sub, norm_neg, one_div_mul_eq_div] at b
  by_contra hz
  exact (half_lt_self (norm_pos_iff.mpr hz)).not_ge b

lemma bounded : ∃ M > (0 : ℝ), ∀ᶠ t in upperEnd I, ‖f t‖ < M := by
  have := upperEnd_neBot hne
  obtain ⟨s, hs⟩ := (localize hi hne ha h zero_lt_one).exists
  refine ⟨‖f s‖ + ‖f s‖ + 1, by positivity, ?_⟩
  filter_upwards [hs] with t ht
  rw [one_mul] at ht
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add_left ht _)).trans_lt (lt_add_one _)

public lemma converges [CompleteSpace E] :
    ∃ v, Tendsto f (upperEnd I) (𝓝 v) := by
  have := upperEnd_neBot hne
  obtain ⟨M, hM, hbd⟩ := bounded hi hne ha h
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩)
  intro ε hε
  have hp := div_pos (half_pos hε) hM
  obtain ⟨s, hs, hs'⟩ := (hbd.and (localize hi hne ha h hp)).exists
  refine ⟨Metric.ball (f s) (ε / 2), ?_, fun x hx y hy =>
    (dist_triangle_right x y (f s)).trans_lt
      ((add_lt_add hx hy).trans_eq (add_halves _))⟩
  rw [mem_map]
  filter_upwards [hs'] with t ht
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
  exact (ht.trans_lt (mul_lt_mul_of_pos_left hs hp)).trans_eq (div_mul_cancel₀ _ hM.ne')

end Growth

/-! ## Continuation -/

/-- Continuous induction. -/
public lemma march {P : ℝ → Prop} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, (∀ t ∈ Ico a s, P t) →
      ∀ᶠ t in 𝓝[≥] s, t ∈ Icc a b → P t) : ∀ s ∈ Icc a b, P s := by
  intro s hs
  by_contra bad
  let X := {t | t ∈ Icc a b ∧ ¬P t}
  have mem : s ∈ X := ⟨hs, bad⟩
  have ne : X.Nonempty := ⟨s, mem⟩
  have lo : a ∈ lowerBounds X := fun _ hx => hx.1.1
  have g := isGLB_csInf ne ⟨a, lo⟩
  have hi := (g.1 mem).trans hs.2
  apply g.frequently_mem ne
  have left (t) (ht : t ∈ Ico a (sInf X)) : P t := by
    by_contra no
    exact ht.2.not_ge (g.1 (show t ∈ X from ⟨⟨ht.1, ht.2.le.trans hi⟩, no⟩))
  exact (h _ ⟨g.2 lo, hi⟩ left).mono fun t yes hx => hx.2 (yes hx.1)

/-- Bootstrap with continuation: P stands for being in the domain of
the estimates. It persists locally and a finite left limit of f of norm
≤ ε guards against leaving. Small enough initial error thus ensures
existence through b, with controlled final error. -/
public lemma Growth.bootstrap [CompleteSpace E]
    {P : ℝ → Prop} {f : ℝ → E} {a b C ε : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (locality : ∀ s ∈ Icc a b, P s → (∀ᶠ t in 𝓝 s, P t) ∧ ContinuousAt f s)
    (closed : ∀ s ∈ Ioc a b, (∀ t ∈ Ico a s, P t) →
      ∀ v, Tendsto f (𝓝[<] s) (𝓝 v) → ‖v‖ ≤ ε → P s)
    (grow : ∀ s ∈ Icc a b, P s → ‖f s‖ ≤ ε → Growth (fun t => C * t) f s)
    (ha : P a) (small : exp (C * b - C * a) * ‖f a‖ < ε) :
    P b ∧ ‖f b‖ ≤ exp (C * b - C * a) * ‖f a‖ := by
  suffices h : ∀ s ∈ Icc a b, P s ∧ ‖f s‖ ≤ ε from
    ⟨(h b ⟨hab, le_rfl⟩).1,
     bound_end hab (fun s hs => grow s hs (h s hs).1 (h s hs).2)⟩
  apply march
  intro s hs left
  have step (t) (ht : t ∈ Ico a s) : Growth (fun t => C * t) f t :=
    grow t ⟨ht.1, ht.2.le.trans hs.2⟩ (left t ht).1 (left t ht).2
  -- The bootstrap statement holds through s by the continuation
  -- criterion: Growth produces the needed left limit.
  obtain ⟨ps, le⟩ : P s ∧ ‖f s‖ ≤ ε := by
    rcases hs.1.eq_or_lt with rfl | lt
    · exact ⟨ha, (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hab hC)))).trans small.le⟩
    have hl : Tendsto (fun t => C * t) (upperEnd (Ico a s)) (𝓝 (C * s)) := by
      rw [upperEnd_Ico lt]
      exact (continuous_const.mul continuous_id).continuousWithinAt
    obtain ⟨v, hv⟩ := converges ordConnected_Ico ⟨_, left_mem_Ico.mpr lt⟩ hl
      ((upperEnd_mem _).mono step)
    rw [upperEnd_Ico lt] at hv
    have bd : ‖v‖ ≤ ε := le_of_tendsto hv.norm (mem_of_superset (Ico_mem_nhdsLT lt)
      (fun t ht => (left t ht).2))
    have ok := closed s ⟨lt, hs.2⟩ (fun t ht => (left t ht).1) v hv bd
    have eq : v = f s := tendsto_nhds_unique hv (locality s hs ok).2.continuousWithinAt
    exact ⟨ok, eq ▸ bd⟩
  -- Improve and continue to a right neighborhood.
  have lt : ‖f s‖ < ε := by
    refine (bound_end hs.1 (A := fun t => C * t) ?_).trans_lt
      ((mul_le_mul_of_nonneg_right (exp_monotone (sub_le_sub
        (mul_le_mul_of_nonneg_left hs.2 hC) le_rfl)) (norm_nonneg _)).trans_lt small)
    intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · exact grow t hs ps le
    · exact step t ⟨ht.1, h⟩
  obtain ⟨ev, cont⟩ := locality s hs ps
  apply mem_nhdsWithin_of_mem_nhds
  exact (ev.and (cont.norm.tendsto.eventually_lt_const lt)).mono fun _ h _ => ⟨h.1, h.2.le⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine
