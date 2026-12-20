module

public import OAI.NumberTheory.BSD.Prob.Degree.Opt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Analysis.Convex.Deriv
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Derivatives of calls and stability of optimizers

Negative left and right derivatives are lengths of greatest and least
optimizers (relative lengths for an interval). Moreover at differentiability
the optimizer is unique and near-optimizers converge to it.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Set Filter Topology

lemma differentiableAt_iff_of_convex {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) {x : ℝ} :
    DifferentiableAt ℝ f x ↔ derivWithin f (Iio x) x = derivWithin f (Ioi x) x := by
  refine ⟨fun hd => ?_, fun e => ?_⟩
  · rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _),
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
  · have hx : x ∈ interior (univ : Set ℝ) := by simp
    have l := h.hasDerivWithinAt_leftDeriv_of_mem_interior hx
    have r := h.hasDerivWithinAt_rightDeriv_of_mem_interior hx
    rw [e] at l
    exact ((l.Iic_of_Iio.union r).hasDerivAt (by simp)).differentiableAt

lemma countable_not_differentiableAt_of_convex {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) :
    {x | ¬DifferentiableAt ℝ f x}.Countable := by
  let I x := Ioo (derivWithin f (Iio x) x) (derivWithin f (Ioi x) x)
  have hd {x y} (hxy : x < y) : Disjoint (I x) (I y) := by
    have hle := (h.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) hxy).trans
      (h.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) hxy)
    exact disjoint_left.mpr fun _ hx hy => (hx.2.trans_le hle).not_gt hy.1
  have hp : {x | ¬DifferentiableAt ℝ f x}.PairwiseDisjoint I :=
    fun _ _ _ _ hxy => (lt_or_gt_of_ne hxy).elim hd fun ht => (hd ht).symm
  exact hp.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun x hx =>
    nonempty_Ioo.mpr ((h.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).lt_of_ne
      (fun e => hx ((differentiableAt_iff_of_convex h).mpr e))))

variable {L : Type*} [RankLat L] {D : Degree L}
  {a b x y : L} {s t : ℝ}

lemma countable_not_differentiableAt_callBetween (D : Degree L) (ha : D.reg a) (hab : a ≤ b) :
    {s | ¬DifferentiableAt ℝ (D.callBetween a b) s}.Countable :=
  countable_not_differentiableAt_of_convex (D.convexOn_callBetween ha hab)

lemma countable_not_differentiableAt_callOn (D : Degree L) (b : L) :
    {s | ¬DifferentiableAt ℝ (D.callOn b) s}.Countable :=
  countable_not_differentiableAt_of_convex (D.convexOn_callBetween D.reg_bot bot_le)

lemma countable_not_differentiableAt_call (D : Degree L) :
    {s | ¬DifferentiableAt ℝ D.call s}.Countable :=
  countable_not_differentiableAt_of_convex (D.convexOn_callBetween D.reg_bot bot_le)

/-! ## Stability -/

/-- Diameter estimate by the symmetric second difference of call. -/
lemma dist_le_callBetween (D : Degree L) (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b)
    (hy : D.reg y) (hya : a ≤ y) (hyb : y ≤ b) (s δ : ℝ) :
    δ * dist x y ≤ D.callBetween a b (s + δ) + D.callBetween a b (s - δ)
      - 2 * D.callBetween a b s + D.lossBetween a b s x + D.lossBetween a b s y := by
  rw [dist_eq_d1, d1, gap, gap, inf_comm y]
  cash only [len_val x y, D.supermod hx hy,
    D.le_callBetween (D.reg_inf hx hy) (le_inf hxa hya) (inf_le_left.trans hxb) (s + δ),
    D.le_callBetween (D.reg_sup hx hy) (hxa.trans le_sup_left) (sup_le hxb hyb) (s - δ)]
    unfold [lossBetween]

lemma dist_le_call (D : Degree L) (hx : D.reg x) (hy : D.reg y) (s δ : ℝ) :
    δ * dist x y ≤ D.call (s + δ) + D.call (s - δ) - 2 * D.call s
      + (D.call s - (D.d x - s * len x)) + (D.call s - (D.d y - s * len y)) := by
  simpa [lossBetween] using D.dist_le_callBetween hx bot_le le_top hy bot_le le_top s δ

lemma exists_small_second_difference {f : ℝ → ℝ} (h : DifferentiableAt ℝ f s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, f (s + δ) + f (s - δ) - 2 * f s < δ * ε := by
  obtain ⟨r,hr,k⟩ := Metric.tendsto_nhdsWithin_nhds.mp h.hasDerivAt.tendsto_slope (ε/2) (by positivity)
  obtain ⟨δ,hδ,hd⟩ := exists_between hr
  have h₁ := k (x := s+δ) (by simp [ne_of_gt hδ]) (by cash only [hδ, hd])
  have h₂ := k (x := s-δ) (by simp [ne_of_gt hδ]) (by cash only [hδ, hd])
  rw [slope_def_field] at h₁ h₂
  exact ⟨δ, hδ, by cash only [h₁, h₂, hδ]⟩

lemma stable_nearBetween (D : Degree L) (h : DifferentiableAt ℝ (D.callBetween a b) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {x y}, D.NearBetween a b s x r → D.NearBetween a b s y r → dist x y < ε := by
  obtain ⟨δ,hδ,k⟩ := exists_small_second_difference h (half_pos hε)
  refine ⟨δ*ε/4, by positivity, fun {x y} hx hy => ?_⟩
  cash only [D.dist_le_callBetween hx.reg hx.lo hx.hi hy.reg hy.lo hy.hi s δ,
    hx.loss_le, hy.loss_le, k, hδ]

lemma stable_call (D : Degree L) (h : DifferentiableAt ℝ D.call s) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {x y}, D.reg x → D.call s - r ≤ D.d x - s * len x →
      D.reg y → D.call s - r ≤ D.d y - s * len y → dist x y < ε := by
  obtain ⟨r,hr,k⟩ := D.stable_nearBetween h hε
  have p {x} (hx : D.reg x) (he : D.call s - r ≤ D.d x - s * len x) :
      D.NearBetween ⊥ ⊤ s x r :=
    ⟨hx,bot_le,le_top,by simpa [lossBetween] using sub_le_comm.mp he⟩
  exact ⟨r,hr,fun hx ex hy ey => k (p hx ex) (p hy ey)⟩

lemma OptBetween.unique (hx : D.OptBetween a b s x) (hy : D.OptBetween a b s y)
    (h : DifferentiableAt ℝ (D.callBetween a b) s) :
    x = y := by
  by_contra ne
  obtain ⟨_, hr, k⟩ := D.stable_nearBetween h (dist_pos.mpr ne)
  exact (lt_irrefl _) (k (hx.near.mono hr.le) (hy.near.mono hr.le))

lemma OptBetween.eq_weakBetween (hx : D.OptBetween a b s x)
    (h : DifferentiableAt ℝ (D.callBetween a b) s) :
    x = D.weakBetween a b s :=
  hx.le_weakBetween.antisymm (sSup_le fun _ hy => (hx.unique hy h).ge)

lemma OptBetween.eq_strictBetween (hx : D.OptBetween a b s x)
    (h : DifferentiableAt ℝ (D.callBetween a b) s) :
    x = D.strictBetween a b s :=
  le_antisymm (le_sInf fun _ hy => (hx.unique hy h).le) hx.strictBetween_le

lemma OptOn.eq_weakOn (hx : D.OptOn b s x)
    (h : DifferentiableAt ℝ (D.callOn b) s) :
    x = D.weakOn b s :=
  hx.eq_weakBetween h

lemma OptOn.eq_strictOn (hx : D.OptOn b s x)
    (h : DifferentiableAt ℝ (D.callOn b) s) :
    x = D.strictOn b s :=
  hx.eq_strictBetween h

lemma Opt.eq_weak (hx : D.Opt s x)
    (h : DifferentiableAt ℝ D.call s) :
    x = D.weak s :=
  hx.eq_weakBetween h

lemma Opt.eq_strict (hx : D.Opt s x)
    (h : DifferentiableAt ℝ D.call s) :
    x = D.strict s :=
  hx.eq_strictBetween h

/-! ## Derivative formulas -/

lemma OptBetween.slope_le (hx : D.OptBetween a b s x) (h : t < s) :
    slope (D.callBetween a b) s t ≤ -(len x - len a) := by
  rw [slope_def_field]
  cash only [hx.supporting t, h]

lemma OptBetween.le_slope (hx : D.OptBetween a b s x) (h : s < t) :
    -(len x - len a) ≤ slope (D.callBetween a b) s t := by
  rw [slope_def_field]
  cash only [hx.supporting t, h]

lemma OptBetween.deriv_callBetween (hx : D.OptBetween a b s x)
    (h : DifferentiableAt ℝ (D.callBetween a b) s) :
    deriv (D.callBetween a b) s = -(len x - len a) := by
  obtain ⟨l,r⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt
  exact le_antisymm (le_of_tendsto l (mem_of_superset self_mem_nhdsWithin (fun _ => hx.slope_le)))
    (ge_of_tendsto r (mem_of_superset self_mem_nhdsWithin (fun _ => hx.le_slope)))

lemma OptOn.deriv_callOn (hx : D.OptOn b s x) (h : DifferentiableAt ℝ (D.callOn b) s) :
    deriv (D.callOn b) s = -len x := by
  simpa using hx.deriv_callBetween h

lemma Opt.deriv_call (hx : D.Opt s x) (h : DifferentiableAt ℝ D.call s) :
    deriv D.call s = -len x :=
  hx.deriv_callOn h

namespace Closed
variable (h : D.Closed)
include h

lemma hasDerivWithinAt_callBetween_left (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    HasDerivWithinAt (D.callBetween a b) (-(len (D.weakBetween a b s) - len a)) (Iio s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Iio s from lt_irrefl s)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((h.tendsto_weakBetween_left ha hab s).len.sub_const _).neg tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_comm]
    exact (h.opt_weakBetween ha hab t).le_slope ht
  · filter_upwards [self_mem_nhdsWithin] with t ht using (h.opt_weakBetween ha hab s).slope_le ht

lemma hasDerivWithinAt_callBetween_right (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    HasDerivWithinAt (D.callBetween a b) (-(len (D.strictBetween a b s) - len a)) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((h.tendsto_strictBetween_right ha hab s).len.sub_const _).neg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using (h.opt_strictBetween ha hab s).le_slope ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_comm]
    exact (h.opt_strictBetween ha hab t).slope_le ht

lemma hasDerivWithinAt_callOn_left (b : L) (s : ℝ) :
    HasDerivWithinAt (D.callOn b) (-len (D.weakOn b s)) (Iio s) s := by
  simpa using h.hasDerivWithinAt_callBetween_left (b := b) D.reg_bot bot_le s

lemma hasDerivWithinAt_call_left (s : ℝ) :
    HasDerivWithinAt D.call (-len (D.weak s)) (Iio s) s :=
  h.hasDerivWithinAt_callOn_left _ s

lemma derivWithin_callBetween_left (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    derivWithin (D.callBetween a b) (Iio s) s = -(len (D.weakBetween a b s) - len a) :=
  (h.hasDerivWithinAt_callBetween_left ha hab s).derivWithin (uniqueDiffWithinAt_Iio _)

lemma derivWithin_callOn_left (b : L) (s : ℝ) :
    derivWithin (D.callOn b) (Iio s) s = -len (D.weakOn b s) :=
  (h.hasDerivWithinAt_callOn_left b s).derivWithin (uniqueDiffWithinAt_Iio _)

lemma derivWithin_call_left (s : ℝ) :
    derivWithin D.call (Iio s) s = -len (D.weak s) :=
  (h.hasDerivWithinAt_call_left s).derivWithin (uniqueDiffWithinAt_Iio _)

lemma hasDerivWithinAt_callOn_right (b : L) (s : ℝ) :
    HasDerivWithinAt (D.callOn b) (-len (D.strictOn b s)) (Ioi s) s := by
  simpa using h.hasDerivWithinAt_callBetween_right (b := b) D.reg_bot bot_le s

lemma hasDerivWithinAt_call_right (s : ℝ) :
    HasDerivWithinAt D.call (-len (D.strict s)) (Ioi s) s :=
  h.hasDerivWithinAt_callOn_right _ s

lemma derivWithin_callBetween_right (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    derivWithin (D.callBetween a b) (Ioi s) s = -(len (D.strictBetween a b s) - len a) :=
  (h.hasDerivWithinAt_callBetween_right ha hab s).derivWithin (uniqueDiffWithinAt_Ioi _)

lemma derivWithin_callOn_right (b : L) (s : ℝ) :
    derivWithin (D.callOn b) (Ioi s) s = -len (D.strictOn b s) :=
  (h.hasDerivWithinAt_callOn_right b s).derivWithin (uniqueDiffWithinAt_Ioi _)

lemma derivWithin_call_right (s : ℝ) :
    derivWithin D.call (Ioi s) s = -len (D.strict s) :=
  (h.hasDerivWithinAt_call_right s).derivWithin (uniqueDiffWithinAt_Ioi _)

lemma differentiableAt_callBetween_iff (ha : D.reg a) (hab : a ≤ b) :
    DifferentiableAt ℝ (D.callBetween a b) s ↔ D.weakBetween a b s = D.strictBetween a b s := by
  refine ⟨fun hd => (h.opt_weakBetween ha hab s).eq_strictBetween hd, fun e => ?_⟩
  rw [differentiableAt_iff_of_convex (D.convexOn_callBetween ha hab),
    h.derivWithin_callBetween_left ha hab, h.derivWithin_callBetween_right ha hab, e]

lemma differentiableAt_callOn_iff :
    DifferentiableAt ℝ (D.callOn b) s ↔ D.weakOn b s = D.strictOn b s :=
  h.differentiableAt_callBetween_iff D.reg_bot bot_le

lemma differentiableAt_call_iff :
    DifferentiableAt ℝ D.call s ↔ D.weak s = D.strict s :=
  h.differentiableAt_callOn_iff

/-! ## One-sided stability at any strike -/

section
variable (ha : D.reg a) (hab : a ≤ b)
  {ι : Type*} {l : Filter ι} {X : ι → L}
  (hX : ∀ᶠ i in l, D.reg (X i) ∧ a ≤ X i ∧ X i ≤ b)
  (hloss : Tendsto (fun i => D.lossBetween a b s (X i)) l (𝓝 0))
include ha hab hX hloss

lemma tendsto_gap_weakBetween :
    Tendsto (fun i => gap (X i) (D.weakBetween a b s)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (gap_nonneg ..), ?_⟩
  intro ε hε
  let Y := D.weakBetween a b
  have hg : Tendsto (fun t => gap (Y t) (Y s)) (𝓝[<] s) (𝓝 0) := by
    rw [← gap_self (Y s)]
    exact (h.tendsto_weakBetween_left ha hab s).gap tendsto_const_nhds
  obtain ⟨t,hg,ht⟩ := ((hg.eventually (gt_mem_nhds (half_pos hε))).and
    (show ∀ᶠ t in 𝓝[<] s, t < s from self_mem_nhdsWithin)).exists
  change gap (Y t) (Y s) < ε/2 at hg
  have hy : D.OptBetween a b t (Y t) := h.opt_weakBetween ha hab t
  filter_upwards [hX, hloss.eventually (gt_mem_nhds
    (mul_pos (sub_pos.mpr ht) (half_pos hε)))] with i hx he
  change D.lossBetween a b s (X i) < (s-t) * (ε/2) at he
  refine (gap_triangle (X i) (Y t) (Y s)).trans_lt ?_
  cash only [D.gap_le_lossBetween hx.1 hx.2.1 hx.2.2 hy.reg hy.lo hy.hi le_rfl le_rfl s t,
    hy.loss_eq_zero, hg, he, ht]

lemma tendsto_gap_strictBetween :
    Tendsto (fun i => gap (D.strictBetween a b s) (X i)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (gap_nonneg ..), ?_⟩
  intro ε hε
  let Y := D.strictBetween a b
  have hg : Tendsto (fun t => gap (Y s) (Y t)) (𝓝[>] s) (𝓝 0) := by
    rw [← gap_self (Y s)]
    exact tendsto_const_nhds.gap (h.tendsto_strictBetween_right ha hab s)
  obtain ⟨t,hg,ht⟩ := ((hg.eventually (gt_mem_nhds (half_pos hε))).and
    (show ∀ᶠ t in 𝓝[>] s, s < t from self_mem_nhdsWithin)).exists
  change gap (Y s) (Y t) < ε/2 at hg
  have hy : D.OptBetween a b t (Y t) := h.opt_strictBetween ha hab t
  filter_upwards [hX, hloss.eventually (gt_mem_nhds
    (mul_pos (sub_pos.mpr ht) (half_pos hε)))] with i hx he
  change D.lossBetween a b s (X i) < (t-s) * (ε/2) at he
  refine (gap_triangle (Y s) (Y t) (X i)).trans_lt ?_
  cash only [D.gap_le_lossBetween hy.reg hy.lo hy.hi hx.1 hx.2.1 hx.2.2 le_rfl le_rfl t s,
    hy.loss_eq_zero, hg, he, ht]

lemma tendsto_weakBetween_of_len
    (hlen : Tendsto (fun i => len (X i)) l (𝓝 (len (D.weakBetween a b s)))) :
    Tendsto X l (𝓝 (D.weakBetween a b s)) := by
  have e (x y : L) : dist x y = gap x y + gap x y + (len y - len x) := by
    rw [dist_eq_d1, d1, gap, gap, inf_comm]; cash only
  have g := h.tendsto_gap_weakBetween ha hab hX hloss
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [e]
  simpa using (g.add g).add ((tendsto_const_nhds (x := len (D.weakBetween a b s))).sub hlen)

lemma tendsto_strictBetween_of_len
    (hlen : Tendsto (fun i => len (X i)) l (𝓝 (len (D.strictBetween a b s)))) :
    Tendsto X l (𝓝 (D.strictBetween a b s)) := by
  have e (x y : L) : dist x y = gap y x + gap y x + (len x - len y) := by
    rw [dist_eq_d1, d1, gap, gap, inf_comm]; cash only
  have g := h.tendsto_gap_strictBetween ha hab hX hloss
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [e]
  simpa using (g.add g).add (hlen.sub_const (len (D.strictBetween a b s)))

lemma tendsto_weakBetween_of_differentiableAt
    (hd : DifferentiableAt ℝ (D.callBetween a b) s) :
    Tendsto X l (𝓝 (D.weakBetween a b s)) := by
  have g := h.tendsto_gap_weakBetween ha hab hX hloss
  have g' := h.tendsto_gap_strictBetween ha hab hX hloss
  rw [← (h.differentiableAt_callBetween_iff ha hab).mp hd] at g'
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_d1, d1]
  simpa using g.add g'

end

variable {ι : Type*} {l : Filter ι} {X : ι → L}
  (hX : ∀ᶠ i in l, D.reg (X i))
  (hc : Tendsto (fun i => D.d (X i) - s * len (X i)) l (𝓝 (D.call s)))
include hX hc

lemma tendsto_weak_of_len
    (hlen : Tendsto (fun i => len (X i)) l (𝓝 (len (D.weak s)))) :
    Tendsto X l (𝓝 (D.weak s)) := by
  refine h.tendsto_weakBetween_of_len D.reg_bot le_top
    (hX.mono fun _ hi => ⟨hi,bot_le,le_top⟩) ?_ hlen
  simpa [lossBetween] using (tendsto_const_nhds (x := D.call s)).sub hc

lemma tendsto_strict_of_len
    (hlen : Tendsto (fun i => len (X i)) l (𝓝 (len (D.strict s)))) :
    Tendsto X l (𝓝 (D.strict s)) := by
  refine h.tendsto_strictBetween_of_len D.reg_bot le_top
    (hX.mono fun _ hi => ⟨hi,bot_le,le_top⟩) ?_ hlen
  simpa [lossBetween] using (tendsto_const_nhds (x := D.call s)).sub hc

lemma tendsto_weak_of_differentiableAt
    (hd : DifferentiableAt ℝ D.call s) :
    Tendsto X l (𝓝 (D.weak s)) := by
  refine h.tendsto_weakBetween_of_differentiableAt D.reg_bot le_top
    (hX.mono fun _ hi => ⟨hi,bot_le,le_top⟩) ?_ hd
  simpa [lossBetween] using (tendsto_const_nhds (x := D.call s)).sub hc

end Closed
end OAI.NumberTheory.BSD.Degree
