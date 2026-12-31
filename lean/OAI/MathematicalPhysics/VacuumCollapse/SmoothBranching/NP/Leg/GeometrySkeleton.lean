module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryEnd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Preparing the threading

A skeleton prepares passage to a chart in which

* a temporal function `t` gives the time coordinate, with exact forms
  near the vertex and at the end;
* a field `W` becomes radial Euler, ruling null infinity, and respecting
  enlarged domains up to a wall level of signed depth `F`;
* a conformal factor `a` gives the desired conformal representative,
  and we have a coframe `b` for it, both also with exact end forms.

All with open margins, including through both sides of the cone at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Coord
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching.Extensions
open scoped RealArith SmoothAt
open End
variable {l : Leg} {p q y : V 4}

@[expose] public section

def core (l : Leg) := 𝓝ˢ l.K ⊔ l.endFilter

def future (l : Leg) (p : V 4) := (Cone.ofSlice (l.g p)).reverse

structure Clock (l : Leg) where
  leg : l.Good ∞
  L : V 4 ≃L[ℝ] V 4
  axes : l.Axes L
  polar : l.PolarChart ∞ L

  t : V 4 → ℝ
  cd_t_K : ∀ᶠ p in 𝓝ˢ l.K, ContDiffAt ℝ ∞ t p
  lt_K (p : V 4) : p ∈ l.K → t p < topTime
  t_pos (p : V 4) : p ∈ l.K → p ≠ l.v → 0 < t p
  oriented (p : V 4) : p ∈ l.K → (l.future p).temporal (grad t p)
  t_tip : t =ᶠ[𝓝 l.v] fun p => polar.Z p 0
  t_end : t ∘ l.toLeg =ᶠ[tail] late

  pad : V 4 → ℝ
  F : V 4 → ℝ
  pad_range (p : V 4) : pad p ∈ Icc 1 6
  cd_pad : ContDiff ℝ ∞ pad
  F_eq (p : V 4) : F p = l.depth p / pad p
  F_end : F ∘ l.toLeg =ᶠ[tail] fun y => -ratioY y

structure Clock.Regular (k : Clock l) (p : V 4) : Prop where
  reg : RegVac l.g l.Ω p
  dΩ : l.Ω p = 0 → p ≠ l.v → fderiv ℝ l.Ω p ≠ 0
  cd_t : ContDiffAt ℝ ∞ k.t p
  lt : k.t p < topTime
  times : ∃ c : Cone 4, c.Good ∧ c.g = l.g p ∧
    c.temporal (grad k.t p) ∧ (k.F p ≤ 0 → c.temporal (-grad k.F p))

structure Clock.Thread (k : Clock l) (p w : V 4) : Prop where
  dt : fderiv ℝ k.t p w = k.t p
  slope : k.F p ≤ 0 → fderiv ℝ k.F p w ≤ 0
  tangent : l.Ω p = 0 → fderiv ℝ l.Ω p w = 0
  ruling : l.Ω p = 0 → ∀ u, fderiv ℝ l.Ω p u = 0 → bil (l.g p) w u = 0

def endW (l : Leg) (y : V 4) :=
  (-late y / gap y) • fderiv ℝ l.toLeg y y

structure Clock.Field (k : Clock l) (W : V 4 → V 4) : Prop where
  thread : ∀ᶠ p in l.core, ContDiffAt ℝ ∞ W p ∧ k.Thread p (W p)
  tip : W =ᶠ[𝓝 l.v] l.X
  tail : W ∘ l.toLeg =ᶠ[tail] l.endW

structure Dressing (l : Leg) (a : V 4 → ℝ) (b : V 4 → Mat 4 4) : Prop where
  pos (p : V 4) : 0 < a p
  cd : ContDiff ℝ ∞ a
  tip : a =ᶠ[𝓝 l.v] fun _ => 1
  tail_a : a =ᶠ[l.endFilter] l.endFactor
  tail_b : ∀ᶠ y in tail, b (l.toLeg y) * jacmat l.toLeg y = sliceCoframe (G l.m y)
  framed : ∀ᶠ p in l.core, Cartan.Framed (fun q => a q ^ 2 • l.g q) b ∞ p

structure Skeleton (l : Leg) extends Clock l where
  W : V 4 → V 4
  a : V 4 → ℝ
  b : V 4 → Mat 4 4
  regular : ∀ᶠ p in l.core, toClock.Regular p
  field : toClock.Field W
  dress : Dressing l a b

lemma core_iff {P : V 4 → Prop} :
    (∀ᶠ p in l.core, P p) ↔ (∀ p ∈ l.K, ∀ᶠ q in 𝓝 p, P q) ∧
      (∀ᶠ y in tail, P (l.toLeg y)) := by
  rw [core, eventually_sup]
  exact and_congr mem_nhdsSet_iff_forall Iff.rfl

lemma core_of_K (hp : p ∈ l.K) : 𝓝 p ≤ l.core :=
  (nhds_le_nhdsSet hp).trans le_sup_left

lemma core_of_end : l.endFilter ≤ l.core := le_sup_right

lemma Good.core_near [Static.API] (hl : l.Good ∞) {P : V 4 → Prop}
    (h : ∀ᶠ p in l.core, P p) : ∀ᶠ p in l.core, ∀ᶠ q in 𝓝 p, P q := by
  refine core_iff.mpr ⟨fun p hp => eventually_eventually_nhds.mpr (h.filter_mono (core_of_K hp)),
    hl.end_near (h.filter_mono core_of_end)⟩

/-! ### Temporal surgery -/

lemma combo_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    0 < (1-t) * a + t * b := by
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

structure Time (c : Cone 4) (t : V 4 → ℝ) (p : V 4) : Prop where
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ t q
  temporal : c.temporal (grad t p)

namespace Time
variable {c : Cone 4} {t u : V 4 → ℝ}

lemma cd (h : Time c t p) : ContDiffAt ℝ ∞ t p := h.smooth.self_of_nhds

lemma diff (h : Time c t p) : DifferentiableAt ℝ t p :=
  h.cd.differentiableAt (by simp)

lemma congr (h : Time c t p) (hu : u =ᶠ[𝓝 p] t) : Time c u p :=
  ⟨(h.smooth.and hu.eventuallyEq_nhds).mono fun _ ⟨h1, h2⟩ => h1.congr_of_eventuallyEq h2,
    grad_congr hu ▸ h.temporal⟩

lemma turn (h : Time c t p) : Time c.reverse (fun q => topTime - t q) p where
  smooth := h.smooth.mono fun _ ht => contDiffAt_const.sub ht
  temporal := by rw [grad_const_sub, c.reverse_temporal, neg_neg]; exact h.temporal

lemma blend (ht : Time c t p) (hu : Time c u p) (hle : u p ≤ t p)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hm : Monotone f) (hr : f (u p) ∈ Icc 0 1) :
    Time c (fun q => u q + f (u q) * (t q - u q)) p where
  smooth := (ht.smooth.and hu.smooth).mono fun _ ⟨ht, hu⟩ =>
    hu.add ((hf.contDiffAt.comp _ hu).mul (ht.sub hu))
  temporal := Reset.temporal_blend hu.diff ht.diff hle
    (hf.differentiable (by simp) _) hm hr hu.temporal ht.temporal

end Time

/-- Affine model used away from the vertex and end. -/
def affine (a : ℝ) (p : V 4) := 1/8 - a * p 0

lemma affine_time {a : ℝ} (ha : 0 < a) {g} (hg : Sliced g) :
    Time (Cone.ofSlice g).reverse (affine a) p := by
  unfold affine
  constructor
  · exact .of_forall fun _ => by smooth_at
  · rw [Cone.reverse_temporal, grad_const_sub, neg_neg, grad_const_mul, grad_proj]
    exact hg.temporal.smul ha

/-- Use through radius M; P is freely specified, provided it holds
near the vertex. -/
def Middle (l : Leg) (P : V 4 → Prop) (M : ℝ) (t : V 4 → ℝ) :=
  ∃ a, 0 < a ∧ ∀ p ∈ l.K, rad (sp p) ≤ M →
    t =ᶠ[𝓝 p] affine a ∨ (P p ∧ t p ≤ affine a p)

end

lemma surgery {t u r : V 4 → ℝ} {K : Set (V 4)} {C : V 4 → Cone 4}
    (hr : Continuous r)
    (hc : IsCompact (K ∩ {p | r p = 0}))
    (ht : ∀ p ∈ K, Time (C p) t p)
    (hu : ∀ p ∈ K, 0 ≤ r p → Time (C p) u p ∧ u p ≤ t p ∧ (r p = 0 → 0 < u p))
    {e : Filter (V 4)} (he : ∀ᶠ p in e, 0 ≤ r p) (hz : Tendsto u e (𝓝 0)) :
    ∃ s, s =ᶠ[e] u ∧
      ∀ p ∈ K, Time (C p) s p ∧ s p ≤ t p ∧
        (s =ᶠ[𝓝 p] t ∨ (0 ≤ r p ∧ u p ≤ s p)) := by
  obtain ⟨b, hb, hmin⟩ := hc.exists_forall_le' (f := u)
    (fun p hp => (hu p hp.1 (ge_of_eq hp.2)).1.cd.continuousAt.continuousWithinAt)
    (fun p hp => (hu p hp.1 (ge_of_eq hp.2)).2.2 hp.2)
  obtain ⟨f, hf, hm, hrange, h0, h1⟩ := Reset.cutoff (show b/3 < b/2 by rarith [hb])
  let v p := u p + f (u p) * (t p - u p)
  let s p := if r p < 0 then t p else v p
  refine ⟨s, ?_, fun p hp => ?_⟩
  · filter_upwards [he, hz.eventually (gt_mem_nhds (show 0 < b/3 by rarith [hb]))] with p h hp
    simp [s, h.not_gt, v, h0 _ hp.le]
  rcases lt_or_ge (r p) 0 with h|h
  · have heq : s =ᶠ[𝓝 p] t :=
      (hr.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h => ite_eq_left h
    exact ⟨(ht _ hp).congr heq, heq.eq_of_nhds.le, .inl heq⟩
  obtain ⟨hut, hle, _⟩ := hu p hp h
  have heq : s =ᶠ[𝓝 p] v := by
    rcases h.eq_or_lt with he|he
    · have hlow : b/2 < u p := lt_of_lt_of_le (half_lt_self hb) (hmin _ ⟨hp, he.symm⟩)
      filter_upwards [hut.cd.continuousAt.eventually (lt_mem_nhds hlow)] with q hq
      simp [s, v, h1 _ hq.le]
    · exact (hr.continuousAt.eventually (lt_mem_nhds he)).mono fun _ h => ite_eq_right h.not_gt
  have k := hrange (u p)
  refine ⟨((ht p hp).blend hut hle hf hm k).congr heq, ?_, .inr ⟨h, ?_⟩⟩
  · rw [heq.eq_of_nhds]; unfold v; rarith [k.2 * hle]
  · rw [heq.eq_of_nhds]; unfold v; rarith [k.1 * hle]

public lemma grad_row {f : V 4 → V 4} (hf : DifferentiableAt ℝ f p) (i : Fin 4) :
    grad (fun q => f q i) p = jacmat f p i := by
  funext j
  rw [grad, jacmat_apply, pd, pd, fderiv_apply hf]
  rfl

namespace Good
variable (hl : l.Good ∞)
include hl

lemma middle_time :
    ∃ a, 0 < a ∧ ∀ p ∈ l.K, Time (l.future p) (affine a) p ∧
      affine a p ∈ Icc (1/16) (3/16) := by
  obtain ⟨c, hc⟩ := hl.bounded
  have hc0 := (abs_nonneg _).trans (hc _ hl.vertex.1)
  have hc' : 0 < c+1 := by rarith [hc0]
  let a := (c+1)⁻¹ / 16
  have ha : 0 < a := by unfold a; positivity
  have he : a * (c+1) = 1/16 := by unfold a; rarith [inv_mul_cancel₀ hc'.ne']
  refine ⟨a, ha, fun p hp => ⟨affine_time ha (hl.eqs hp).sliced, ?_⟩⟩
  obtain ⟨h1, h2⟩ := abs_le.mp (hc _ hp)
  unfold affine
  exact ⟨by rarith [he, h2 * ha, ha], by rarith [he, h1 * ha, ha]⟩

lemma tip_time {L} (c : l.PolarChart ∞ L) (hL : l.Axes L)
    {P : V 4 → Prop} (hv : ∀ᶠ p in 𝓝 l.v, P p) (M : ℝ) :
    ∃ t, l.Middle P M t ∧ (t =ᶠ[𝓝 l.v] fun p => c.Z p 0) ∧
      ∀ p ∈ l.K, Time (l.future p) t p ∧ t p ≤ 3/16 ∧ (p ≠ l.v → 0 < t p) := by
  obtain ⟨b, hb, ht⟩ := hl.middle_time
  let u p := c.Z p 0
  have cd (p) (hp : p ∈ c.B) : ContDiffAt ℝ ∞ u p :=
    (contDiffAt_apply ℝ ℝ 0 _).comp _ (c.cdZ hp)
  have hz : Tendsto u (𝓝 l.v) (𝓝 0) := by
    simpa only [u, c.Z_v, Pi.zero_apply] using (cd _ c.mem).continuousAt.tendsto
  have he : ∀ᶠ p in 𝓝 l.v, p ∈ l.K →
      Time (l.future p) u p ∧ u p ≤ affine b p ∧ (p ≠ l.v → 0 < u p) := by
    filter_upwards [hl.cone_Z c hL, hl.temporal_Z c hL, c.isOpen.mem_nhds c.mem,
      hz.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by rarith))]
      with p hcone htemp hp hu hk
    refine ⟨⟨?_, ?_⟩, hu.le.trans (ht _ hk).2.1, fun hn =>
      cone_pos (hcone.mp hk) (c.Z_ne hp hn)⟩
    · filter_upwards [c.isOpen.mem_nhds hp] using cd
    · rw [future, Cone.reverse_temporal, show grad u p = _ from grad_row (c.dZ hp) 0]
      exact htemp
  obtain ⟨a, ha, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (he.and hv)
  let r (p : V 4) := a - dist p l.v
  have hr : Continuous r := continuous_const.sub (continuous_id.dist continuous_const)
  have hr0 : 0 < r l.v := by simpa [r] using ha
  have hc : IsCompact (l.K ∩ {p | r p = 0}) :=
    (isCompact_closedBall l.v a).of_isClosed_subset
      (hl.closed.inter (isClosed_eq hr continuous_const))
      (fun _ hp => sub_nonneg.mp (ge_of_eq hp.2))
  obtain ⟨s, hs, hs'⟩ := surgery hr hc (fun p hp => (ht p hp).1) (by
    intro p hp hr
    obtain ⟨h1, h2, h3⟩ := (h (sub_nonneg.mp hr)).1 hp
    exact ⟨h1, h2, fun he => h3 (by rintro rfl; exact hr0.ne' he)⟩)
    (hr.continuousAt.eventually (le_mem_nhds hr0)) hz
  have hm : l.Middle P M s := ⟨b, hb, fun p hp _ =>
    (hs' p hp).2.2.imp_right fun h' => ⟨(h (sub_nonneg.mp h'.1)).2, (hs' p hp).2.1⟩⟩
  refine ⟨s, hm, hs, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs' p hp
  refine ⟨h1, h2.trans (ht p hp).2.2, fun hn => ?_⟩
  rcases h3 with e|⟨hr', hu⟩
  · rw [e.eq_of_nhds]; exact lt_of_lt_of_le (by rarith) (ht p hp).2.1
  · exact (((h (sub_nonneg.mp hr')).1 hp).2.2 hn).trans_le hu

end Good

section

public lemma end_iff {P : V 4 → Prop} :
    (∀ᶠ p in l.endFilter, P p) ↔ ∀ᶠ y in tail, P (l.toLeg y) := Iff.rfl

public lemma d_late (hy : sp y ≠ 0) : DifferentiableAt ℝ late y :=
  (contDiffAt_late hy).differentiableAt one_ne_zero

variable [Static.API]

lemma Late.time (h : l.Late y) (ht : Temporal l.m y) :
    Time (l.endCone y) (late ∘ l.toEnd) (l.toLeg y) where
  smooth := by
    rw [← h.nhds, eventually_map]
    filter_upwards [h.near] with z hz
    exact ContDiffAt.comp _ (by rw [hz.inv]; exact contDiffAt_late hz.angle.ne) hz.cd_inv
  temporal := h.temporal _ (d_late h.angle.ne) ht.late

lemma make_time (hl : l.Good ∞) {L} (c : l.PolarChart ∞ L) (hL : l.Axes L)
    {P : V 4 → Prop} (hv : ∀ᶠ p in 𝓝 l.v, P p) (M : ℝ) :
    ∃ t, l.Middle P M t ∧
      (t =ᶠ[𝓝 l.v] fun p => c.Z p 0) ∧ t ∘ l.toLeg =ᶠ[tail] late ∧
      ∀ p ∈ l.K, Time (l.future p) t p ∧ t p < topTime ∧ (p ≠ l.v → 0 < t p) := by
  obtain ⟨t, ⟨b, hb, hm⟩, htip, ht⟩ := hl.tip_time c hL hv M
  let u p := topTime - late (l.toEnd p)
  have hz : Tendsto u l.endFilter (𝓝 0) := by
    simpa only [u, Function.comp_apply, sub_self] using (tail_late.comp hl.end_to).const_sub topTime
  have he : ∀ᶠ p in l.endFilter, p ∈ l.K →
      Time (l.future p).reverse u p ∧ u p ≤ topTime - t p ∧ 0 < u p := by
    rw [end_iff]
    filter_upwards [hl.late, tail_temporal hl.mass,
      tail_late.eventually (lt_mem_nhds (show 3/16 < topTime by unfold topTime; rarith))]
      with y hy hy' hlate hp
    have k := hy.time hy'
    rw [hy.cone_eq hy'.sliced (hl.eqs hp).sliced] at k
    refine ⟨k.turn, ?_⟩
    unfold u
    rw [hy.inv]
    exact ⟨sub_le_sub_left ((ht _ hp).2.1.trans hlate.le) _, by
      rw [late, sub_sub_cancel]; exact hy.angle.gap_pos⟩
  obtain ⟨R, _, hR⟩ := hl.on_K_end he
  obtain ⟨A, hA⟩ := exists_gt (max M (max R (rad (sp l.v))))
  simp only [max_lt_iff] at hA
  obtain ⟨hM, hA, hA'⟩ := hA
  let r (p : V 4) := rad (sp p) - A
  have hr : Continuous r := (continuous_rad.comp continuous_sp).sub continuous_const
  have hr0 : r l.v < 0 := sub_neg.mpr hA'
  have hc : IsCompact (l.K ∩ {p | r p = 0}) :=
    (hl.compact A).of_isClosed_subset (hl.closed.inter (isClosed_eq hr continuous_const))
      (fun _ hp => ⟨hp.1, (sub_eq_zero.mp hp.2).le⟩)
  have hu p (hp : p ∈ l.K) (h : 0 ≤ r p) :=
    hR p hp (hA.trans_le (sub_nonneg.mp h)) hp
  obtain ⟨s, hs, hs'⟩ := surgery hr hc (fun p hp => (ht p hp).1.turn)
    (fun p hp h => by
      obtain ⟨h1, h2, h3⟩ := hu p hp h
      exact ⟨h1, h2, fun _ => h3⟩)
    ((large.eventually (eventually_ge_atTop A)).mono fun _ h => sub_nonneg.mpr h) hz
  have keep p (hp : p ∈ l.K) (hr : r p < 0) : (fun q => topTime - s q) =ᶠ[𝓝 p] t := by
    filter_upwards [(hs' p hp).2.2.resolve_right fun h => hr.not_ge h.1] with q h
    rw [h, sub_sub_cancel]
  refine ⟨_, ⟨b, hb, ?_⟩, (keep _ hl.vertex.1 hr0).trans htip, ?_, fun p hp => ?_⟩
  · intro p hp h
    have e := keep p hp (sub_neg.mpr (h.trans_lt hM))
    exact (hm p hp h).imp e.trans (fun q => ⟨q.1, e.eq_of_nhds.trans_le q.2⟩)
  · filter_upwards [hl.late, end_iff.mp hs] with y hy h
    rw [Function.comp_apply, h]
    unfold u
    rw [hy.inv, sub_sub_cancel]
  · obtain ⟨h1, h2, h3⟩ := hs' p hp
    refine ⟨by simpa only [Cone.reverse_reverse] using h1.turn, ?_,
      fun hn => by rarith [h2, (ht p hp).2.2 hn]⟩
    rcases h3 with e|⟨hr, hs⟩
    · rw [e.eq_of_nhds, sub_sub_cancel]
      exact (ht p hp).2.1.trans_lt (by unfold topTime; rarith)
    · rarith [(hu p hp hr).2.2, hs]

end

/-! ### Convex gluing -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : V 4 → E → Prop}

def Fits (P : V 4 → E → Prop) (f : V 4 → E) (p : V 4) :=
  ContDiffAt ℝ ∞ f p ∧ P p (f p)

def Near (P : V 4 → E → Prop) (f : V 4 → E) (p : V 4) :=
  ∀ᶠ q in 𝓝 p, Fits P f q

lemma Near.here {f} (h : Near P f p) : Fits P f p := h.self_of_nhds

/-- Glue two local solutions to a convex relation. Auxiliary predicates
gate either source: one can force the first value by inhibiting the second. -/
lemma mix (conv : ∀ p, Convex ℝ {e | P p e}) (f g : V 4 → E) (a b : V 4 → Prop) :
    ∃ h, ∀ p, ((Near P f p ∧ ∀ᶠ q in 𝓝 p, a q) ∨
              (Near P g p ∧ ∀ᶠ q in 𝓝 p, b q)) →
        Near P h p ∧ (¬ b p → h =ᶠ[𝓝 p] f) ∧ (¬ a p → h =ᶠ[𝓝 p] g) := by
  let A := {p | Fits P f p ∧ a p}
  let B := {p | Fits P g p ∧ b p}
  obtain ⟨r, hr, hw⟩ := exists_smooth_weight A B
  let h p := r p • f p + (1-r p) • g p
  have point p (hp : A ∈ 𝓝 p ∨ B ∈ 𝓝 p) :
      Fits P h p ∧ (¬ b p → h =ᶠ[𝓝 p] f) ∧ (¬ a p → h =ᶠ[𝓝 p] g) := by
    obtain ⟨cd, ha, hb⟩ := hw p hp
    by_cases a' : A ∈ 𝓝 p
    · obtain ⟨⟨cf, pf⟩, ap⟩ := mem_of_mem_nhds a'
      rcases hb with b'|he
      · obtain ⟨⟨cg, pg⟩, bp⟩ := mem_of_mem_nhds b'
        exact ⟨⟨(cd.smul cf).add ((contDiffAt_const.sub cd).smul cg),
          conv p pf pg (hr p).1 (sub_nonneg.mpr (hr p).2) (by rarith)⟩,
          fun hn => (hn bp).elim, fun hn => (hn ap).elim⟩
      · have e : h =ᶠ[𝓝 p] f := he.mono fun q (hq : r q = 1) => by simp [h, hq]
        exact ⟨⟨cf.congr_of_eventuallyEq e, e.eq_of_nhds ▸ pf⟩, fun _ => e, fun hn => (hn ap).elim⟩
    · obtain ⟨⟨cg, pg⟩, bp⟩ := mem_of_mem_nhds (hp.resolve_left a')
      have e : h =ᶠ[𝓝 p] g :=
        (ha.resolve_left a').mono fun q (hq : r q = 0) => by simp [h, hq]
      exact ⟨⟨cg.congr_of_eventuallyEq e, e.eq_of_nhds ▸ pg⟩, fun hn => (hn bp).elim, fun _ => e⟩
  refine ⟨h, fun p hp => ?_⟩
  have hp' : A ∈ 𝓝 p ∨ B ∈ 𝓝 p := hp.imp
    (fun h => Eventually.and h.1 h.2) (fun h => Eventually.and h.1 h.2)
  refine ⟨?_, (point p hp').2⟩
  rcases hp' with ha|hb
  · filter_upwards [eventually_eventually_nhds.mpr ha] with q hq using (point q (.inl hq)).1
  · filter_upwards [eventually_eventually_nhds.mpr hb] with q hq using (point q (.inr hq)).1

lemma union_near (conv : ∀ p, Convex ℝ {e | P p e}) (f g : V 4 → E) :
    ∃ h, ∀ p, Near P f p ∨ Near P g p → Near P h p := by
  obtain ⟨h, hh⟩ := mix conv f g (fun _ => True) (fun _ => True)
  exact ⟨h, fun p hp => (hh p (hp.imp (fun h => ⟨h, eventually_true _⟩)
    (fun h => ⟨h, eventually_true _⟩))).1⟩

/-- Replace an interior prescription by an exterior one. -/
lemma splice (conv : ∀ p, Convex ℝ {e | P p e})
    (f g : V 4 → E) {A B : Set (V 4)} (hA : IsClosed A) (hB : IsClosed B) :
    ∃ h, ∀ p, ((Near P f p ∧ p ∉ B) ∨ (Near P g p ∧ p ∉ A)) →
      Near P h p ∧ (p ∈ A → h =ᶠ[𝓝 p] f) ∧ (p ∈ B → h =ᶠ[𝓝 p] g) := by
  obtain ⟨h, hh⟩ := mix conv f g (fun p => p ∉ B) (fun p => p ∉ A)
  refine ⟨h, fun p hp => ?_⟩
  obtain ⟨h, ha, hb⟩ := hh p (hp.imp
    (fun h => ⟨h.1, hB.isOpen_compl.mem_nhds h.2⟩)
    (fun h => ⟨h.1, hA.isOpen_compl.mem_nhds h.2⟩))
  exact ⟨h, fun hm => ha (not_not.mpr hm), fun hm => hb (not_not.mpr hm)⟩

lemma extend_end {S : Set E} (conv : Convex ℝ S) {e : E} (he : e ∈ S)
    {B : Set (V 4)} (hB : IsClosed B) (hv : l.v ∉ B) (hend : B ∈ l.endFilter)
    (g : V 4 → E) (hg : ∀ p ∈ B, Near (fun _ z => z ∈ S) g p) :
    ∃ f, ContDiff ℝ ∞ f ∧ (∀ p, f p ∈ S) ∧ (f =ᶠ[𝓝 l.v] fun _ => e) ∧
      f =ᶠ[l.endFilter] g := by
  obtain ⟨f, hf⟩ := splice (P := fun _ z => z ∈ S) (fun _ => conv)
    (fun _ => e) g (isClosed_singleton (X := V 4) (x := l.v)) hB
  have total p := hf p (by
    by_cases h : p ∈ B
    · exact .inr ⟨hg _ h, by rintro (rfl : p = l.v); contradiction⟩
    · exact .inl ⟨Eventually.of_forall fun _ => ⟨contDiffAt_const, he⟩, h⟩)
  refine ⟨f, contDiff_iff_contDiffAt.mpr fun p => (total p).1.here.1,
    fun p => (total p).1.here.2, (total _).2.1 rfl, ?_⟩
  filter_upwards [hend] with p hp using ((total p).2.2 hp).eq_of_nhds

end

public lemma cont_r : Continuous (fun p : V 4 => rad (sp p)) :=
  continuous_rad.comp continuous_sp

/-! ### Signed depth -/

section
variable [Static.API]

lemma make_pad (hl : l.Good ∞) :
    ∃ pad, ContDiff ℝ ∞ pad ∧ (∀ p : V 4, pad p ∈ Icc 1 6) ∧
      ∀ᶠ y in tail, l.depth (l.toLeg y) / pad (l.toLeg y) = -ratioY y := by
  obtain ⟨A, hA⟩ := exists_gt (max l.r (rad (sp l.v)))
  obtain ⟨hA, hv⟩ := max_lt_iff.mp hA
  let f p := 2 * Static.F l.m (sp p) - l.depth p
  have cd p (hp : l.r < rad (sp p)) : ContDiffAt ℝ ∞ f p :=
    (contDiffAt_const.mul ((Static.API.outerFacts (hl.outer hp)).F_smooth.cd.comp p
      contDiff_sp.contDiffAt)).sub hl.cd_depth.contDiffAt
  have val y (h : l.Late y) :
      f (l.toLeg y) = (1 + Vv y / U y) * Static.F l.m (x y) := by
    unfold f
    rw [sp_toLeg, h.depth]
    rarith
  let B := {p : V 4 | A ≤ rad (sp p)} ∩ f ⁻¹' Icc (3/2) 5
  have hB : IsClosed B := ContinuousOn.preimage_isClosed_of_isClosed
    (fun p hp => (cd p (hA.trans_le hp)).continuousAt.continuousWithinAt)
    (isClosed_le continuous_const cont_r) isClosed_Icc
  have hend : B ∈ l.endFilter := by
    change ∀ᶠ y in tail, l.toLeg y ∈ B
    filter_upwards [hl.late, end_iff.mp (large.eventually (eventually_ge_atTop A))] with y h hr
    refine ⟨hr, show f _ ∈ Icc (3/2) 5 from ?_⟩
    rw [val y h]
    obtain ⟨h1, h2⟩ := h.angle.s_range
    have hp := F_pos h.valid.outer
    have k := Static.API.outerFacts h.valid.outer
    exact ⟨by rarith [k.F_lower, h1 * hp], by rarith [k.F_upper, h2 * hp]⟩
  obtain ⟨pad, hc, hr, _, hf⟩ := extend_end (convex_Icc (1:ℝ) 6)
    (left_mem_Icc.mpr (by rarith)) hB (fun h => hv.not_ge h.1) hend f (by
      rintro p ⟨hp, ⟨h1, h2⟩⟩
      have h := hA.trans_le hp
      have k : Icc 1 6 ∈ 𝓝 (f p) :=
        Icc_mem_nhds (by rarith [h1]) (by rarith [h2])
      filter_upwards [cont_r.continuousAt.eventually (lt_mem_nhds h),
        (cd p h).continuousAt k] with q hq hq'
      exact ⟨cd q hq, hq'⟩)
  refine ⟨pad, hc, hr, ?_⟩
  filter_upwards [hl.late, end_iff.mp hf] with y h hf
  have hn := lt_of_lt_of_le zero_lt_one (hr (l.toLeg y)).1
  rw [ratioY, ← neg_div, div_eq_div_iff hn.ne' h.angle.rad_pos.ne',
    hf, val y h, h.depth]
  field_simp [h.angle.pos.ne']
  unfold Vv U
  rarith

lemma make_clock [CurvatureAPI] (hl : l.Good ∞) {P : V 4 → Prop}
    (hv : ∀ᶠ p in 𝓝 l.v, P p) (M : ℝ) : ∃ k : Clock l, l.Middle P M k.t := by
  obtain ⟨L, hL⟩ := hl.axes
  obtain ⟨c⟩ := (hl.sink (by decide) le_rfl).chart L
  obtain ⟨t, hm, hv, he, ht⟩ := make_time hl c hL hv M
  obtain ⟨pad, cd, hr, hf⟩ := make_pad hl
  exact ⟨{
    leg := hl
    L := L
    axes := hL
    polar := c
    t := t
    cd_t_K := mem_nhdsSet_iff_forall.mpr fun p hp => (ht p hp).1.smooth
    lt_K p hp := (ht p hp).2.1
    t_pos p hp := (ht p hp).2.2
    oriented p hp := (ht p hp).1.temporal
    t_tip := hv
    t_end := he
    pad := pad
    F p := l.depth p / pad p
    pad_range := hr
    cd_pad := cd
    F_eq _ := rfl
    F_end := hf
  }, hm⟩

end

namespace Clock
open Cone.Extensions
variable (k : Clock l)
public section

lemma t_vertex : k.t l.v = 0 := k.t_tip.eq_of_nhds.trans (by rw [k.polar.Z_v]; rfl)

lemma pad_pos (p : V 4) : 0 < k.pad p := zero_lt_one.trans_le (k.pad_range p).1

lemma cd_F : ContDiff ℝ ∞ k.F := by
  rw [funext k.F_eq]
  exact k.leg.cd_depth.div k.cd_pad fun q => (k.pad_pos q).ne'

lemma depth_eq (p : V 4) : l.depth p = k.F p * k.pad p :=
  (eq_div_iff (k.pad_pos p).ne').mp (k.F_eq p) |>.symm

lemma F_pos : 0 < k.F p ↔ 0 < l.depth p := by
  rw [k.F_eq, div_pos_iff_of_pos_right (k.pad_pos p)]

lemma F_nonneg : 0 ≤ k.F p ↔ 0 ≤ l.depth p := by
  rw [k.F_eq, le_div_iff₀ (k.pad_pos p), zero_mul]

lemma F_zero : k.F p = 0 ↔ l.depth p = 0 := by
  rw [k.depth_eq, mul_eq_zero, or_iff_left (k.pad_pos p).ne']

lemma F_K (hp : p ∈ l.K) : 0 ≤ k.F p :=
  k.F_nonneg.mpr (k.leg.depth_nonneg _ hp)

lemma F_face (hp : p ∈ l.face) : 0 < k.F p :=
  k.F_pos.mpr (k.leg.face_depth_pos hp)

lemma base_temporal (hz : k.F p = 0) :
    (l.future p).temporal (-grad k.F p) := by
  rw [future, Cone.reverse_temporal, neg_neg,
    ← Cone.temporal_smul_iff _ (k.pad_pos p)]
  have hd : grad l.depth p = k.pad p • grad k.F p := by
    rw [funext k.depth_eq, grad_mul (k.cd_F.differentiable (by simp) _)
      (k.cd_pad.differentiable (by simp) _), hz, zero_smul, add_zero]
  rw [← hd, l.depth_eq_zero.mp (k.F_zero.mp hz)]
  exact k.leg.temporal_base _

lemma t_top : Tendsto k.t l.endFilter (𝓝 topTime) :=
  tendsto_map'_iff.mpr (tail_late.congr' k.t_end.symm)

variable [Static.API]

lemma t_end_raw : k.t =ᶠ[l.endFilter] late ∘ l.toEnd := by
  rw [EventuallyEq, end_iff]
  filter_upwards [k.leg.late, k.t_end] with y h ht
  rw [Function.comp_apply, h.inv]; exact ht

lemma F_end_raw : k.F =ᶠ[l.endFilter] fun p => -ratioY (l.toEnd p) := by
  rw [EventuallyEq, end_iff]
  filter_upwards [k.leg.late, k.F_end] with y h ht
  rw [h.inv]; exact ht

end

variable [Static.API]

lemma regular_K (hp : p ∈ l.K) : ∀ᶠ q in 𝓝 p, k.Regular q := by
  have h := k.leg.eqs hp
  have hc : ContinuousAt l.future p :=
    (Cone.continuous_reverse.tendsto _).comp
      (h.metric.contDiffAt.continuousAt.tendsto.cone_ofSlice
        h.sliced h.metric.eventually_isSymm)
  have he : ∀ᶠ q in 𝓝 p, k.F q ≤ 0 → (l.future q).temporal (-grad k.F q) := by
    rcases (k.F_K hp).eq_or_lt with e|hpos
    · have hd := (k.cd_F.contDiffAt (x := p)).grad (k := ∞) (by decide)
      exact (hc.tendsto.eventually_temporal hd.continuousAt.neg (k.base_temporal e.symm)).mono
        fun _ h _ => h
    · filter_upwards [k.cd_F.continuous.continuousAt.eventually (lt_mem_nhds hpos)]
        with q hq using fun h => (hq.not_ge h).elim
  have hdΩ : ∀ᶠ q in 𝓝 p, l.Ω q = 0 → q ≠ l.v → fderiv ℝ l.Ω q ≠ 0 := by
    by_cases hz : l.Ω p = 0
    · filter_upwards [k.polar.isOpen.mem_nhds (k.leg.face_basin k.polar ⟨hp, hz⟩)]
        with q hq
      intro _ hn hd
      refine k.polar.Z_ne hq hn ?_
      rw [← k.polar.linear hq, X, N, grad_crit hd, smul_zero, map_zero]
    · filter_upwards [h.cdΩ.continuousAt.eventually_ne hz] with q hq using
        fun h => (hq h).elim
  have ht := k.cd_t_K.filter_mono (nhds_le_nhdsSet hp)
  have dt := ht.self_of_nhds
  have dh := dt.grad (k := ∞) (by decide)
  filter_upwards [k.leg.equations _ hp, hdΩ, ht,
    dt.continuousAt.eventually (gt_mem_nhds (k.lt_K _ hp)),
    hc.tendsto.eventually_temporal dh.continuousAt (k.oriented _ hp), he]
    with q h hd ht hlt htemp he
  exact ⟨h.reg, hd, ht, hlt, l.future q, h.sliced.good.reverse, rfl, htemp, he⟩

public lemma regular [CurvatureAPI] : ∀ᶠ p in l.core, k.Regular p := by
  refine core_iff.mpr ⟨fun _ => k.regular_K, ?_⟩
  filter_upwards [k.leg.late, tail_temporal k.leg.mass,
    end_iff.mp (k.leg.end_near k.t_end_raw),
    end_iff.mp (k.leg.end_near k.F_end_raw)] with y h ht he hf
  change k.F =ᶠ[𝓝 (l.toLeg y)] fun p => -(ratioY ∘ l.toEnd) p at hf
  change k.t =ᶠ[𝓝 (l.toLeg y)] late ∘ l.toEnd at he
  have hu := (h.time ht).congr he
  refine ⟨h.vac, fun hz _ => (h.face hz (h.vac.cd.differentiableAt (by decide))).1,
    hu.cd, ?_, l.endCone y, h.cone_good ht.sliced, h.cone_metric, hu.temporal, fun hF => ?_⟩
  · rw [he.eq_of_nhds, Function.comp_apply, h.inv, late]
    exact sub_lt_self _ h.angle.gap_pos
  · rw [hf.eq_of_nhds, Function.comp_apply, h.inv] at hF
    rw [grad_congr hf, grad_neg, neg_neg]
    exact h.temporal _ ((contDiffAt_ratioY h.angle.ne).differentiableAt one_ne_zero)
      (ht.ratio (by rarith [hF]))

end Clock

/-! ### Threading vector -/

namespace Clock
variable (k : Clock l)

lemma thread_convex (p : V 4) : Convex ℝ {w | k.Thread p w} := by
  intro u hu v hv a b ha hb hab
  change k.Thread p u at hu
  change k.Thread p v at hv
  constructor
  · rw [map_add, map_smul, map_smul, hu.dt, hv.dt, ← add_smul, hab, one_smul]
  · intro h
    rw [map_add, map_smul, map_smul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu.slope h))
      (mul_nonpos_of_nonneg_of_nonpos hb (hv.slope h))
  · intro h
    rw [map_add, map_smul, map_smul, hu.tangent h, hv.tangent h, smul_zero, smul_zero, add_zero]
  · intro h w hw
    rw [bil_add_left, bil_smul_left, bil_smul_left, hu.ruling h w hw, hv.ruling h w hw]
    simp

def normal (U : V 4 → V 4) (p : V 4) :=
  (k.t p / fderiv ℝ k.t p (U p)) • U p

lemma normal_cd (h : ContDiffAt ℝ ∞ k.t p) {U : V 4 → V 4} (cd : ContDiffAt ℝ ∞ U p)
    (hn : fderiv ℝ k.t p (U p) ≠ 0) : ContDiffAt ℝ ∞ (k.normal U) p :=
  (h.div ((h.fderiv_right (by decide)).clm_apply cd) hn).smul cd

lemma normal_dt {U : V 4 → V 4} (hn : fderiv ℝ k.t p (U p) ≠ 0) :
    fderiv ℝ k.t p (k.normal U p) = k.t p := by
  rw [normal, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]

lemma thread_N {a : ℝ} (h : l.Equations ∞ p) (hp : 0 < k.F p)
    (dt : fderiv ℝ k.t p (a • l.N p) = k.t p) : k.Thread p (a • l.N p) where
  dt := dt
  slope hf := (hp.not_ge hf).elim
  tangent hz := by rw [map_smul, h.norm, hz, mul_zero, smul_zero]
  ruling _ u hu := by
    rw [bil_smul_left, bil_comm h.metric.isSymm, N, bil_grad h.metric, hu, mul_zero]

lemma near_tip : Near k.Thread l.X l.v := by
  filter_upwards [k.polar.isOpen.mem_nhds k.polar.mem, k.t_tip.eventuallyEq_nhds,
    k.cd_F.continuous.continuousAt.eventually (lt_mem_nhds (k.F_face k.leg.vertex))]
    with p hp he hf
  refine ⟨D_cdX (k.polar.sub hp), k.thread_N (D_eqs (k.polar.sub hp)) hf ?_⟩
  change fderiv ℝ k.t p (l.X p) = _
  rw [he.fderiv_eq, he.eq_of_nhds, fderiv_apply (k.polar.dZ hp),
    ContinuousLinearMap.comp_apply, k.polar.linear hp]
  rfl

lemma near_face (hp : p ∈ l.face) (hne : p ≠ l.v) :
    Near k.Thread (k.normal l.N) p := by
  have h := k.leg.eqs hp.1
  have hcd := k.cd_t_K.filter_mono (nhds_le_nhdsSet hp.1)
  have hz : fderiv ℝ k.t p (l.N p) < 0 := by
    have hpos := k.leg.outflow p hp hne
    have ht := k.oriented p hp.1
    rw [future, Cone.reverse_temporal] at ht
    have hc := (h.sliced.causal_iff (v := l.N p)).mpr ⟨by
      unfold N; rw [bil_grad h.metric, ← N, h.norm, hp.2, mul_zero], hpos.le⟩
    have hv := ht _ hc (fun he => hpos.ne' (by rw [he]; rfl))
    rwa [neg_dotProduct, grad_dot, neg_pos] at hv
  have ct := (((hcd.self_of_nhds).fderiv_right (m := ∞) (by decide)).clm_apply
    h.cdN).continuousAt
  filter_upwards [k.leg.equations _ hp.1, hcd, ct.eventually_ne hz.ne,
    k.cd_F.continuous.continuousAt.eventually (lt_mem_nhds (k.F_face hp))]
    with q h ht hn hf
  exact ⟨k.normal_cd ht h.cdN hn, k.thread_N h hf (k.normal_dt hn)⟩

def normalT (p : V 4) := -gradUp l.g k.t p

variable [Static.API]

lemma near_bulk (hp : p ∈ l.K) (hne : l.Ω p ≠ 0) :
    Near k.Thread (k.normal k.normalT) p := by
  have h := (k.regular_K hp).self_of_nhds
  have ht := k.t_pos _ hp (by rintro rfl; exact hne k.leg.vertex.2)
  filter_upwards [k.regular_K hp, h.cd_t.continuousAt.eventually (lt_mem_nhds ht),
    h.reg.cd.continuousAt.eventually_ne hne] with q h ht hne
  obtain ⟨c, hc, hg, htime, hF⟩ := h.times
  have hv : c.time (k.normalT q) := by
    have h' := hc.temporal_iff.mp htime
    rw [hg] at h'; exact h'
  have hn := hc.temporal_dot_pos htime hv
  rw [grad_dot] at hn
  have cd := (h.reg.metric.gradUp_contDiffAt h.cd_t).neg
  refine ⟨k.normal_cd h.cd_t cd hn.ne',
    k.normal_dt hn.ne', fun hf => ?_, fun hz => (hne hz).elim, fun hz => (hne hz).elim⟩
  have hdot := hc.temporal_dot_pos (hF hf) hv
  rw [neg_dotProduct, grad_dot, neg_pos] at hdot
  rw [normal, map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht.le hn.le) hdot.le

lemma field_K :
    ∃ W, W =ᶠ[𝓝 l.v] l.X ∧ ∀ p ∈ l.K, Near k.Thread W p := by
  obtain ⟨U, hU⟩ := union_near k.thread_convex (k.normal l.N) (k.normal k.normalT)
  obtain ⟨W, hW⟩ := splice k.thread_convex l.X U
    (isClosed_singleton (x := l.v)) isClosed_empty
  have total p (hp : p ∈ l.K) := hW p (by
    by_cases hn : p = l.v
    · subst p
      exact .inl ⟨k.near_tip, notMem_empty _⟩
    refine .inr ⟨hU p ?_, hn⟩
    by_cases hz : l.Ω p = 0
    · exact .inl (k.near_face ⟨hp, hz⟩ hn)
    · exact .inr (k.near_bulk hp hz))
  exact ⟨W, (total _ k.leg.vertex.1).2.1 rfl, fun p hp => (total p hp).1⟩

variable [CurvatureAPI]

lemma fits_end :
    ∀ᶠ p in l.endFilter, Fits k.Thread (l.endW ∘ l.toEnd) p := by
  rw [end_iff]
  filter_upwards [k.leg.late, tail_near k.t_end, tail_near k.F_end,
    (core_iff.mp k.regular).2] with y h ht hf hr
  change k.t ∘ l.toLeg =ᶠ[𝓝 y] late at ht
  change k.F ∘ l.toLeg =ᶠ[𝓝 y] fun z => -ratioY z at hf
  constructor
  · refine ContDiffAt.comp _ ?_ h.cd_inv
    rw [h.inv]
    exact (((contDiffAt_late h.angle.ne).neg.div (contDiffAt_gap h.angle.ne)
      h.angle.gap_pos.ne').smul
        ((h.cd.fderiv_right (by decide)).clm_apply contDiffAt_id))
  rw [Function.comp_apply, h.inv, endW]
  have face hz := (h.face hz (hr.reg.cd.differentiableAt (by decide))).2
  constructor
  · rw [map_smul, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y (hr.cd_t.differentiableAt (by decide)) h.diff,
      ht.fderiv_eq, show k.t (l.toLeg y) = _ from ht.eq_of_nhds]
    unfold late
    rw [← grad_dot, grad_const_sub, neg_dotProduct, grad_gap_dot h.angle.ne, smul_eq_mul,
      mul_neg, div_mul_cancel₀ _ h.angle.gap_pos.ne', neg_neg]
  · intro _
    rw [map_smul, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y (k.cd_F.differentiable (by decide) _) h.diff, hf.fderiv_eq,
      ← grad_dot, grad_neg, grad_ratioY h.angle.ne, neg_dotProduct, smul_dotProduct,
      slant_dot_self, ratioY, div_mul_cancel₀ _ h.angle.rad_pos.ne', sub_self]
    simp
  · intro hz
    rw [map_smul, (face hz).1, smul_zero]
  · intro hz u hu
    rw [bil_smul_left, (face hz).2 u hu, mul_zero]

public lemma make_field : ∃ W, k.Field W := by
  obtain ⟨U, hv, hU⟩ := k.field_K
  have hend := k.leg.end_near k.fits_end
  obtain ⟨r, _, hr⟩ := k.leg.on_K_end hend
  obtain ⟨R, hR⟩ := exists_gt (max r (rad (sp l.v)))
  obtain ⟨hR, hv'⟩ := max_lt_iff.mp hR
  obtain ⟨W, hW⟩ := splice k.thread_convex U (l.endW ∘ l.toEnd)
    (isClosed_singleton (x := l.v)) (isClosed_le (continuous_const (y := R)) cont_r)
  have far {p : V 4} (hp : R ≤ rad (sp p)) : p ≠ l.v :=
    fun he => hv'.not_ge (he ▸ hp)
  have total p (hp : p ∈ l.K) := hW p (by
    by_cases h : R ≤ rad (sp p)
    · exact .inr ⟨hr p hp (hR.trans_le h), far h⟩
    · exact .inl ⟨hU p hp, h⟩)
  have enddata : ∀ᶠ p in l.endFilter, Fits k.Thread W p ∧ W p = l.endW (l.toEnd p) := by
    filter_upwards [hend, large.eventually (eventually_ge_atTop R)] with p h hp
    have hw := hW p (.inr ⟨h, far hp⟩)
    exact ⟨hw.1.here, (hw.2.2 hp).eq_of_nhds⟩
  refine ⟨W, core_iff.mpr ⟨fun p hp => (total p hp).1, end_iff.mp (enddata.mono fun _ => And.left)⟩,
    ((total _ k.leg.vertex.1).2.1 rfl).trans hv, ?_⟩
  filter_upwards [k.leg.late, end_iff.mp enddata] with y h hd
  rw [Function.comp_apply, hd.2, h.inv]

end Clock

/-! ### Tetrad hinge

Interpolate auxiliary axes. Parameter u goes from 0 to 1.

The time axis α interpolates linearly from -dτ to dT. On its kernel,
spatial axes go from -dx to dX-θ dT. In terms of the latter variable
(`back`), the former acts diagonally by a positive coefficient radially
and a negative one on transverse vectors. Thus add a θ-cross term
during interpolation to avoid degeneracy. Finally use an α-linear term
so the final spatial axes are dX. -/

def back (n : V 3) (w : V 4) := sp w - w 0 • n

def hingeTime (u : ℝ) (v w : V 4) := (1-u) * (-v 0) + u * w 0

def mixSpace (u : ℝ) (n x b : V 3) :=
  -(1-u) • x + u • b + (u * (1-u)) • (n ⨯₃ b)

def hinge (u : ℝ) (n : V 3) (J : Mat 4 4) (v : V 4) : V 4 :=
  let w := J *ᵥ v
  let t := hingeTime u v w
  tx t (mixSpace u n (sp v) (back n w) + (u * t) • n)

def hingeL (u : ℝ) (n : V 3) (J : Mat 4 4) : V 4 →ₗ[ℝ] V 4 where
  toFun := hinge u n J
  map_add' v w := by
    have t (a b) : hingeTime u (v+w) (a+b) = hingeTime u v a + hingeTime u w b := by
      simp only [hingeTime, Pi.add_apply]; rarith
    have d (a b) : back n (a+b) = back n a + back n b := by
      rw [back, sp_add, Pi.add_apply, add_smul, add_sub_add_comm]; rfl
    simp only [hinge, Matrix.mulVec_add, t, mixSpace, d, sp_add, map_add]
    rw [← tx_add]; congr 1
    simp only [smul_add, mul_add, add_smul]
    abel
  map_smul' a v := by
    have t (w) : hingeTime u (a • v) (a • w) = a * hingeTime u v w := by
      simp only [hingeTime, Pi.smul_apply, smul_eq_mul]; rarith
    have d (w) : back n (a • w) = a • back n w := by
      simp only [back, sp_smul, Pi.smul_apply, smul_eq_mul, smul_sub, mul_smul]
    simp only [hinge, Matrix.mulVec_smul, t, mixSpace, d, sp_smul, map_smul, RingHom.id_apply]
    rw [← tx_smul]; congr 1
    module

def hingeM (u : ℝ) (n : V 3) (J : Mat 4 4) : Mat 4 4 := (hingeL u n J).toMatrix'

lemma hingeM_mulVec (u n J v) : hingeM u n J *ᵥ v = hinge u n J v :=
  LinearMap.toMatrix'_mulVec (hingeL u n J) v

lemma hinge_zero (n J) : hingeM 0 n J = -1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [hingeM_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  simp [hinge, mixSpace, hingeTime, tx_neg]

lemma hinge_one (n J) : hingeM 1 n J = J := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [hingeM_mulVec]
  simp [hinge, mixSpace, hingeTime, back]
  exact tx_sp (J.col i)

lemma cd_cross {f g : V 4 → V 3} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (fun q => f q ⨯₃ g q) p := by
  let l : V 3 →ₗ[ℝ] (V 3 →L[ℝ] V 3) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct
  exact (l.toContinuousLinearMap.contDiff.contDiffAt.comp p hf).clm_apply hg

lemma cd_hinge {u : V 4 → ℝ} {n : V 4 → V 3} {J : V 4 → Mat 4 4}
    (hu : ContDiffAt ℝ ∞ u p) (hn : ContDiffAt ℝ ∞ n p) (hJ : ContDiffAt ℝ ∞ J p) :
    ContDiffAt ℝ ∞ (fun q => hingeM (u q) (n q) (J q)) p := by
  rw [contDiffAt_matrix]
  intro i j
  simp only [hingeM, LinearMap.toMatrix'_apply]
  refine (contDiffAt_apply ℝ ℝ i _).comp p (show ContDiffAt ℝ ∞
    (fun q => hinge (u q) (n q) (J q) (Pi.single j 1)) p from ?_)
  simp only [hinge, mixSpace, hingeTime, back]
  smooth_at [cd_cross]

lemma mixSpace_ker {u r t : ℝ} {n x b : V 3} (hu : u ∈ Icc 0 1)
    (hr : 0 < r) (ht : 0 < t) (hn : n ⬝ᵥ n = 1)
    (hrad : n ⬝ᵥ x = -r * (n ⬝ᵥ b)) (htrans : n ⬝ᵥ b = 0 → x = t • b)
    (hz : mixSpace u n x b = 0) : b = 0 := by
  have h : n ⬝ᵥ b = 0 := by
    have e : n ⬝ᵥ mixSpace u n x b = 0 := by rw [hz, dotProduct_zero]
    simp only [mixSpace, dotProduct_add, dotProduct_smul, hrad, dot_self_cross, smul_eq_mul] at e
    exact (mul_eq_zero.mp (show ((1-u) * r + u * 1) * (n ⬝ᵥ b) = 0 by rarith [e])).resolve_left
      (combo_pos hr zero_lt_one hu).ne'
  rw [htrans h, mixSpace] at hz
  rcases hu.1.eq_or_lt with h0|h0
  · simpa [← h0, ht.ne'] using hz
  rcases hu.2.eq_or_lt with h1|h1
  · simpa [h1] using hz
  have e := congrArg (fun v => v ⬝ᵥ (n ⨯₃ b)) hz
  simpa [add_dotProduct, smul_dotProduct, cross_dot_cross, dot_cross_self, hn, h, h0.ne',
    (sub_pos.mpr h1).ne', dotProduct_self_eq_zero] using e

lemma back_kernel {u m : ℝ} {w : V 4} (h : Valid m y) (hu : u ∈ Icc 0 1)
    (hz : mixSpace u (θ y) (fderiv ℝ x y w) (back (θ y) w) = 0) :
    w = w 0 • out y := by
  have hp := h.1
  have hr := rad_pos_iff.mpr h.2.1
  have hd := dθ h.2.1 w
  have hn := θ_unit h.2.1
  have hd' : θ y ⬝ᵥ fderiv ℝ θ y w = 0 := by
    have e := congrArg (fun v => θ y ⬝ᵥ v) hd
    simpa [dotProduct_smul, dotProduct_sub, dR, hn, hr.ne'] using e
  have e : θ y ⬝ᵥ back (θ y) w = fderiv ℝ U y w := by
    rw [back, dotProduct_sub, dotProduct_smul, hn, dU h.2.1, dR, smul_eq_mul, mul_one]
  have hb : back (θ y) w = 0 := by
    refine mixSpace_ker (r := 2 / U y ^ 2) (t := 2 / U y / rad (sp y))
      hu (by positivity) (by positivity) hn ?_ ?_ hz
    · rw [e, h.dx, dotProduct_sub, dotProduct_smul, dotProduct_smul, hd', hn]
      simp
    · intro he
      rw [e] at he
      rw [h.dx, he, mul_zero, zero_smul, sub_zero]
      rw [dU h.2.1, sub_eq_zero] at he
      rw [back, ← he, ← hd, ← mul_smul, div_mul_cancel₀ _ hr.ne']
  rw [back, sub_eq_zero] at hb
  rw [out, ← tx_smul, mul_one, ← hb, tx_sp]

def hingeAt (l : Leg) (u : ℝ) (p : V 4) :=
  hingeM u (θ (l.toEnd p)) (jacmat l.toEnd p)

namespace Late
open scoped TangentTactic

variable [Static.API] (h : l.Late y)
include h

public lemma d_inverse (v : V 4) :
    fderiv ℝ l.toLeg y (fderiv ℝ l.toEnd (l.toLeg y) v) = v := by
  rw [← jacmat_mulVec, ← jacmat_mulVec, Matrix.mulVec_mulVec, h.jac_inv,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det), Matrix.one_mulVec]

public lemma d_sp (w : V 4) : sp (fderiv ℝ l.toLeg y w) = fderiv ℝ x y w := by
  rw [← show (fun z => sp (l.toLeg z)) = x from funext (sp_toLeg l)]
  symm
  tangent_deriv
  · rfl
  · exact h.diff

lemma det_hinge {u} (hu : u ∈ Icc 0 1) :
    (hingeAt l u (l.toLeg y)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [hingeAt, h.inv, hingeM_mulVec, hinge, jacmat_mulVec] at e
  let w := fderiv ℝ l.toEnd (l.toLeg y) v
  have ht : hingeTime u v w = 0 := congrFun e 0
  have hnv : fderiv ℝ l.toLeg y w = v := h.d_inverse v
  have hs := congrArg sp e
  rw [sp_tx, ht, mul_zero, zero_smul, add_zero, sp_zero,
    show sp v = fderiv ℝ x y w from (congrArg sp hnv).symm.trans (h.d_sp w)] at hs
  have bw : w = w 0 • out y := back_kernel h.valid hu hs
  have eq : v = w 0 • fderiv ℝ l.toLeg y (out y) :=
    hnv.symm.trans ((congrArg (fderiv ℝ l.toLeg y) bw).trans (map_smul ..))
  rw [hingeTime, eq, Pi.smul_apply, smul_eq_mul] at ht
  have hp := combo_pos (neg_pos.mpr h.jac_out_neg) zero_lt_one hu
  have hz : w 0 = 0 := (mul_eq_zero.mp (show
    ((1-u) * (-(fderiv ℝ l.toLeg y (out y) 0)) + u * 1) * w 0 = 0 by rarith [ht])).resolve_left hp.ne'
  exact hv (by rw [eq, hz, zero_smul])

lemma row_temporal (hs : Sliced (G l.m y)) :
    (l.endCone y).temporal (jacmat l.toEnd (l.toLeg y) 0) := by
  simpa only [Function.comp_def, grad_row h.diff_inv] using
    h.temporal (fun q => q 0) (differentiableAt_apply ..)
      (by rw [grad_proj]; exact hs.temporal)

lemma temporal_hinge {u} (hu : u ∈ Icc 0 1) (hs : Sliced (G l.m y))
    (hr : Sliced (l.g (l.toLeg y))) :
    (l.future (l.toLeg y)).temporal (hingeAt l u (l.toLeg y) 0) := by
  have t : (l.future (l.toLeg y)).temporal (jacmat l.toEnd (l.toLeg y) 0) := by
    rw [future, ← h.cone_eq hs hr]
    exact h.row_temporal hs
  have t' : (l.future (l.toLeg y)).temporal (-Pi.single 0 1) := by
    rw [future, Cone.reverse_temporal, neg_neg]
    exact hr.temporal
  intro v hv hn
  have tv := t' v hv hn
  rw [neg_dotProduct, single_dotProduct, one_mul] at tv
  change 0 < (hingeAt l u (l.toLeg y) *ᵥ v) 0
  rw [hingeAt, hingeM_mulVec]
  exact combo_pos tv (t v hv hn) hu

lemma cd_hingeAt {u : V 4 → ℝ} (hu : ContDiffAt ℝ ∞ u (l.toLeg y)) :
    ContDiffAt ℝ ∞ (fun p => hingeAt l (u p) p) (l.toLeg y) :=
  cd_hinge hu
    ((show ContDiffAt ℝ ∞ θ (l.toEnd (l.toLeg y)) by rw [h.inv]; exact h.valid.cd_θ).comp _ h.cd_inv)
    (h.cd_inv.jacmat (by decide))

end Late

lemma det_inv {A : Mat 4 4} (h : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  simpa [Matrix.det_nonsing_inv] using h

lemma sliced_axes {c : Cone 4} (hc : c.Good) {A : Mat 4 4}
    (hd : A.det ≠ 0) (ht : c.temporal (A 0)) :
    Sliced (pull c.g A⁻¹) := by
  have he : Aᵀ *ᵥ Pi.single 0 1 = A 0 := by simp; rfl
  apply (hc.pull (det_inv hd)).sliced
  have t := (c.pull_temporal (det_inv hd)).mpr ht
  rwa [← he, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.transpose_one, Matrix.one_mulVec] at t

structure Seed (l : Leg) (S : V 4 → Mat 4 4) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ S p
  det : (S p).det ≠ 0
  temporal : ∃ c : Cone 4, c.Good ∧ c.g = l.g p ∧ c.temporal (S p 0)

lemma seed_inner {S : V 4 → Mat 4 4} (e : S =ᶠ[𝓝 p] fun _ => -1)
    (h : Sliced (l.g p)) : Seed l S p where
  cd := contDiffAt_const.congr_of_eventuallyEq e
  det := by rw [e.eq_of_nhds, Matrix.det_neg]; simp
  temporal := by
    refine ⟨l.future p, h.good.reverse, rfl, ?_⟩
    have he : (-1 : Mat 4 4) 0 = -Pi.single 0 1 := by
      funext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e.eq_of_nhds, he, future, Cone.reverse_temporal, neg_neg]
    exact h.temporal

lemma make_seed [Static.API] (hl : l.Good ∞) :
    ∃ S, (∀ᶠ p in l.core, Seed l S p) ∧ S =ᶠ[l.endFilter] jacmat l.toEnd := by
  have he : ∀ᶠ p in l.endFilter,
      ∃ y, l.toLeg y = p ∧ l.Late y ∧ Sliced (G l.m y) := by
    rw [end_iff]
    filter_upwards [hl.late, tail_temporal hl.mass] with y h ht
    exact ⟨y, rfl, h, ht.sliced⟩
  obtain ⟨r, _, hr⟩ := hl.on_K_end (hl.end_near he)
  obtain ⟨f, hf, _, hu, h0, h1⟩ := Reset.cutoff (show r+1 < r+2 by rarith)
  let u (p : V 4) := f (rad (sp p))
  have cd y (h : l.Late y) : ContDiffAt ℝ ∞ u (l.toLeg y) :=
    hf.contDiffAt.comp _ (contDiffAt_rad_sp (by
      rw [sp_toLeg]; exact rad_pos_iff.mp h.valid.outer.rad_pos))
  let S p := hingeAt l (u p) p
  have hend : S =ᶠ[l.endFilter] jacmat l.toEnd := by
    filter_upwards [large.eventually (eventually_ge_atTop (r+2))] with p hp
    simp only [S, u, h1 _ hp, hingeAt, hinge_one]
  refine ⟨S, core_iff.mpr ⟨fun p hp => ?_, ?_⟩, hend⟩
  · by_cases h : r < rad (sp p)
    · filter_upwards [hr p hp h, hl.equations p hp]
      rintro _ ⟨y, rfl, hy, hs⟩ heq
      have hyu : u (l.toLeg y) ∈ Icc 0 1 := hu _
      exact ⟨hy.cd_hingeAt (cd _ hy), hy.det_hinge hyu, l.future _, heq.sliced.good.reverse,
        rfl, hy.temporal_hinge hyu hs heq.sliced⟩
    · have hlt := (not_lt.mp h).trans_lt (show r < r+1 by rarith)
      have e : S =ᶠ[𝓝 p] fun _ => -1 := by
        filter_upwards [cont_r.continuousAt.eventually (gt_mem_nhds hlt)] with q hq
        simp only [S, u, h0 _ hq.le, hingeAt, hinge_zero]
      filter_upwards [e.eventuallyEq_nhds, hl.equations p hp] with q eq hq
      exact seed_inner eq hq.sliced
  · filter_upwards [hl.late, tail_temporal hl.mass, end_iff.mp hend] with y h ht he
    refine ⟨h.cd_hingeAt (cd _ h), h.det_hinge (hu _), l.endCone y, h.cone_good ht.sliced,
      h.cone_metric, ?_⟩
    rw [he]; exact h.row_temporal ht.sliced

lemma make_scale (hl : l.Good ∞) :
    ∃ a, ContDiff ℝ ∞ a ∧ (∀ p : V 4, 0 < a p) ∧ (a =ᶠ[𝓝 l.v] fun _ => 1) ∧
      a =ᶠ[l.endFilter] l.endFactor := by
  obtain ⟨r, hr⟩ := exists_gt (rad (sp l.v))
  refine extend_end (convex_Ioi (0 : ℝ)) (show (0:ℝ)<1 from zero_lt_one) (B := {p | r ≤ rad (sp p)})
    (isClosed_le continuous_const cont_r) hr.not_ge
    (large.eventually (eventually_ge_atTop r)) _ (fun p hp => ?_)
  have h := ((rad_nonneg _).trans_lt hr).trans_le hp
  filter_upwards [cont_r.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact ⟨((contDiffAt_rad_sp (rad_pos_iff.mp hq)).inv hq.ne').div_const _,
    div_pos (inv_pos.mpr hq) hl.R_pos⟩

lemma make_dress [Static.API] (hl : l.Good ∞)
    (hvac : ∀ᶠ p in l.core, RegVac l.g l.Ω p) : ∃ a b, Dressing l a b := by
  obtain ⟨S, hs, hse⟩ := make_seed hl
  obtain ⟨a, cd, ha, hv, he⟩ := make_scale hl
  let g p := a p ^ 2 • l.g p
  let m p := pull (g p) (S p)⁻¹
  let b p := sliceCoframe (m p) * S p
  have hsli : ∀ᶠ p in l.core, Sliced (m p) := by
    filter_upwards [hs] with p hp
    obtain ⟨c, hc, hg, ht⟩ := hp.temporal
    unfold m g
    rw [smul_pull, ← hg]
    exact (sliced_axes hc hp.det ht).smul (pow_pos (ha _) _)
  have hpull : ∀ᶠ p in l.core, pull (eta 4) (b p) = g p := by
    filter_upwards [hs, hsli] with p hp h
    unfold b
    rw [pull_mul, h.sliceCoframe_pull]
    exact pull_inv_pull _ hp.det
  refine ⟨a, b, ha, cd, hv, he, ?_, ?_⟩
  · filter_upwards [hl.late, end_iff.mp hse, end_iff.mp he] with y h hse he
    have hm : m (l.toLeg y) = G l.m y := by
      unfold m g
      rw [hse, h.jac_inv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
        smul_pull, he, h.g_eq]
      rfl
    unfold b
    rw [hm, hse, h.jac_inv, mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det), mul_one]
  · filter_upwards [hs, hsli, hvac, hl.core_near hpull] with p hp h vac e
    refine ⟨?_, ?_, e⟩
    · have cm : ContDiffAt ℝ ∞ m p :=
        ((cd.contDiffAt.pow 2).smul vac.metric.contDiffAt).pull (hp.cd.matrix_inv hp.det)
      exact (h.contDiffAt_sliceCoframe.comp _ cm).matrix_mul hp.cd
    · unfold b
      rw [Matrix.det_mul]
      exact mul_ne_zero h.det_sliceCoframe_pos.ne' hp.det

public theorem Good.skeleton [Static.API] [CurvatureAPI] (hl : l.Good ∞)
    {P : V 4 → Prop} (hv : ∀ᶠ p in 𝓝 l.v, P p) (M : ℝ) :
    ∃ k : Skeleton l, l.Middle P M k.t := by
  obtain ⟨k, hm⟩ := make_clock hl hv M
  obtain ⟨W, hw⟩ := k.make_field
  obtain ⟨a, b, h⟩ := make_dress hl (k.regular.mono fun _ h => h.reg)
  exact ⟨⟨k, W, a, b, k.regular, hw, h⟩, hm⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
