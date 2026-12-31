module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Move
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Billing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Accumulation estimates

On internal closed intervals in the nonstandard setting, we cancel
oscillations by cumulative smallness (small primitive). We show how
this propagates through multiplication and Gronwall. Our criterion
for cumulative smallness uses short-step averages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.Grow

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-! ## Internal paths on a closed interval -/

section Leg

/-- A leg, i.e. an interval with a start and an end, internal. -/
structure Leg where
  a : Hy ℝ
  b : Hy ℝ

abbrev Leg.dom (I : Leg) : Hy (Set ℝ) := uIcc I.a I.b

/-- Signed length. -/
abbrev Leg.len (I : Leg) : Hy ℝ := I.b - I.a

def Leg.Has (I : Leg) (t : Hy ℝ) : Prop := Ev (t ∈ I.dom)
def Leg.Sub (I J : Leg) : Prop := Ev (I.dom ⊆ J.dom)

variable {I J : Leg} {s t : Hy ℝ}

namespace Leg

lemma Has.ev (ht : I.Has t) : Ev (t ∈ I.dom) := ht

lemma Sub.ev (hs : I.Sub J) : Ev (I.dom ⊆ J.dom) := hs

lemma left (I : Leg) : I.Has I.a := Ev.of_forall left_mem_uIcc

lemma right (I : Leg) : I.Has I.b := Ev.of_forall right_mem_uIcc

lemma part (hs : I.Has s) (ht : I.Has t) : (mk s t).Sub I :=
  (hs.ev.and ht.ev).mono fun hh => uIcc_subset_uIcc hh.1 hh.2

lemma Sub.has (h : I.Sub J) (ht : I.Has t) : J.Has t :=
  (h.ev.and ht.ev).mono fun hh => hh.1 hh.2

lemma Sub.len (h : I.Sub J) : I.len ≲ J.len :=
  .of_abs_le (h.ev.mono fun hs => abs_sub_le_of_uIcc_subset_uIcc hs)

lemma Has.gap (ht : I.Has t) (hs : I.Has s) : t - s ≲ I.len :=
  (part hs ht).len

lemma every {p : Hy (ℝ → Prop)} (h : ∀ t : Hy ℝ, I.Has t → Ev (p t)) :
    Ev (∀ t ∈ I.dom, p t) :=
  ev_forall.mpr fun t => ev_imp.mpr (h t)

end Leg

section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- Continuity along a leg, internally. -/
def Over (I : Leg) (f : Hy (ℝ → E)) : Prop := Ev (ContinuousOn f I.dom)

namespace Over
variable {f g : Hy (ℝ → E)} {k : Hy (ℝ → F)}

lemma ev (h : Over I f) : Ev (ContinuousOn f I.dom) := h

lemma mono (h : Over I f) (hs : J.Sub I) : Over J f :=
  (h.ev.and hs.ev).mono fun hh => hh.1.mono hh.2

lemma const (x : Hy E) : Over I (fun _ => x) := Ev.of_forall continuousOn_const

lemma map (h : Over I f) {p : Hy (E → F)}
    (hp : ∀ t : Hy ℝ, I.Has t → Ev (ContinuousAt p (f t))) :
    Over I (fun t => p (f t)) :=
  (h.ev.and (Leg.every (p := fun t => ContinuousAt p (f t)) hp)).mono
    fun hh _ ht => (hh.2 _ ht).comp_continuousWithinAt (hh.1 _ ht)

lemma prod (h : Over I f) (g : Over I k) : Over I (fun t => (f t, k t)) :=
  (h.ev.and g.ev).mono fun hh => hh.1.prodMk hh.2

lemma eq (h : Over I f) (e : ∀ t : Hy ℝ, I.Has t → Ev (f t = g t)) : Over I g :=
  (h.ev.and (Leg.every (p := fun t => f t = g t) e)).mono
    fun hh => hh.1.congr (fun t ht => (hh.2 t ht).symm)

lemma add [Add E] [ContinuousAdd E] (h : Over I f) (j : Over I g) :
    Over I (fun t => f t + g t) :=
  (h.ev.and j.ev).mono fun hh => hh.1.add hh.2

lemma sub [Sub E] [ContinuousSub E] (h : Over I f) (j : Over I g) :
    Over I (fun t => f t - g t) :=
  (h.ev.and j.ev).mono fun hh => hh.1.sub hh.2

lemma mul [Mul E] [ContinuousMul E] (h : Over I f) (j : Over I g) :
    Over I (fun t => f t * g t) :=
  (h.ev.and j.ev).mono fun hh => hh.1.mul hh.2

lemma neg [Neg E] [ContinuousNeg E] (h : Over I f) : Over I (fun t => -f t) :=
  h.ev.mono fun h => h.neg

end Over
end

variable {E F G' : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G']
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G']

lemma Rate.integral [CompleteSpace E] {a b} {p v : ℝ → E}
    (h : Rate (uIcc a b) p v) (hv : ContinuousOn v (uIcc a b)) :
    ∫ t in a..b, v t = p b - p a := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right h.cont ?_ hv.intervalIntegrable
  intro t ht
  have m := Icc_mem_nhds ht.1 ht.2
  exact ((h t (mem_of_mem_nhds m)).hasDerivAt m).hasDerivWithinAt

/-- Derivative relation along a leg, internally. -/
def Trend (I : Leg) (p v : Hy (ℝ → E)) : Prop := Ev (Rate I.dom p v)

variable {p q v w : Hy (ℝ → E)} {r u : Hy (ℝ → F)}

namespace Trend

lemma ev (h : Trend I p v) : Ev (Rate I.dom p v) := h

lemma cont (h : Trend I p v) : Over I p := h.ev.mono fun h => h.cont

lemma mono (h : Trend I p v) (hs : J.Sub I) : Trend J p v :=
  (h.ev.and hs.ev).mono fun hh => hh.1.mono hh.2

lemma eq (h : Trend I p v) (e : ∀ t : Hy ℝ, I.Has t → Ev (v t = w t)) :
    Trend I p w :=
  (h.ev.and (Leg.every (p := fun t => v t = w t) e)).mono fun hh => hh.1.eq hh.2

lemma add (h : Trend I p v) (g : Trend I q w) :
    Trend I (fun t => p t + q t) (fun t => v t + w t) :=
  (h.ev.and g.ev).mono fun hh => hh.1.add hh.2

lemma sub (h : Trend I p v) (g : Trend I q w) :
    Trend I (fun t => p t - q t) (fun t => v t - w t) :=
  (h.ev.and g.ev).mono fun hh => hh.1.sub hh.2

lemma prod (h : Trend I p v) (g : Trend I r u) :
    Trend I (fun t => (p t, r t)) (fun t => (v t, u t)) :=
  (h.ev.and g.ev).mono fun hh => hh.1.prod hh.2

lemma neg (h : Trend I p v) : Trend I (fun t => -p t) (fun t => -v t) :=
  h.ev.mono fun h => h.neg

lemma line (x : Hy E) : Trend I (fun t => t • x) (fun _ => x) :=
  Ev.of_forall (Rate.line x)

lemma map (h : Trend I p v) {f : Hy (E → F)} {L : Hy (ℝ → E →L[ℝ] F)}
    (hf : ∀ t : Hy ℝ, I.Has t → Ev (HasFDerivAt f (L t) (p t))) :
    Trend I (fun t => f (p t)) (fun t => L t (v t)) :=
  (h.ev.and (Leg.every (p := fun t => HasFDerivAt f (L t) (p t)) hf)).mono fun hh => hh.1.map hh.2

lemma clm (h : Trend I p v) (L : Hy (E →L[ℝ] F)) :
    Trend I (fun t => L (p t)) (fun t => L (v t)) :=
  h.ev.mono fun h => h.clm _

lemma bi (h : Trend I p v) (g : Trend I r u) (L : Hy (E →L[ℝ] F →L[ℝ] G')) :
    Trend I (fun t => L (p t) (r t)) (fun t => L (v t) (r t) + L (p t) (u t)) :=
  (h.ev.and g.ev).mono fun hh => hh.1.bi hh.2 _

lemma sub_const (h : Trend I p v) (x : Hy E) : Trend I (fun t => p t - x) v :=
  h.ev.mono fun h => h.sub_const _

lemma speed (h : Trend I p v) (ht : I.Has t) (hs : I.Has s) :
    ∃ t' : Hy ℝ, I.Has t' ∧ ‖p t - p s‖ ≲ (t-s) * ‖v t'‖ := by
  obtain ⟨t', hh⟩ := ev_exists.mp
    (((h.ev.and ht.ev).and hs.ev).mono fun hh =>
      hh.1.1.witness (convex_uIcc ..) hh.2 hh.1.2)
  exact ⟨_, hh.left, by vgrow [hh.right]⟩

lemma gap (h : Trend I p v) (ht : I.Has t) (hs : I.Has s) :
    ∃ t' : Hy ℝ, I.Has t' ∧ ‖p t - p s‖ ≲ I.len * ‖v t'‖ := by
  obtain ⟨t', ht', w⟩ := h.speed ht hs
  exact ⟨_, ht', w.trans ((ht.gap hs).mul .rfl)⟩

variable {B : Budget} {T : Hy ℝ}

lemma strict (h : Trend I p v)
    (hv : ∀ u : Hy ℝ, I.Has u → I.len * ‖v u‖ ≺[B] T)
    (ht : I.Has t) (hs : I.Has s) : ‖p t - p s‖ ≺[B] T := by
  obtain ⟨u, hu, w⟩ := h.gap ht hs
  exact (B.of_bound w).trans_strict (hv u hu)

lemma bound (h : Trend I p v)
    (hv : ∀ u : Hy ℝ, I.Has u → I.len * ‖v u‖ ≲[B] T)
    (ht : I.Has t) (hs : I.Has s) : ‖p t - p s‖ ≲[B] T := by
  obtain ⟨u, hu, w⟩ := h.gap ht hs
  exact (B.of_bound w).trans (hv u hu)

lemma integral [CompleteSpace E] (h : Trend I p v) (hv : Over I v) :
    Ev (∫ t in I.a..I.b, v t = p I.b - p I.a) :=
  (h.ev.and hv.ev).mono fun hh => hh.1.integral hh.2

end Trend

private lemma primitive_exists [CompleteSpace E] {a b} {f : ℝ → E}
    (h : ContinuousOn f (uIcc a b)) : ∃ p, Rate (uIcc a b) p f := by
  have le := (min_le_left a b).trans (le_max_left a b)
  let g := (uIcc a b).domRestrict f ∘ projIcc _ _ le
  have c : Continuous g := h.domRestrict.comp continuous_projIcc
  refine ⟨fun t => ∫ x in a..t, g x, fun t ht => ?_⟩
  apply HasDerivAt.hasDerivWithinAt
  have e : g t = f t := by
    unfold g
    erw [Function.comp_apply, projIcc_of_mem le ht]
    rfl
  rw [← e]
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt

lemma Over.primitive [CompleteSpace E] (h : Over I v) :
    ∃ p : Hy (ℝ → E), Trend I p v := by
  obtain ⟨p, hp⟩ := ev_exists.mp (h.ev.mono fun h => primitive_exists h)
  exact ⟨_, hp⟩

omit [NormedSpace ℝ E] in
lemma Over.max (h : Over I v) :
    ∃ t : Hy ℝ, I.Has t ∧ Ev (∀ s ∈ I.dom, ‖v s‖ ≤ ‖v t‖) := by
  obtain ⟨t, ht⟩ := ev_exists.mp (h.ev.mono fun c =>
    isCompact_uIcc.exists_isMaxOn nonempty_uIcc c.norm)
  exact ⟨_, ht.left, ht.right.mono fun m _ hs => m hs⟩

/-! ### Weak cancellation

A velocity is cumulatively small if it admits a uniformly small
primitive. Think of fast oscillations. Such terms stay small after
multiplication by slow factors.
-/

/-- Slow factor of size `R`; both value and unit-interval-scaled
derivative are bounded by `R` in budget `B`. -/
structure Slow (I : Leg) (B : Budget) (R : Hy ℝ) (p : Hy (ℝ → E)) : Prop where
  val {t : Hy ℝ} : I.Has t → ‖p t‖ ≲[B] R
  velocity : ∃ v : Hy (ℝ → E), Trend I p v ∧
    ∀ t : Hy ℝ, I.Has t → I.len * ‖v t‖ ≲[B] R

/-- Cumulatively small at scale `T` in budget `B`: small primitive. -/
structure Cumul (I : Leg) (B : Budget) (T : Hy ℝ) (v : Hy (ℝ → E)) : Prop where
  cont : Over I v
  primitive : ∃ p : Hy (ℝ → E), Trend I p v ∧
    ∀ t : Hy ℝ, I.Has t → ‖p t‖ ≺[B] T

variable {B : Budget} {T R : Hy ℝ}

omit [NormedSpace ℝ E] in
lemma strict_of_ev {x y : Hy E} (e : Ev (x = y)) (h : ‖y‖ ≺[B] T) : ‖x‖ ≺[B] T :=
  (Budget.Bound.norm_ev_eq e).trans_strict h

omit [NormedSpace ℝ E] in
lemma strict_sub {x y : Hy E} (h : ‖x‖ ≺[B] T) (g : ‖y‖ ≺[B] T) : ‖x - y‖ ≺[B] T := by
  simp only [sub_eq_add_neg]
  exact h.norm_add (by simpa using g)

lemma Slow.cont (h : Slow I B R p) : Over I p :=
  (Classical.choose_spec h.velocity).1.cont

namespace Cumul

lemma nz (h : Cumul I B T v) : Ev (T ≠ 0) :=
  ((Classical.choose_spec h.primitive).2 _ I.left).nz

lemma of_point [CompleteSpace E] (hc : Over I v)
    (hv : ∀ t : Hy ℝ, I.Has t → I.len * ‖v t‖ ≺[B] T) :
    Cumul I B T v := by
  obtain ⟨p, hp⟩ := hc.primitive
  exact ⟨hc, _, hp.sub_const (p I.a), fun t ht => hp.strict hv ht I.left⟩

lemma mono (h : Cumul I B T v) (hs : J.Sub I) : Cumul J B T v := by
  obtain ⟨p, hp, b⟩ := h.primitive
  exact ⟨h.cont.mono hs, _, hp.mono hs, fun _ ht => b _ (hs.has ht)⟩

lemma weaken (h : Cumul I B T v) (le : T ≲[B] R) : Cumul I B R v := by
  obtain ⟨p, hp, b⟩ := h.primitive
  exact ⟨h.cont, _, hp, fun t ht => (b t ht).trans_bound le⟩

lemma base (h : Cumul I B T v) : Cumul I Budget.base T v := by
  obtain ⟨p, hp, b⟩ := h.primitive
  exact ⟨h.cont, _, hp, fun t ht => (b t ht).antitone B.base_le⟩

lemma eq (h : Cumul I B T v) (e : ∀ t : Hy ℝ, I.Has t → Ev (v t = w t)) :
    Cumul I B T w := by
  obtain ⟨p, hp, b⟩ := h.primitive
  exact ⟨h.cont.eq e, _, hp.eq e, b⟩

lemma integral [CompleteSpace E] (h : Cumul I B T v) :
    ‖∫ t in I.a..I.b, v t‖ ≺[B] T := by
  obtain ⟨p, hp, b⟩ := h.primitive
  exact strict_of_ev (hp.integral h.cont) (strict_sub (b _ I.right) (b _ I.left))

lemma small [CompleteSpace E] (h : Cumul I B T v) (hp : Trend I p v)
    (ha : ‖p I.a‖ ≺[B] T) (ht : I.Has t) : ‖p t‖ ≺[B] T := by
  have sub := Leg.part I.left ht
  have g := h.mono sub
  have e : ‖p t - p I.a‖ ≺[B] T :=
    strict_of_ev (((hp.mono sub).integral g.cont).mono fun e => e.symm) g.integral
  simpa only [sub_add_cancel] using e.norm_add ha

lemma add (h : Cumul I B T v) (g : Cumul I B T w) :
    Cumul I B T (fun t => v t + w t) := by
  obtain ⟨p, hp, b⟩ := h.primitive
  obtain ⟨q, hq, c⟩ := g.primitive
  exact ⟨h.cont.add g.cont, _, hp.add hq, fun t ht => (b t ht).norm_add (c t ht)⟩

lemma neg (h : Cumul I B T v) : Cumul I B T (fun t => -v t) := by
  obtain ⟨p, hp, b⟩ := h.primitive
  exact ⟨h.cont.neg, _, hp.neg, fun t ht => by simpa using b t ht⟩

lemma sub (h : Cumul I B T v) (g : Cumul I B T w) :
    Cumul I B T (fun t => v t - w t) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma prod (h : Cumul I B T v) (g : Cumul I B T u) :
    Cumul I B T (fun t => (v t, u t)) := by
  obtain ⟨p, hp, b⟩ := h.primitive
  obtain ⟨q, hq, c⟩ := g.primitive
  exact ⟨h.cont.prod g.cont, _, hp.prod hq, fun t ht => by vgrow [b t ht, c t ht]⟩

lemma clm (h : Cumul I B T v) (L : E →L[ℝ] F) :
    Cumul I B T (fun t => L (v t)) := by
  obtain ⟨p, hp, b⟩ := h.primitive
  have co : Over I (fun t => L (v t)) :=
    h.cont.ev.mono fun c => L.continuous.comp_continuousOn c
  refine ⟨co, _, hp.clm L, fun t ht => ?_⟩
  vgrow [b t ht]

/-- Integration by parts: multiply by a slow factor. -/
lemma bi [CompleteSpace G'] (h : Cumul I B T v) (g : Slow I B R r)
    (L : E →L[ℝ] F →L[ℝ] G') (nz : Ev (R ≠ 0)) :
    Cumul I B (T * R) (fun t => L (v t) (r t)) := by
  obtain ⟨p, hp, b⟩ := h.primitive
  obtain ⟨u, hr, c⟩ := g.velocity
  have co : Over I (fun t => L (v t) (r t)) :=
    (h.cont.ev.and g.cont.ev).mono fun hh =>
      (L.continuous.comp_continuousOn hh.1).clm_apply hh.2
  obtain ⟨q, hq⟩ := co.primitive
  let k : Hy (ℝ → G') := fun t => q t - L (p t) (r t)
  have hk : Trend I k (fun t => -L (p t) (u t)) := by
    simpa [k] using hq.sub (hp.bi hr L)
  refine ⟨co, _, hq.sub_const (k I.a), fun t ht => ?_⟩
  have e : Ev (q t - k I.a = L (p t) (r t) + (k t - k I.a)) :=
    .of_forall (by intro i; rw [← add_sub_assoc]; simp [k])
  apply strict_of_ev e
  apply Budget.StrictBound.norm_add
  · vgrow [b t ht, g.val ht, nz]
  · exact hk.strict (fun s hs => by vgrow [b s hs, c s hs, nz]) ht I.left

lemma bi_one [CompleteSpace G'] (h : Cumul I B T v) (g : Slow I B 1 r)
    (L : E →L[ℝ] F →L[ℝ] G') :
    Cumul I B T (fun t => L (v t) (r t)) := by
  simpa only [mul_one] using h.bi g L (.of_forall one_ne_zero)

lemma mul_by [CompleteSpace E] (h : Cumul I B T v)
    {l : Hy (ℝ → ℝ)} (g : Slow I B 1 l) :
    Cumul I B T (fun t => (l t) • v t) :=
  h.bi_one g (ContinuousLinearMap.lsmul ℝ ℝ).flip

end Cumul

end Leg

/-! ## Accumulation from short steps and Gronwall comparison -/

section March
open SmoothBranching

/-- Parametrize the edge. -/
def edge (x d t : ℝ) : ℝ := t * d + x

@[simp] lemma edge_zero (x d : ℝ) : edge x d 0 = x := by simp [edge]
@[simp] lemma edge_one (x d : ℝ) : edge x d 1 = x + d := by simp [edge, add_comm]

lemma edge_rate (x d : ℝ) : Rate band (edge x d) (fun _ => d) :=
  (Rate.line d).add_const x

lemma edge_maps {a b x d : ℝ} (hl : x ∈ uIcc a b) (hr : x + d ∈ uIcc a b) :
    MapsTo (edge x d) band (uIcc a b) := by
  intro t ht
  have := (convex_uIcc (𝕜 := ℝ) _ _).add_smul_sub_mem hl hr ht
  rwa [add_sub_cancel_left, add_comm] at this

/-- Edge from x to x+d inside I. -/
structure Edge (I : Leg) (x d : Hy ℝ) : Prop where
  left : I.Has x
  right : I.Has (x+d)

variable {I : Leg} {x d t : Hy ℝ}

lemma Edge.maps (e : Edge I x d) : Ev (MapsTo (edge x d) band I.dom) :=
  (e.left.ev.and e.right.ev).mono fun hh => edge_maps hh.1 hh.2

lemma Edge.has (e : Edge I x d) (ht : Ev (t ∈ band)) :
    I.Has (edge x d t) :=
  (e.maps.and ht).mono fun hh => hh.1 hh.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma Rate.edge_avg {a b x d : ℝ} {p v : ℝ → E} (h : Rate (uIcc a b) p v)
    (hc : ContinuousOn v (uIcc a b)) (hl : x ∈ uIcc a b) (hr : x+d ∈ uIcc a b) :
    d • avg (v ∘ edge x d) = p (x+d) - p x := by
  have m := edge_maps hl hr
  have hd := edge_rate x d
  have hh := h.comp hd m
  have cc : ContinuousOn (fun t => d • v (edge x d t)) band :=
    continuousOn_const.smul (hc.comp hd.cont m)
  have e : band = uIcc 0 1 := (uIcc_of_le zero_le_one).symm
  rw [e] at hh cc
  simpa only [intervalIntegral.integral_smul, edge_one, edge_zero, avg,
    Function.comp_def] using hh.integral cc

private lemma toward (a t d : ℝ) (h : d ≤ |t-a|) (nn : 0 ≤ d) :
    ∃ s ∈ uIcc a t, |s-t| = d ∧ |t-a| - |s-a| = d := by
  rcases le_total a t with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at h ⊢
    refine ⟨t-d, mem_uIcc_of_le (by linarith) (by linarith), ?_, ?_⟩
    · simp [abs_of_nonneg nn]
    · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr le)] at h ⊢
    rw [uIcc_comm]
    refine ⟨t+d, mem_uIcc_of_le (by linarith) (by linarith), ?_, ?_⟩
    · simp [abs_of_nonneg nn]
    · rw [abs_of_nonpos (by linarith)]; ring

/-- Accumulated increment is paid for either by a single step
slope, or by a single step worth of velocity. -/
private lemma payment {a b d : ℝ} {p v : ℝ → E} (h : Rate (uIcc a b) p v)
    (hc : ContinuousOn v (uIcc a b)) (hd : d ≠ 0) :
    (∃ t ∈ uIcc a b, ‖p b - p a‖ ≤ 2 * ‖v t‖ * |d|) ∨
    (∃ x ∈ uIcc a b, x+d ∈ uIcc a b ∧
      ‖p b - p a‖ ≤ 2 * |b-a| * ‖avg (v ∘ edge x d)‖) := by
  by_cases ba : b = a
  · refine .inl ⟨a, left_mem_uIcc, ?_⟩
    rw [ba, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (abs_nonneg _)
  let c := ‖p b - p a‖ / 2 / |b-a|
  have ec : c * |b-a| = ‖p b - p a‖ / 2 :=
    div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr ba))
  have co : ContinuousOn (fun t => ‖p t - p a‖ - c * |t-a|) (uIcc a b) :=
    (h.cont.sub continuousOn_const).norm.sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs)
  obtain ⟨t, ht, hm⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc co
  replace hm : ∀ {x}, x ∈ uIcc a b → ‖p x - p a‖ - c * |x-a| ≤ ‖p t - p a‖ - c * |t-a| :=
    fun hx => hm hx
  rcases le_total |t-a| |d| with le | le
  · obtain ⟨u, hu, w⟩ := h.witness (convex_uIcc ..) left_mem_uIcc ht
    refine .inl ⟨_, hu, ?_⟩
    have w' := w.trans (mul_le_mul_of_nonneg_left le (norm_nonneg _))
    have cn : 0 ≤ c := div_nonneg (div_nonneg (norm_nonneg _) zero_le_two) (abs_nonneg _)
    have nn : 0 ≤ c * |t-a| := mul_nonneg cn (abs_nonneg _)
    linarith only [ec, hm right_mem_uIcc, w', nn]
  · obtain ⟨s, hs', d₁, d₂⟩ := toward _ _ _ le (abs_nonneg _)
    have hs := uIcc_subset_uIcc left_mem_uIcc ht hs'
    have lower : c * |d| ≤ ‖p t - p s‖ := by
      rw [← d₂]
      linarith only [hm hs, norm_sub_le_norm_sub_add_norm_sub (p t) (p s) (p a)]
    obtain ⟨x, hl, hr, w⟩ : ∃ x ∈ uIcc a b, x+d ∈ uIcc a b ∧
        c * |d| ≤ ‖p (x+d) - p x‖ := by
      rcases abs_eq_abs.mp d₁ with e|e
      · refine ⟨_, ht, ?_⟩
        rw [show t+d = s by linarith only [e], norm_sub_rev]
        exact ⟨hs, lower⟩
      · refine ⟨_, hs, ?_⟩
        rw [show s+d = t by linarith only [e]]
        exact ⟨ht, lower⟩
    refine .inr ⟨_, hl, hr, ?_⟩
    rw [← h.edge_avg hc hl hr, norm_smul, Real.norm_eq_abs, mul_comm c] at w
    have z := le_of_mul_le_mul_left w (abs_pos.mpr hd)
    apply le_trans _ (mul_le_mul_of_nonneg_left z (mul_nonneg zero_le_two (abs_nonneg _)))
    linarith only [ec]

variable {p v w : Hy (ℝ → E)} {B : Budget} {T : Hy ℝ}

/-- Weak cancellation from a single step size. -/
lemma Cumul.of_edge (hc : Over I v) (hd : Ev (d ≠ 0))
    (bound : ∀ t : Hy ℝ, I.Has t → d * ‖v t‖ ≺[B] T)
    (mean : ∀ x : Hy ℝ, Edge I x d → I.len * ‖avg (v ∘ edge x d)‖ ≺[B] T) :
    Cumul I B T v := by
  obtain ⟨p, hp⟩ := hc.primitive
  refine ⟨hc, _, hp.sub_const (p I.a), fun t ht => ?_⟩
  have sub := Leg.part I.left ht
  rcases ev_or.mp ((((hp.mono sub).ev.and (hc.mono sub).ev).and hd).mono
    fun hh => payment hh.1.1 hh.1.2 hh.2) with h | h
  · obtain ⟨u, hu⟩ := ev_exists.mp h
    apply Budget.Bound.trans_strict _ (bound _ (sub.has hu.left))
    vgrow [hu.right]
  · obtain ⟨x, hx⟩ := ev_exists.mp h
    apply Budget.Bound.trans_strict _
      (mean x ⟨sub.has hx.left, sub.has hx.right.left⟩)
    vgrow [hx.right.right, ht.gap I.left]

private lemma control {a b K C : ℝ} {p q v w : ℝ → E}
    (hp : Rate (uIcc a b) p v) (hq : Rate (uIcc a b) q (fun t => v t - w t))
    (hc : ContinuousOn w (uIcc a b)) (hk : 0 ≤ K)
    (gw : ∀ t ∈ uIcc a b, |‖w t‖| ≤ K * |‖p t‖|)
    (gq : ∀ t ∈ uIcc a b, ‖q t‖ ≤ C) :
    ‖p b‖ ≤ Real.exp (|b-a| * K) * (‖p a‖ + C + C) := by
  have h (t) (ht : t ∈ uIcc a b) :
      ‖p t‖ ≤ ‖p a‖ + C + C + Billing.charge a t (fun u => ‖w u‖) := by
    have sub := uIcc_subset_uIcc left_mem_uIcc ht
    have r : Rate (uIcc a b) (fun t => p t - q t) w :=
      (hp.sub hq).eq fun _ _ => sub_sub_cancel _ _
    have le := Billing.norm_integral_le_charge a t w
    rw [(r.mono sub).integral (hc.mono sub)] at le
    linarith only [le, gq a left_mem_uIcc, gq t ht, norm_sub_le (p a) (q a),
      norm_le_norm_sub_add (p t) (q t), norm_le_norm_sub_add (p t - q t) (p a - q a)]
  have z := Billing.gronwall (h := fun t => ‖p t‖) hc.norm h (.const _ _ hk)
    (.const _ _ le_rfl) (fun t ht => by simpa using gw t ht)
  simpa [Billing.charge_const] using z

/-- Gronwall. Standard-coefficient growth with a cumulatively
small remainder. -/
lemma Trend.gronwall (h : Trend I p v) (len : I.len ≲ 1)
    (hc : Over I w) (growth : ∀ t : Hy ℝ, I.Has t → ‖w t‖ ≲ ‖p t‖)
    (rem : Cumul I B T (fun t => v t - w t))
    (ha : ‖p I.a‖ ≺[B] T) :
    ‖p I.b‖ ≺[B] T := by
  obtain ⟨K, hk, gw⟩ := uniformizeBound (fun t => t ∈ I.dom)
    (fun t => ‖w t‖) (fun t => ‖p t‖) growth
  obtain ⟨q, hq, b⟩ := rem.primitive
  obtain ⟨t, ht, m⟩ := hq.cont.max
  have le : Ev (‖p I.b‖ ≤ Real.exp (|I.len| * K) * (‖p I.a‖ + ‖q t‖ + ‖q t‖)) := by
    filter_upwards [h.ev, hq.ev, hc.ev, gw, m] with i hp hq hc gw m
    exact control hp hq hc hk.le gw m
  have ex : Real.exp (|I.len| * K) ≲ 1 := by
    obtain ⟨C, bd⟩ := bound_one_iff.mp len
    refine bound_one_iff.mpr ⟨Real.exp (C * K), ?_⟩
    filter_upwards [bd] with i hi
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi hk.le)
  vgrow [le, ex, ha, b t ht]

/-! ### More on averages -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma Edge.over (e : Edge I x d) (h : Over I v) :
    Ev (ContinuousOn (v ∘ edge x d) band) :=
  (h.ev.and e.maps).mono fun hh => hh.1.comp (edge_rate _ _).cont hh.2

namespace avg

lemma const (c : E) : avg (fun _ => c) = c := by simp [avg]

omit [CompleteSpace E] in
lemma sub (hv : Ev (ContinuousOn v band)) (hw : Ev (ContinuousOn w band)) :
    Ev (avg (fun t => v t - w t) = avg v - avg w) :=
  (hv.and hw).mono fun hh => intervalIntegral.integral_sub
    (hh.1.intervalIntegrable_of_Icc zero_le_one)
    (hh.2.intervalIntegrable_of_Icc zero_le_one)

lemma sub_const (hv : Ev (ContinuousOn v band)) (c : Hy E) :
    Ev (avg (fun t => v t - c) = avg v - c) := by
  simpa only [const] using sub hv (w := fun _ => c) (.of_forall continuousOn_const)

omit [CompleteSpace E] in
private lemma le_aux {v : ℝ → E} (hv : ContinuousOn v band) :
    ∃ t ∈ band, ‖avg v‖ ≤ ‖v t‖ := by
  obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMaxOn ⟨_, band_zero⟩ hv.norm
  have b : ∀ x ∈ uIoc 0 1, ‖v x‖ ≤ ‖v t‖ := by
    rw [uIoc_of_le zero_le_one]
    exact fun _ hx => m (Ioc_subset_Icc_self hx)
  exact ⟨_, ht, by simpa [avg] using intervalIntegral.norm_integral_le_of_norm_le_const b⟩

omit [CompleteSpace E] in
lemma bound (hv : Ev (ContinuousOn v band))
    (b : ∀ t : Hy ℝ, Ev (t ∈ band) → ‖v t‖ ≲[B] T) :
    ‖avg v‖ ≲[B] T := by
  obtain ⟨t, ht⟩ := ev_exists.mp (hv.mono fun c => le_aux c)
  exact .norm_of_le ht.right (b t ht.left)

omit [CompleteSpace E] in
lemma strict (hv : Ev (ContinuousOn v band))
    (b : ∀ t : Hy ℝ, Ev (t ∈ band) → ‖v t‖ ≺[B] T) :
    ‖avg v‖ ≺[B] T := by
  obtain ⟨t, ht⟩ := ev_exists.mp (hv.mono fun c => le_aux c)
  exact Budget.Bound.trans_strict (.norm_of_le ht.right .rfl) (b t ht.left)

lemma freeze (hv : Ev (ContinuousOn v band)) {c : Hy E}
    (b : ∀ t : Hy ℝ, Ev (t ∈ band) → ‖v t - c‖ ≺[B] T) :
    ‖avg v - c‖ ≺[B] T := by
  apply strict_of_ev ((sub_const hv c).mono fun e => e.symm)
  exact strict (hv.mono fun h => h.sub continuousOn_const) b

end avg

end March

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
