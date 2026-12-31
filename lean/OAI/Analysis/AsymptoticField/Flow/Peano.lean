module

public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Magnitude
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Regular
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Trajectories and Peano's theorem in Col

* Basic API for trajectories and domains of goodness.
* Existence for nearly internal (NI) fields, under a priori bounds on
  all solutions on oriented prefixes: `NearlyInternalOn.exists_traj_of_bound`.
* Under uniqueness, NI dependence on parameters: `NearlyInternalOn.cflow`.

Via the Euler method (also used to compare with actual trajectories).
An arbitrary Euler polygon won't provide a canonical choice at the Col
level; uniqueness is used in proving continuous dependence.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Flow

open Set Function Filter

/-! ## Basic trajectory API -/

section
variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {v : 𝓡 → X → X} {a b t : 𝓡} {x : X} {y : 𝓡 → X} {I : Set 𝓡}

theorem CTraj.mono (hy : CTraj v y I) {J : Set 𝓡} (hs : J ⊆ I) : CTraj v y J :=
  ⟨hy.ni.mono hs, fun t ht => (hy.deriv t (hs ht)).mono hs⟩

theorem CTraj.congr (hy : CTraj v y I) {z} (hz : EqOn z y I) : CTraj v z I :=
  ⟨hy.ni.congr hz, fun t ht => by
    rw [hz ht]
    exact (hy.deriv t ht).congr (fun _ hs => hz hs) (hz ht)⟩

theorem CTraj.congr_field (hy : CTraj v y I) {w : 𝓡 → X → X}
    (hw : ∀ t ∈ I, w t (y t) = v t (y t)) : CTraj w y I :=
  ⟨hy.ni, fun t ht => hw t ht ▸ hy.deriv t ht⟩

theorem cflow_spec (ex : ∃ y, CTraj v y (uIcc a b) ∧ y a = x) :
    ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ y b = cflow v a b x := by
  let P := fun z => ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ y b = z
  change P (Classical.epsilon P)
  obtain ⟨y, h, i⟩ := ex
  exact Classical.epsilon_spec ⟨_, y, h, i, rfl⟩

theorem cTraj_self : CTraj v y (uIcc a a) := by
  rw [uIcc_self]
  refine ⟨(NearlyInternalOn.const (y a)).congr ?_, ?_⟩
  · rintro _ rfl; rfl
  · rintro _ rfl
    rw [← insert_empty_eq, hasDerivWithinAt_iff_hasFDerivWithinAt,
      hasFDerivWithinAt_insert]
    simp [hasFDerivWithinAt_iff_isLittleOTVS]

@[simp] theorem cflow_self : cflow v a a x = x := by
  obtain ⟨_, _, hi, r⟩ := cflow_spec (v := v) (a := a) (b := a)
    ⟨fun _ => x, cTraj_self, rfl⟩
  exact r.symm.trans hi

namespace GoodFlow

theorem eq (h : GoodFlow v a b x) (hy : CTraj v y (uIcc a b)) (hi : y a = x) :
    EqOn y (fun t => cflow v a t x) (uIcc a b) :=
  fun t ht => h.unique t ht y (hy.mono (uIcc_subset_uIcc_left ht)) hi

theorem traj (h : GoodFlow v a b x) :
    CTraj v (fun t => cflow v a t x) (uIcc a b) :=
  let ⟨_, hy, hi⟩ := h.exists_traj
  hy.congr (h.eq hy hi).symm

theorem left (h : GoodFlow v a b x) (ht : t ∈ uIcc a b) :
    GoodFlow v a t x :=
  have hs := uIcc_subset_uIcc_left ht
  ⟨⟨_, h.traj.mono hs, cflow_self⟩, fun s hz => h.unique s (hs hz)⟩

theorem of_traj (hy : CTraj v y (uIcc a b)) (hi : y a = x)
    (hu : ∀ t ∈ uIcc a b, ∀ z, CTraj v z (uIcc a t) → z a = x → z t = y t) :
    GoodFlow v a b x := by
  refine ⟨⟨_, hy, hi⟩, fun t ht z hz hi => ?_⟩
  obtain ⟨w, hw, hw0, hwe⟩ := cflow_spec ⟨_, hz, hi⟩
  rw [hu t ht z hz hi, ← hwe, hu t ht w hw hw0]

end GoodFlow

/-- Bootstrap to all orders on the time axis. -/
lemma CTraj.reg [ModelVectorSpace X X₀] (h : CTraj v y I)
    (hv : RegularOn (Function.uncurry v) (I ×ˢ univ)) :
    RegularOn y I :=
  h.ni.regularOn_ode hv h.deriv

end

/-! ## Pasting intervals

NI of families with a time parameter, pasted on a closed cover.
Gluing trajectories across seams.
-/

section

/-- Between times on either side of the seam. -/
theorem seam_between {T : Type*} [LinearOrder T] {a b c s t : T}
    (hb : b ∈ uIcc a c) (hs : s ∈ uIcc a b) (ht : t ∈ uIcc b c) :
    b ∈ uIcc s t := by
  rcases mem_uIcc.mp hb with h | h
  · rw [uIcc_of_le h.1] at hs; rw [uIcc_of_le h.2] at ht
    exact mem_uIcc.mpr (Or.inl ⟨hs.2, ht.1⟩)
  · rw [uIcc_of_ge h.1] at ht; rw [uIcc_of_ge h.2] at hs
    exact mem_uIcc.mpr (Or.inr ⟨ht.2, hs.1⟩)

/-- Patching two functions along a seam. -/
theorem patch_seam {T X : Type*} [LinearOrder T] {a b c : T} {y z : T → X}
    (hb : b ∈ uIcc a c) (e : y b = z b) :
    ∃ w, EqOn w y (uIcc a b) ∧ EqOn w z (uIcc b c) := by
  classical
  refine ⟨_, piecewise_eqOn _ _ z, (eqOn_piecewise _).mpr ⟨?_, fun _ _ => rfl⟩⟩
  intro t ht
  have : b = t := by simpa using seam_between hb ht.2 ht.1
  rwa [← this]

variable [Scale] {a b c d : 𝓡} {I : Set 𝓡}
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀]

private theorem closed_time (a b : 𝓡) : OpenRep (Icc a b)ᶜ :=
  kSet_Icc.cSet.openRep_compl

namespace NearlyInternalOn

private theorem Icc_cover {f : 𝓡 → X} (hl : NearlyInternalOn f (Icc a b))
    (hr : NearlyInternalOn f (Icc c d))
    (cover : I ⊆ Icc a b ∪ Icc c d) : NearlyInternalOn f I :=
  (hl.union_closed hr (closed_time ..) (closed_time ..)).mono cover

theorem Icc_union {f : 𝓡 → X}
    (hl : NearlyInternalOn f (Icc a b)) (hr : NearlyInternalOn f (Icc b c)) :
    NearlyInternalOn f (Icc a c) :=
  NearlyInternalOn.Icc_cover hl hr Icc_subset_Icc_union_Icc

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀] {f : 𝓡 × P → X}

/-- Paste on intervals, jointly in a parameter (possibly moving domain). -/
theorem Icc_family {s : 𝓡 → Set P}
    (hl : NearlyInternalOn f {p | p.1 ∈ Icc a b ∧ p.2 ∈ s p.1})
    (hr : NearlyInternalOn f {p | p.1 ∈ Icc c d ∧ p.2 ∈ s p.1})
    (cover : I ⊆ Icc a b ∪ Icc c d) :
    NearlyInternalOn f {p | p.1 ∈ I ∧ p.2 ∈ s p.1} :=
  niOn_of_diff ((closed_time a b).preimage NearlyInternalOn.id.fst)
    ((closed_time c d).preimage NearlyInternalOn.id.fst)
    (fun _ hp => (cover hp.1).imp not_not.mpr not_not.mpr)
    (hl.mono fun _ hp => ⟨not_not.mp hp.2, hp.1.2⟩)
    (hr.mono fun _ hp => ⟨not_not.mp hp.2, hp.1.2⟩)

theorem Icc_prod_union {s : Set P}
    (hl : NearlyInternalOn f (Icc a b ×ˢ s)) (hr : NearlyInternalOn f (Icc b c ×ˢ s)) :
    NearlyInternalOn f (Icc a c ×ˢ s) :=
  Icc_family (s := fun _ => s) hl hr Icc_subset_Icc_union_Icc

end NearlyInternalOn

namespace CTraj

variable {v : 𝓡 → X → X} {y : 𝓡 → X}

omit [ModelVectorSpace X X₀] in
private theorem extend (h : CTraj v y (Icc a b)) (t) :
    HasDerivWithinAt y (v t (y t)) (Icc a b) t := by
  by_cases ht : t ∈ Icc a b
  · exact h.deriv t ht
  · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])

private theorem merge (hl : CTraj v y (Icc a b)) (hr : CTraj v y (Icc c d))
    (cover : I ⊆ Icc a b ∪ Icc c d) :
    CTraj v y I where
  ni := NearlyInternalOn.Icc_cover hl.ni hr.ni cover
  deriv t _ := ((hl.extend t).union (hr.extend t)).mono cover

theorem Icc_union (hl : CTraj v y (Icc a b)) (hr : CTraj v y (Icc b c)) :
    CTraj v y (Icc a c) :=
  hl.merge hr Icc_subset_Icc_union_Icc

theorem trans (h : CTraj v y (uIcc a b)) (g : CTraj v y (uIcc b c)) :
    CTraj v y (uIcc a c) :=
  h.merge g uIcc_subset_uIcc_union_uIcc

/-- Glue two trajectories through a seam, without assuming stability. -/
theorem splice (h : CTraj v y (uIcc a b)) {z}
    (g : CTraj v z (uIcc b c)) (hb : b ∈ uIcc a c) (e : y b = z b) :
    ∃ w, CTraj v w (uIcc a c) ∧ EqOn w y (uIcc a b) ∧ EqOn w z (uIcc b c) := by
  obtain ⟨w, l, r⟩ := patch_seam hb e
  exact ⟨w, (h.congr l).trans (g.congr r), l, r⟩

end CTraj

end

/-! ## Euler arcs

An approximate-trajectory condition common to Euler polygons and genuine
classical solutions. This lets us use a single shadowing argument both to
construct Col flows and to compare with actual flows. -/

section
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean value inequality for the ODE, allowing the witness point to
be sought in an enlarged interval. It must be available without going forward
of the test interval's end (in the orientation from `a` to `b`). This last
provision ensures robustness upon restricting to any prefix of the time interval.
There is no regularity assumption on the vector field. -/
structure EulerArc (v : ℝ → E → E) (a b δ : ℝ) (y : ℝ → E) : Prop where
  cont : ContinuousOn y (uIcc a b)
  mv : ∀ t ∈ uIcc a b, ∀ s ∈ uIcc a t, ∀ d : E,
    ∃ u ∈ uIcc a t, (∃ w ∈ uIcc s t, |u - w| ≤ δ) ∧
      ‖y t - y s - (t - s) • d‖ ≤ ‖v u (y u) - d‖ * |t - s|

namespace EulerArc

variable {v : ℝ → E → E} {a b c δ : ℝ} {y : ℝ → E}

theorem left (h : EulerArc v a b δ y) (hc : c ∈ uIcc a b) :
    EulerArc v a c δ y :=
  have s := uIcc_subset_uIcc_left hc
  ⟨h.cont.mono s, fun t ht => h.mv t (s ht)⟩

theorem mv' (h : EulerArc v a b δ y) {s t : ℝ} (hs : s ∈ uIcc a b)
    (ht : t ∈ uIcc a b) (d : E) :
    ∃ u ∈ uIcc a b, (∃ w ∈ uIcc s t, |u - w| ≤ δ) ∧
      ‖y t - y s - (t - s) • d‖ ≤ ‖v u (y u) - d‖ * |t - s| := by
  rcases show s ∈ uIcc a t ∨ t ∈ uIcc a s by grind [mem_uIcc] with l | l
  · obtain ⟨u, hu, r⟩ := h.mv t ht s l d
    exact ⟨u, uIcc_subset_uIcc_left ht hu, r⟩
  · obtain ⟨u, hu, r, e⟩ := h.mv s hs t l d
    rw [uIcc_comm] at r
    refine ⟨u, uIcc_subset_uIcc_left hs hu, r, ?_⟩
    rw [← norm_neg, neg_sub, ← neg_sub s t, neg_smul, ← neg_add', neg_add_rev,
      neg_sub, ← sub_eq_add_neg, abs_neg]
    exact e

private theorem congr (h : EulerArc v a b δ y) {z} (hz : EqOn z y (uIcc a b)) :
    EulerArc v a b δ z := by
  refine ⟨h.cont.congr hz, fun t ht s hs d => ?_⟩
  obtain ⟨u, hu, g, e⟩ := h.mv t ht s hs d
  have sub := uIcc_subset_uIcc_left ht
  exact ⟨u, hu, g, by rwa [hz ht, hz (sub hs), hz (sub hu)]⟩

private theorem add_dist (hc : c ∈ uIcc a b) : |b - c| + |c - a| = |b - a| := by
  rcases mem_uIcc.mp hc with ⟨h, g⟩ | ⟨g, h⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr g), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (h.trans g)), sub_add_sub_cancel]
  · rw [abs_of_nonpos (sub_nonpos.mpr g), abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (g.trans h)), ← neg_add, sub_add_sub_cancel]

private theorem glue (hc : c ∈ uIcc a b)
    (hl : EulerArc v a c δ y) (hr : EulerArc v c b δ y) :
    EulerArc v a b δ y := by
  constructor
  · exact (hl.cont.union_of_isClosed hr.cont isClosed_Icc isClosed_Icc).mono
      uIcc_subset_uIcc_union_uIcc
  intro t ht s hs d
  rcases uIcc_subset_uIcc_union_uIcc (b := c) ht with ht | ht
  · exact hl.mv t ht s hs d
  have hc' : c ∈ uIcc a t := seam_between hc left_mem_uIcc ht
  rcases uIcc_subset_uIcc_union_uIcc (b := c) hs with hs | hs
  swap
  · obtain ⟨u, hu, r⟩ := hr.mv t ht s hs d
    exact ⟨u, uIcc_subset_uIcc_right hc' hu, r⟩
  obtain ⟨u, hu, ⟨w, hw, ew⟩, f⟩ := hl.mv c right_mem_uIcc s hs d
  obtain ⟨p, hp, ⟨q, hq, eq⟩, g⟩ := hr.mv t ht c left_mem_uIcc d
  have hh : c ∈ uIcc s t := seam_between hc hs ht
  have bound M (h₁ : ‖v u (y u) - d‖ ≤ M) (h₂ : ‖v p (y p) - d‖ ≤ M) :
      ‖y t - y s - (t - s) • d‖ ≤ M * |t - s| := by
    rw [← add_dist hh, mul_add, ← sub_add_sub_cancel (y t) (y c) (y s)]
    conv_lhs => rw [← sub_add_sub_cancel t c s, add_smul, add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add
      (g.trans (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)))
      (f.trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))))
  rcases le_total ‖v p (y p) - d‖ ‖v u (y u) - d‖ with e | e
  · exact ⟨u, uIcc_subset_uIcc_left hc' hu,
      ⟨w, uIcc_subset_uIcc_left hh hw, ew⟩, bound _ le_rfl e⟩
  · exact ⟨p, uIcc_subset_uIcc_right hc' hp,
      ⟨q, uIcc_subset_uIcc_right hh hq, eq⟩, bound _ e le_rfl⟩

private theorem one (h : |b - a| ≤ δ) (x : E) :
    ∃ y, EulerArc v a b δ y ∧ y a = x := by
  let y := fun t => x + (t - a) • v a x
  have i : y a = x := by simp [y]
  refine ⟨y, ⟨by unfold y; fun_prop, ?_⟩, i⟩
  intro t ht s _ d
  refine ⟨a, left_mem_uIcc, ⟨t, right_mem_uIcc, ?_⟩, ?_⟩
  · rw [abs_sub_comm]
    exact (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left ht)).trans h
  · rw [i]
    unfold y
    rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right,
      ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Existence via binary subdivision. -/
theorem exists_arc (v : ℝ → E → E) (a b : ℝ) (hδ : 0 < δ) (x : E) :
    ∃ y, EulerArc v a b δ y ∧ y a = x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|b - a| / δ) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b x with
  | zero => exact one (by simpa using hn.le) x
  | succ n ih =>
    let c := (a + b) / 2
    have hc : c ∈ uIcc a b := by grind [mem_uIcc]
    rw [pow_succ] at hn
    have h₁ : |c - a| < 2 ^ n * δ := by
      rw [show c - a = (b - a) / 2 by unfold c; ring, abs_div, abs_two]
      rw [div_lt_iff₀' zero_lt_two]
      exact hn.trans_eq (by ring)
    obtain ⟨f, hf, i⟩ := ih a c x h₁
    obtain ⟨g, hg, j⟩ := ih c b (f c) (by rwa [show b - c = c - a by unfold c; ring])
    obtain ⟨y, l, r⟩ := patch_seam hc j.symm
    exact ⟨y, glue hc (hf.congr l) (hg.congr r), (l left_mem_uIcc).trans i⟩

end EulerArc

theorem eulerArc_of_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ → F → F} {a b : ℝ} {y : ℝ → F}
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (v t (y t)) (uIcc a b) t)
    (hc : ContinuousOn (fun t => v t (y t)) (uIcc a b)) :
    EulerArc v a b 0 y := by
  refine ⟨fun t ht => (hd t ht).continuousWithinAt, ?_⟩
  intro t ht s hs d
  have sub := uIcc_subset_uIcc_right hs
  have sub' := sub.trans (uIcc_subset_uIcc_left ht)
  obtain ⟨u, hu, h⟩ := isCompact_Icc.exists_isMaxOn nonempty_uIcc
    ((hc.mono sub').sub (continuousOn_const (c := d))).norm
  refine ⟨u, sub hu, ⟨u, hu, by simp⟩, ?_⟩
  have step r (hr : r ∈ uIcc s t) :
      HasDerivWithinAt (fun r => y r - r • d) (v r (y r) - d) (uIcc s t) r :=
    ((hd r (sub' hr)).mono sub').sub (by
      simpa using (hasDerivWithinAt_id r (uIcc s t)).smul_const d)
  rw [sub_smul, sub_sub_sub_comm]
  exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le step
    (fun _ hr => h hr) left_mem_uIcc right_mem_uIcc

end

/-! ## Shadow of an Euler arc

An internal Euler arc at rapidly fine resolution, if moderate, descends to
a NI trajectory: the mean value bound passes to the shadow graph, making
it single-valued and giving its derivative.

Continuation: if all trajectories are a priori bounded, moderateness is
automatic by descent up to a hypothetical first exit time. -/

section
variable [Scale] {X : Type} {E : ℕ → Type} [Model X E]
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- An internal Euler arc for a representative field, with rapidly small step.
Only on-interval times are tested. -/
structure HyperArc (v : 𝓡 → X → X) (a b : 𝓡) (x : X)
    (A B : RepresentativeSequence ℝ) (Y : ∀ i, ℝ → E i) : Prop where
  start : Represents A a
  stop : Represents B b
  init : Represents (fun i => Y i (A i)) x
  arc : ∃ (V : ∀ i, ℝ → E i → E i) (δ : RepresentativeSequence ℝ),
    Represents δ (0 : 𝓡) ∧ (Ev i, EulerArc (V i) (A i) (B i) (δ i) (Y i)) ∧
    ∀ ⦃T : RepresentativeSequence ℝ⦄, (Ev i, T i ∈ uIcc (A i) (B i)) →
      ∀ ⦃t Z z⦄, Represents T t → Represents Z z →
      Represents (fun i => V i (T i) (Z i)) (v t z)

namespace HyperArc

variable {a b t : 𝓡} {A B T : RepresentativeSequence ℝ}

theorem mem (ha : Represents A a) (hb : Represents B b)
    (hT : Ev i, T i ∈ uIcc (A i) (B i)) (ht : Represents T t) :
    t ∈ uIcc a b :=
  ⟨(ha.min hb).le ht (hT.mono fun _ h => h.1), ht.le (ha.max hb) (hT.mono fun _ h => h.2)⟩

theorem represent (ha : Represents A a) (hb : Represents B b)
    (hT : Ev i, T i ∈ uIcc (A i) (B i)) :
    ∃ t ∈ uIcc a b, Represents T t :=
  (ha.min hb).capture_Icc (ha.max hb) hT

private def clip (a b t : ℝ) := min (max a b) (max (min a b) t)

omit [Scale] in
private theorem clip_mem (A B T : RepresentativeSequence ℝ) :
    Ev i, clip (A i) (B i) (T i) ∈ uIcc (A i) (B i) :=
  holds_of_all fun _ => ⟨le_min inf_le_sup (le_max_left ..), min_le_left ..⟩

private theorem represents_clip (ha : Represents A a) (hb : Represents B b) (h : t ∈ uIcc a b)
    (ht : Represents T t) : Represents (fun i => clip (A i) (B i) (T i)) t := by
  have q := (ha.max hb).min ((ha.min hb).max ht)
  rwa [max_eq_right h.1, min_eq_right h.2] at q

variable {v : 𝓡 → X → X} {x : X} {Y : ∀ i, ℝ → E i}

theorem left (h : HyperArc v a b x A B Y) (hT : Ev i, T i ∈ uIcc (A i) (B i))
    (ht : Represents T t) : HyperArc v a t x A T Y := by
  obtain ⟨V, δ, r, c, p⟩ := h.arc
  exact ⟨h.start, ht, h.init, V, δ, r, (c.and hT).mono (fun _ hi => hi.1.left hi.2),
    fun _ g => p ((hT.and g).mono fun _ hi => uIcc_subset_uIcc_left hi.1 hi.2)⟩

private theorem velocity_ni (h : HyperArc v a b x A B Y) :
    NearlyInternalOn (Function.uncurry v) (uIcc a b ×ˢ univ) := by
  obtain ⟨V, _, _, _, p⟩ := h.arc
  exact ⟨fun i z => V i (clip (A i) (B i) z.1) z.2, fun _ _ hz e =>
    p (clip_mem ..) (represents_clip h.start h.stop hz.1 e.fst) e.snd⟩

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

private def graph (A B : RepresentativeSequence ℝ) (Y : ∀ i, ℝ → E i) (t : 𝓡) (z : X) : Prop :=
  ∃ T, (Ev i, T i ∈ uIcc (A i) (B i)) ∧ Represents T t ∧ Represents (fun i => Y i (T i)) z

private def Modest (A B : RepresentativeSequence ℝ) (Y : ∀ i, ℝ → E i) : Prop :=
  ∀ ⦃T : RepresentativeSequence ℝ⦄, (Ev i, T i ∈ uIcc (A i) (B i)) → PolyGrowth (fun i => Y i (T i))

private theorem graph_mv (h : HyperArc v a b x A B Y) (hm : Modest A B Y)
    {s t : 𝓡} {y z : X} (hy : graph A B Y s y) (hz : graph A B Y t z) (d : X) :
    ∃ u ∈ uIcc s t, ∃ w, graph A B Y u w ∧
      ‖z - y - (t - s) • d‖ ≤ ‖v u w - d‖ * ‖t - s‖ := by
  obtain ⟨V, δ, r, c, p⟩ := h.arc
  obtain ⟨S, hS, rs, ry⟩ := hy
  obtain ⟨T, hT, rt, rz⟩ := hz
  obtain ⟨D, rd⟩ := exists_represents d
  have g := ((c.and hS).and hT).mono (fun i hi => hi.1.1.mv' hi.1.2 hi.2 (D i))
  nonstandard at g
  obtain ⟨U, hU, ⟨W, hW, e⟩, l⟩ := g
  obtain ⟨u, _, ru⟩ := represent h.start h.stop hU
  obtain ⟨u', hu', ru'⟩ := represent rs rt hW
  obtain rfl : u = u' := sub_eq_zero.mp (abs_nonpos_iff.mp ((ru.sub ru').abs.le r e))
  obtain ⟨w, rw⟩ := poly_iff_represents (X := X) |>.mp (hm hU)
  refine ⟨u, hu', w, ⟨U, hU, ru, rw⟩, ?_⟩
  have rv := p hU ru rw
  have rts := rt.sub rs
  have g := norm_mono_cmag (((rz.sub ry).sub (rts.smul rd)).cmag.le
    ((rv.sub rd).cmag.mul rts.cmag) l)
  rwa [norm_mul, norm_cmag, norm_cmag] at g

/-- Agreement up to rapidly small error at all internal times on the interval. -/
def Shadows (A B : RepresentativeSequence ℝ) (Y : ∀ i, ℝ → E i) (y : 𝓡 → X) : Prop :=
  ∀ ⦃T : RepresentativeSequence ℝ⦄, (Ev i, T i ∈ uIcc (A i) (B i)) → ∀ ⦃t⦄, Represents T t →
    Represents (fun i => Y i (T i)) (y t)

private theorem exists_shadow (h : HyperArc v a b x A B Y) (hm : Modest A B Y) :
    ∃ y : 𝓡 → X, Shadows A B Y y := by
  let y : 𝓡 → X := fun t => Classical.epsilon (graph A B Y t)
  refine ⟨y, fun T hT t rt => ?_⟩
  obtain ⟨z, rz⟩ := poly_iff_represents (X := X) |>.mp (hm hT)
  have hz : graph A B Y t z := ⟨T, hT, rt, rz⟩
  have hy : graph A B Y t (y t) := Classical.epsilon_spec ⟨z, hz⟩
  obtain ⟨_, _, _, _, e⟩ := h.graph_mv hm hz hy 0
  have : y t = z := by simpa [sub_eq_zero] using e
  exact this.symm ▸ rz

private theorem of_modest (h : HyperArc v a b x A B Y) (hm : Modest A B Y) :
    ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ Shadows A B Y y := by
  obtain ⟨y, hY⟩ := h.exists_shadow hm
  have ni : NearlyInternalOn y (uIcc a b) :=
    ⟨fun i t => Y i (clip (A i) (B i) t), fun _ _ ht e =>
      hY (clip_mem ..) (represents_clip h.start h.stop ht e)⟩
  refine ⟨y, ⟨ni, ?_⟩, (hY (holds_of_all fun _ => left_mem_uIcc) h.start).eq h.init, hY⟩
  have : ModelVectorSpace X E := ⟨⟨inferInstance, inferInstance, inferInstance⟩⟩
  have hc : ContinuousOn (fun t => v t (y t)) (uIcc a b) :=
    (h.velocity_ni.comp (NearlyInternalOn.id.prod ni) (fun _ ht => ⟨ht, trivial⟩)).continuousOn
  have g t (ht : t ∈ uIcc a b) : graph A B Y t (y t) :=
    have rt := represents_clip h.start h.stop ht (represents_reprSeq t)
    ⟨_, clip_mem .., rt, hY (clip_mem ..) rt⟩
  intro s hs
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, c⟩ := (Metric.continuousWithinAt_iff.mp (hc s hs)) ε hε
  simp only [dist_eq_norm] at c
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ, hδ, ?_⟩
  rintro t ⟨ts, ht⟩
  obtain ⟨u, hu, w, ⟨U, hU, ru, rw⟩, e⟩ := h.graph_mv hm (g s hs) (g t ht) (v s (y s))
  rw [rw.eq (hY hU ru)] at e
  have us := col_step hu
  rw [Metric.mem_ball, dist_eq_norm] at ts
  exact e.trans (mul_le_mul_of_nonneg_right
    (c (uIcc_subset_uIcc hs ht hu) (us.trans_lt ts)).le (norm_nonneg _))

omit [Scale] in
private theorem first_hit {a b c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b))
    (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ uIcc a b, f t = c ∧ ∀ s ∈ uIcc a t, f s ≤ c := by
  have hc : IsCompact (uIcc a b ∩ f ⁻¹' Ici c) := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, h⟩, m⟩ := hc.exists_isMinOn ⟨b, right_mem_uIcc, hb⟩
    (f := fun t => |t - a|) (by fun_prop)
  have sub := uIcc_subset_uIcc_left ht
  have e s (hs : s ∈ uIcc a t) (l : c ≤ f s) : s = t := by
    have r : |t - a| ≤ |s - a| := m ⟨sub hs, l⟩
    grind [mem_uIcc, abs_eq_max_neg]
  obtain ⟨s, hs, g⟩ := intermediate_value_uIcc (hf.mono sub) (mem_uIcc_of_le ha h)
  obtain rfl := e s hs g.ge
  exact ⟨_, ht, g, fun u hu => le_of_not_gt fun l => l.ne' ((e _ hu l.le) ▸ g)⟩

/-- Descent under an a priori bound on all (prefix) trajectories. -/
theorem descend (h : HyperArc v a b x A B Y) {C : ℝ}
    (hb : ∀ t ∈ uIcc a b, ∀ y, CTraj v y (uIcc a t) → y a = x → ‖y t‖ ≤ C) :
    ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ Shadows A B Y y := by
  have c : C < Real.exp C := (lt_add_one _).trans_le (Real.add_one_le_exp C)
  have init := h.init.eventually_lt
    ((hb a left_mem_uIcc (fun _ => x) cTraj_self rfl).trans_lt c)
  obtain ⟨_, _, _, ca, _⟩ := h.arc
  apply h.of_modest
  intro T hT
  rw [polyGrowth_iff_le_scalePower]
  refine ⟨C, ?_⟩
  by_contra big
  have gt := holds_not.mpr big
  have hit : Ev i, ∃ u ∈ uIcc (A i) (B i), ‖Y i u‖ = scalePower C i ∧
      ∀ s ∈ uIcc (A i) u, ‖Y i s‖ ≤ scalePower C i := by
    internal i [gt, init, ca, hT]
    obtain ⟨u, hu, r⟩ := first_hit (ca.left hT).cont.norm init.le (not_le.mp gt).le
    exact ⟨u, uIcc_subset_uIcc_left hT hu, r⟩
  nonstandard at hit
  obtain ⟨U, hU, e, m⟩ := hit
  obtain ⟨u, hu, ru⟩ := represent h.start h.stop hU
  obtain ⟨y, hy, hi, r⟩ := (h.left hU ru).of_modest (fun _ hs =>
    polyGrowth_iff_le_scalePower.mpr ⟨C, m _ hs⟩)
  have l := (r (holds_of_all fun _ => right_mem_uIcc) ru).eventually_lt
    ((hb u hu y hy hi).trans_lt c)
  obtain ⟨_, m, n⟩ := (e.and l).exists
  exact n.ne m

/-- Superconvergence: all the arcs represent the flow when there is uniqueness. -/
theorem shadows (h : HyperArc v a b x A B Y) (hg : GoodFlow v a b x) :
    Shadows A B Y (fun t => cflow v a t x) := by
  have : ModelVectorSpace X E := ⟨⟨inferInstance, inferInstance, inferInstance⟩⟩
  obtain ⟨t, _, big⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc hg.traj.ni
  obtain ⟨y, hy, hi, r⟩ := h.descend (C := ‖cflow v a t x‖)
    (fun s hs _ hz hi => by rw [hg.unique s hs _ hz hi]; exact big s hs)
  intro T hT t rt
  have e : y t = cflow v a t x := hg.eq hy hi (mem h.start h.stop hT rt)
  dsimp only
  rw [← e]
  exact r hT rt

theorem endpoint (h : HyperArc v a b x A B Y) (hg : GoodFlow v a b x) :
    Represents (fun i => Y i (B i)) (cflow v a b x) :=
  h.shadows hg (holds_of_all fun _ => right_mem_uIcc) h.stop

end HyperArc

/-- A common internal rule producing shadowable arcs. Generate the Euler polygon
with the supplied field representative and fixed rapidly small step. -/
private theorem generator :
    ∃ make : ∀ i, (ℝ × E i → E i) → ℝ → ℝ → E i → ℝ → E i,
      ∀ {v : 𝓡 → X → X} {a b x} {A B : RepresentativeSequence ℝ} {Z : ∀ i, E i}
        {V : ∀ i, ℝ × E i → E i}, Represents A a → Represents B b → Represents Z x →
        RepOn V (uncurry v) (uIcc a b ×ˢ univ) →
        HyperArc v a b x A B (fun i => make i (V i) (A i) (B i) (Z i)) := by
  obtain ⟨δ, hδ, rapid⟩ := exists_pos_rapid
  have rδ : Represents δ (0 : 𝓡) := Represents.zero.congr_rapid
    (by change Rapid (δ - 0); rwa [sub_zero])
  choose make arc start using fun i (V : ℝ × E i → E i) a b x =>
    EulerArc.exists_arc (curry V) a b (hδ i) x
  exact ⟨make, fun rA rB rZ hV =>
    ⟨rA, rB, by simpa only [start], _, _, rδ, holds_of_all (fun i => arc ..),
      fun _ hT _ _ _ rt rz => hV ⟨HyperArc.mem rA rB hT rt, trivial⟩ (rt.prod rz)⟩⟩

end

/-! ## Peano's theorem -/

variable [Scale] {X : Type} {E : ℕ → Type} [Model X E]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E]

section
variable {v : 𝓡 → X → X} {a b : 𝓡}

/-- Existence from an a priori bound on all trajectories starting at the
given point and defined on an oriented prefix. -/
theorem NearlyInternalOn.exists_traj_of_bound {x : X} {B : ℝ}
    (hv : NearlyInternalOn (uncurry v) (uIcc a b ×ˢ univ))
    (hb : ∀ t ∈ uIcc a b, ∀ y, CTraj v y (uIcc a t) → y a = x → ‖y t‖ ≤ B) :
    ∃ y, CTraj v y (uIcc a b) ∧ y a = x := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  obtain ⟨V, hV⟩ := hv
  obtain ⟨A, rA⟩ := exists_represents a
  obtain ⟨B, rB⟩ := exists_represents b
  obtain ⟨Z, rZ⟩ := exists_represents x
  obtain ⟨_, makes⟩ := generator (X := X)
  have h := makes rA rB rZ hV
  obtain ⟨y, hy, hi, _⟩ := h.descend hb
  exact ⟨y, hy, hi⟩

/-- Peano for bounded fields. -/
theorem NearlyInternalOn.exists_traj {B : ℝ}
    (hv : NearlyInternalOn (uncurry v) (uIcc a b ×ˢ univ))
    (hb : ∀ t ∈ uIcc a b, ∀ z, ‖v t z‖ ≤ B) (x : X) :
    ∃ y, CTraj v y (uIcc a b) ∧ y a = x := by
  apply NearlyInternalOn.exists_traj_of_bound hv (B := ‖b - a‖ * B + ‖x‖)
  intro t ht y hy hi
  rw [← hi]
  have hs := uIcc_subset_uIcc_left ht
  have h := hy.ni.norm_sub_le' hy.deriv (fun s h => hb s (hs h) _)
  have g := col_span hs
  have b0 := (norm_nonneg _).trans (hb t ht x)
  exact (norm_le_norm_sub_add ..).trans (add_le_add_left
    (h.trans (mul_le_mul_of_nonneg_right g b0)) _)

end

/-- Nearly internal dependence on parameters in the regime of existence
and uniqueness. -/
theorem NearlyInternalOn.cflow
    {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    {v : P → 𝓡 → X → X} {a b : P → 𝓡} {x : P → X} {S : Set P}
    (hv : NearlyInternalOn (fun z : P × 𝓡 × X => v z.1 z.2.1 z.2.2)
      {z | z.1 ∈ S ∧ z.2.1 ∈ uIcc (a z.1) (b z.1)})
    (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S) (hx : NearlyInternalOn x S)
    (hg : ∀ p ∈ S, GoodFlow (v p) (a p) (b p) (x p)) :
    NearlyInternalOn (fun p => cflow (v p) (a p) (b p) (x p)) S := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  obtain ⟨V, hV⟩ := hv
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨Z, hZ⟩ := hx
  obtain ⟨make, makes⟩ := generator (X := X)
  refine ⟨fun i p => make i (fun q => V i (p, q)) (A i p) (B i p) (Z i p) (B i p), ?_⟩
  intro q p hp rp
  refine (makes (hA hp rp) (hB hp rp) (hZ hp rp) ?_).endpoint (hg p hp)
  exact fun _ _ ht rt => hV ⟨hp, ht.1⟩ (rp.prod rt)

end Flow

end

end OAI.Analysis.AsymptoticField
