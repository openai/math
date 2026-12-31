module

public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.Logic.Langlands.PathInternal
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows.Tracks
public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.NumberTheory.Langlands.EN.SortAt
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Streams

In an entropy UL over a label family, consider families of states indexed
by paths (sequences of markers). Those with uniform representatives we
call streams. We track horizontal arrows by requiring their graphs to be
streams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.GeoUL

open Logic.Langlands

open Lab _root_.Filter
open scoped Topology Ac

variable {I : Type} {F : LabelFamily I} {s : ULScale I}
variable {Gs : (i : I) → Geo (F.K i)} {G : Geo F.kit} (L : GeoUL F.lens s Gs G)
variable {M : I → Type} {A B : Lab F.kit}

/-- A family of states with internal representatives. -/
abbrev Stream (x : (∀ i, M i) → State G A) : Prop := PathInternal L.Rep x

theorem stream_const (x : State G A) : L.Stream (fun _ : (∀ i, M i) => x) :=
  (L.exists_rep x).elim fun _ h => PathInternal.const h

theorem scaled_Tendsto (t : ℝ) :
    Tendsto (fun i => t * s.T i / s.T i) F.U.f (𝓝 t) := by
  simp only [mul_div_cancel_right₀ _ (s.T_pos _).ne']
  exact tendsto_const_nhds

variable {L} {x : (∀ i, M i) → State G A}

theorem Stream.warm (h : L.Stream x) (t : ℝ) : L.Stream (fun p => warm (x p) t) :=
  PathInternal.map (f := fun x => EN.warm x t) h (fun i x => EN.warm x (t * s.T i))
    fun hx => hx.warm (scaled_Tendsto t)

theorem Stream.tens (h : L.Stream x) {y : (∀ i, M i) → State G B} (k : L.Stream y) :
    L.Stream (fun p => x p ⊗ₑ y p) :=
  PathInternal.map₂ h k _ fun hx hy => hx.tens hy

theorem Stream.push_dynamic (h : L.Stream x) (e : (∀ i, M i) → Gate A B)
    (fs : ∀ i, M i → Map (A.seq i) (B.seq i))
    (hf : ∀ p, A.Reps B (e p) (fun i => fs i (p i))) :
    L.Stream (fun p => push (e p) (x p)) := by
  obtain ⟨xs, hx⟩ := h
  exact ⟨fun i m => pushIf (fs i m) (xs i m), fun p =>
    (hx p).pushIfAt _ (e p) _ (hf p)⟩

theorem Stream.push (h : L.Stream x) (e : Gate A B) :
    L.Stream (fun p => push e (x p)) := by
  obtain ⟨fs, hf⟩ := e.isMap
  exact h.push_dynamic _ (fun i _ => fs i) (fun _ => hf)

theorem stream_push_iff (e : Gate A B) :
    L.Stream (fun p => push e (x p)) ↔ L.Stream x := by
  refine ⟨fun h => ?_, fun h => h.push e⟩
  simpa only [push_symm_push] using h.push e.symm

variable [GeoULResults L] {z : (∀ i, M i) → State G (A.prod B)}

theorem Stream.split (h : L.Stream z) :
    L.Stream (fun p => (EN.split (z p)).1) ∧ L.Stream (fun p => (EN.split (z p)).2) := by
  obtain ⟨zs, hz⟩ := h
  have hh (p) := GeoULResults.splitAt (F.lens.base A) (F.lens.base B) (hz p)
  exact ⟨⟨fun i m => (EN.split (zs i m)).1, fun p => (hh p).1⟩,
    ⟨fun i m => (EN.split (zs i m)).2, fun p => (hh p).2⟩⟩

theorem stream_tens_iff {y : (∀ i, M i) → State G B} :
    L.Stream (fun p => x p ⊗ₑ y p) ↔ L.Stream x ∧ L.Stream y := by
  refine ⟨fun h => ?_, fun h => h.1.tens h.2⟩
  simpa only [split_tens] using h.split

theorem Stream.heat_fst (h : L.Stream z) (t : ℝ) :
    L.Stream (fun p => heat (.fst _ _) (z p) t) := by
  obtain ⟨zs, hz⟩ := h
  exact ⟨fun i m => heat (.fst _ _) (zs i m) (t * s.T i), fun p =>
    GeoULResults.heat_fstAt (F.lens.base A) (F.lens.base B) (hz p) (scaled_Tendsto t)⟩

theorem Stream.gradeAt (h : L.Stream z) (t : ℝ) :
    L.Stream (fun p => (gradeAt (z p) t).1) ∧ L.Stream (fun p => (gradeAt (z p) t).2) :=
  ⟨(h.heat_fst t).split.1.warm (-t), (h.heat_fst t).split.2⟩

variable [SortTheorem] [Control G] [Split G]

theorem stream_sort [EmMetricTheorem] {C : ALab F.kit}
    {u v : (∀ i, M i) → Em G C} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ p, u p ∈ Set.Icc (Em.c G C a) (Em.c G C b))
    (hv : ∀ p, v p ∈ Set.Icc (Em.c G C a) (Em.c G C b))
    (hx : L.Stream (fun p => (u p).state)) (hy : L.Stream (fun p => (v p).state)) :
    L.Stream (fun p => (u p ⊓ v p).state) ∧ L.Stream (fun p => (u p ⊔ v p).state) := by
  have H := ((hx.tens hy).push (ALab.Flag.diff C).coord).gradeAt (b-a)
  change L.Stream (fun p => (sortAt C (u p).state (v p).state _).1) ∧
    L.Stream (fun p => (sortAt C (u p).state (v p).state _).2) at H
  simpa only [fun p => sortAt_eq hab (u p) (v p) (hu p) (hv p)] using H

variable [Env] (L) (S : Socket G)

omit [SortTheorem] [GeoULResults L] in
/-- Internal predicate. -/
def Good (h : ℝ) {X : S.plan.rows} (u : (∀ i, M i) → Sb (S.W.dual h X)) : Prop :=
  L.Stream fun p => Em.state (S.W.read h (u p))

theorem sort_good (h : ℝ) {X : S.plan.rows}
    {u v : (∀ i, M i) → Sb (S.W.dual h X)}
    (hu : L.Good S h u) (hv : L.Good S h v) :
    L.Good S h (fun p => u p ⊓ v p) ∧ L.Good S h (fun p => u p ⊔ v p) := by
  unfold Good
  simp only [S.W.read_inf, S.W.read_sup]
  exact stream_sort (le_max_left 0 h)
    (fun p => ⟨(S.W.lens 0 h).anchor_le_read (u p), S.W.read_le h (u p)⟩)
    (fun p => ⟨(S.W.lens 0 h).anchor_le_read (v p), S.W.read_le h (v p)⟩) hu hv

/-- Horizontal path-internal category via Tracks. -/
@[implicit_reducible] def tracks (M : I → Type) : S.W.Tracks (∀ i, M i) where
  Good := L.Good S
  fixed _ _ _ := L.stream_const _
  inf h _ _ _ hu hv := (L.sort_good S h hu hv).1
  sup h _ _ _ hu hv := (L.sort_good S h hu hv).2
  prod_iff h _ _ u v := by
    unfold Good
    simp only [S.W.read_prodSb, emScene.pair]
    exact stream_tens_iff

theorem tracks_good_iff (h : ℝ) {C : ALab F.kit} (w : S.plan.Wire C)
    (u : (∀ i, M i) → Sb (S.W.eval h (S.box w))) :
    (L.tracks S M).Good h u ↔ L.Stream (fun p => (S.view h w (u p)).state) :=
  (stream_push_iff w.gate).symm

theorem tracks_range (h : ℝ) {C : ALab F.kit} (w : S.plan.Wire C) {X : S.W.HC}
    (f : Mor ((L.tracks S M).const X) ((L.tracks S M).const (S.box w))) :
    L.Stream (fun p => (S.view h w
      ((S.W.eval h).map (((L.tracks S M).path p).map f)).range).state) :=
  (L.tracks_good_iff S h w _).mp ((L.tracks S M).good_range h f)

theorem tracks_ker (h : ℝ) {C : ALab F.kit} (w : S.plan.Wire C) {X : S.W.HC}
    (f : Mor ((L.tracks S M).const (S.box w)) ((L.tracks S M).const X)) :
    L.Stream (fun p => (S.view h w
      ((S.W.eval h).map (((L.tracks S M).path p).map f)).ker).state) :=
  (L.tracks_good_iff S h w _).mp ((L.tracks S M).good_ker h f)

theorem tracks_arrow_iff {C D : ALab F.kit} (w : S.plan.Wire C) (v : S.plan.Wire D)
    (f : (∀ i, M i) → Mor (S.box w) (S.box v)) :
    (L.tracks S M).Arrow f ↔ ∀ h, L.Stream (fun p =>
      (S.view h (w.prod v) ((S.W.dual h).graphSb ((S.W.eval h).map (f p)))).state) :=
  ((L.tracks S M).arrow_iff f).trans
    (forall_congr' fun h => L.tracks_good_iff S h (w.prod v) _)

end OAI.NumberTheory.Langlands.EN.GeoUL
