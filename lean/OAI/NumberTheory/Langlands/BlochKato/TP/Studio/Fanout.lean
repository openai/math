module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderPalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop

/-!
# Star layouts

An internal API for the Catalyst part of TP. Here x is the hub axis,
s is the leaf set, y is a separate axis whose width is held negative,
and all other axes are nonnegative-width spectators.
Generally assumed in uses: x ≠ y and Panel.OK.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Layout of a finite star. -/
inductive Fanout (p : Panel K) (x y : ℕ) : Finset ℕ → Set (HD I K) → Prop
  | nil : Fanout p x y ∅ ∅
  | leaf {s J z} {E : HS I K} :
      Fanout p x y s J → x ≠ z → y ≠ z → z ∉ s → Laid I.all E → E.Familiar p.P →
        Fanout p x y (insert z s) (insert (seam x z E) J)

/-- Width and flatness conditions for a star layout. -/
structure Angle (p : Panel K) (x y : ℕ) (W : HB I) (s : Finset ℕ) (d : HD I K) : Prop where
  laid : Laid I.all d
  unary : d.2 = 0
  cool : (p.bed I).w d y = -(p.bed I).b y
  bound (i) : |(p.bed I).w d i| ≪ₙ W
  watch {i} : i ≠ x → i ≠ y → i ∉ s → 0 ≤ (p.bed I).w d i

variable {p : Panel K} {x y z : ℕ} {s : Finset ℕ} {J : Set (HD I K)}

namespace Fanout

lemma not_x (h : Fanout p x y s J) : x ∉ s := by
  induction h with
  | nil => simp
  | leaf _ hx _ _ _ _ ih => simp [hx, ih]

lemma not_y (h : Fanout p x y s J) : y ∉ s := by
  induction h with
  | nil => simp
  | leaf _ _ hy _ _ _ ih => simp [hy, ih]

lemma spread (h : Fanout p x y s J) : Spread I.all J := by
  induction h with
  | nil => exact .empty
  | leaf _ _ _ _ hl _ ih => exact .insert (hl.seam _ _) ih

lemma singleton {E : HS I K} (hx : x ≠ z) (hy : y ≠ z) (hl : Laid I.all E)
    (he : E.Familiar p.P) :
    Fanout p x y {z} {seam x z E} := by
  simpa using leaf (p := p) .nil hx hy (by simp) hl he

lemma find (h : Fanout p x y s J) (hz : z ∈ s) :
    ∃ E : HS I K, Laid I.all E ∧ E.Familiar p.P ∧ seam x z E ∈ J := by
  induction h with
  | nil => simp at hz
  | leaf _ _ _ _ hl he ih =>
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨_, hl, he, Set.mem_insert ..⟩
      · obtain ⟨E, h1, h2, h3⟩ := ih hz
        exact ⟨E, h1, h2, Set.mem_insert_of_mem _ h3⟩

end Fanout

namespace Angle

variable {d : HD I K} {W : HB I}

lemma mono (h : Angle p x y W s d) {W'} (hw : W ≪ₙ W') :
    Angle p x y W' s d where
  laid := h.laid
  unary := h.unary
  cool := h.cool
  bound i := (h.bound i).trans hw
  watch := h.watch

lemma enlarge (h : Angle p x y W s d) {t} (hst : s ⊆ t) :
    Angle p x y W t d :=
  ⟨h.laid, h.unary, h.cool, h.bound,
    fun a b c => h.watch a b (fun his => c (hst his))⟩

lemma drop (h : Angle p x y W (insert z s) d) (hz : 0 ≤ (p.bed I).w d z) :
    Angle p x y W s d := by
  refine ⟨h.laid, h.unary, h.cool, h.bound, ?_⟩
  intro i hx hy hi
  by_cases e : i = z
  · exact e ▸ hz
  exact h.watch hx hy (by simpa [e])

lemma adjust {a : HP I K} (h : Angle p x y W s d) (hy : y ≠ z)
    (hl : Laid I.all a) (hb : |a.width| ≪ₙ W)
    (hz : z ≠ x → z ∉ s → 0 ≤ (p.bed I).w d z + a.width) :
    Angle p x y W s (d + mark z a) := by
  refine ⟨h.laid.add (hl.mark _), ?_, ?_, ?_, ?_⟩
  · change d.2 + 0 = 0
    rw [h.unary, add_zero]
  · rw [Bed.w_add, Bed.shift_mark, Finsupp.single_eq_of_ne hy, add_zero]
    exact h.cool
  · intro i
    rw [Bed.w_add, Bed.shift_mark]
    by_cases e : i = z
    · rw [e, Finsupp.single_eq_same]
      exact (h.bound _).add_abs hb
    · rw [Finsupp.single_eq_of_ne e, add_zero]
      exact h.bound i
  · intro i hx hy hi
    rw [Bed.w_add, Bed.shift_mark]
    by_cases e : i = z
    · subst i
      rw [Finsupp.single_eq_same]
      exact hz hx hi
    · rw [Finsupp.single_eq_of_ne e, add_zero]
      exact h.watch hx hy hi

lemma adjust_axis {a : HP I K} (h : Angle p x y W s d) (hy : y ≠ z)
    (hz : z ∈ insert x s) (hl : Laid I.all a) (hb : |a.width| ≪ₙ W) :
    Angle p x y W s (d + mark z a) := by
  refine h.adjust hy hl hb fun hx hs => ?_
  simp [hx, hs] at hz

end Angle

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
