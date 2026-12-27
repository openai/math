module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tree

/-!
# Validity of a wire layout

Soundness and threshold tests locally in a window. We also give
a criterion using these tests for the global validity of wire data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
open _root_.CategoryTheory CategoryTheory Limits Log

namespace WX.WireBox

variable {C : Context} {W V : WX C}

/-- Validity tests in this window. -/
structure Valid (x : W.WireBox) : Prop where
  blank : x.base.Blank
  high : ∀ a, x.High a → Concentrated x.base.slot (x.boxE a).d
  low : ∀ a, x.Low a → IsZero (x.boxE a).sec
  band : ∀ v k l, (x.boxB v k l).Sound

variable {x : W.WireBox}

theorem Valid.soundE (h : x.Valid) {a} (ha : x.High a) : (x.boxE a).Sound :=
  ⟨h.blank,h.high a ha⟩

theorem Valid.same (h : x.Valid) {y} (e : (Step.refl W).MatchWire x y) :
    y.Valid := by
  have c : x.ceil = y.ceil := e.ceil
  have f : x.floor = y.floor := e.floor
  have E (a) : (x.boxE a).Same (y.boxE a) := Box.Same.refl_iff.mp (e.boxE a)
  refine ⟨h.blank.same (Box.Same.refl_iff.mp e.base).toSame, ?_, ?_, ?_⟩
  · intro a ha
    exact ((h.soundE (by unfold High; rw [c]; exact ha)).same (E a)).conc
  · intro a ha
    exact Box.isZero_same (E a) (h.low a (by unfold Low; rw [f]; exact ha))
  · intro v k l
    exact (h.band v k l).same (Box.Same.refl_iff.mp (e.boxB v k l))

/-- Valid also after any reindexing step. -/
def Stable (x : W.WireBox) : Prop :=
  ∀ {V : WX C} (s : W.Step V), (s.wireBox x).Valid

lemma Stable.valid (h : x.Stable) : x.Valid := by
  simpa only [Step.refl_wireBox] using h (Step.refl W)

lemma Stable.along (h : x.Stable) {s : W.Step V} {y} (e : s.MatchWire x y) : y.Valid := by
  apply (h s).same
  refine ⟨Box.Same.refl_iff.mpr ((Box.Same.match_iff ..).mp e.base),e.root,e.ceil,e.floor⟩

lemma Stable.step (h : x.Stable) {s : W.Step V} {y} (e : s.MatchWire x y) : y.Stable := by
  intro _ t
  exact h.along (e.trans (t.match_wireBox _))


/-- A layout recording a family of wires. -/
structure Records (x : W.WireBox) (X : W.α → TreeWire C) : Prop extends
    x.Shows (fun i => (X i).toTreeWireData) where
  valid : x.Valid
  wires : ∀ i, (X i).Valid

lemma Records.step {X : W.α → TreeWire C} (h : x.Records X)
    {s : W.Step V} {y} (e : s.MatchWire x y) (hy : y.Valid) :
    y.Records (fun j => X (s.r j)) :=
  ⟨e.shows h.toShows,hy,fun _ => h.wires _⟩

end WX.WireBox


namespace TreeWireData

variable {C : Context} {X : TreeWireData} {W : WX C}

/-- Global validity criterion. -/
theorem valid (hb : C.Block X.support)
    (h : ∀ {W : WX C} {i}, W.Covers X.support i →
      ∃ x : W.WireBox, x.Shows (fun _ => X) ∧ x.Valid) :
    X.Valid C := by
  obtain ⟨b,g,_⟩ := h (WX.covers_basis hb)
  refine ⟨hb,?_,?_,?_,?_,?_⟩
  · simpa only [g.addr,WX.range_basis] using b.base.fits ()
  · apply (WX.range_basis hb).le
    exact ⟨_,g.root ()⟩
  · intro a ha
    apply TCell.good_of_exists hb
    intro W i c
    obtain ⟨x,e,hx⟩ := h c
    exact ⟨_,e.addrE i (Ctrl.const _ a),hx.soundE ((e.high _).mpr fun _ => ha)⟩
  · intro a ha
    apply TCell.dark_of_exists
    intro W i c
    obtain ⟨x,e,hx⟩ := h c
    exact ⟨_,e.addrE i (Ctrl.const _ a),hx.blank,hx.low _ ((e.low _).mpr fun _ => ha)⟩
  · intro v k l
    apply TCell.good_of_exists hb
    intro W i c
    obtain ⟨x,e,hx⟩ := h c
    exact ⟨_,e.addrB i (Places.const _ v) (Ctrl.const _ k) (Ctrl.const _ l),hx.band ..⟩


lemma Valid.valid_box (h : X.Valid C) {i} (c : W.Covers X.support i)
    {x : W.WireBox} (e : x.Shows (fun _ => X)) : x.Valid := by
  have b (v k l) : (x.boxB v k l).Sound :=
    (h.band ..).sound c (e.addrB i v k l)
  exact {
    blank := (b (Places.const _ .two) 0 0).blank.tail
    high := fun a ha => ((h.high _ ((e.high a).mp ha i)).sound c (e.addrE i a)).conc
    low := fun a ha => ((TCell.dark_iff ..).mp (h.low _ ((e.low a).mp ha i))
      c _ (e.addrE i a)).2
    band := b }

lemma Valid.exists_box (h : X.Valid C) {i} (c : W.Covers X.support i) :
    ∃ x : W.WireBox, x.Shows (fun _ => X) ∧ x.Valid := by
  obtain ⟨x,e⟩ := c.wireBox h.fits h.root
  exact ⟨x,e,h.valid_box c e⟩

end TreeWireData


open Filter

namespace TreeWire.Valid

variable {C : Context} {X : TreeWire C} {W : WX C}

lemma records (h : X.Valid) {i} (c : W.Covers X.support i)
    {x : W.WireBox} (e : x.Shows (fun _ => X.toTreeWireData)) :
    x.Records (fun _ => X) :=
  ⟨e,h.data.valid_box c e, fun _ => h⟩

lemma exists_records (h : X.Valid) {i} (c : W.Covers X.support i) :
    ∃ x : W.WireBox, x.Records (fun _ => X) := by
  obtain ⟨x,e,_⟩ := h.data.exists_box c
  exact ⟨x,h.records c e⟩

lemma eventually (h : X.Valid) :
    ∀ᶠ v in C.large, ∃ x : v.w.WireBox, x.Records (fun _ => X) :=
  h.block.eventually (fun _ _ c => h.exists_records c)

end TreeWire.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
