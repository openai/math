module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Preliminary
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.Mix.Letters
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct

/-!
# Extending a seed to the preliminary stage

Apply the word service, with marker frames the prescribed downset
of words to preserve; besides this downset the service preserves
singleton words (so the auxiliary lane pens). Strict words realize
exterior products on all partitions of each frame; thus domains
follow inductively from the mixed-domain hull calculation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet OAI.NumberTheory.BSD.RADCOM.Mix.Frame

variable {T : Tower} [T.Bridge] {W : Coh} [W.Coords] {a : ℕ}

namespace Seed

/-- Desired support and domain. -/
structure Shape (b : Frame a) (F : Pen T W.C) : Prop where
  supp : F.supp = b.axes
  dom : F.dom = b.dom

/-- Laws at one frame. -/
structure AtFrame (b : Frame a) (F : Pen T W.C) : Prop extends Shape b F where
  ex : F.Ex
  linear : F.Linear
  bundle : F.All W.Bundle
  colors : F.Colors b.colors

omit [T.Bridge] [W.Coords] in
lemma Shape.mul {b c : Frame a} {F G H : Pen T W.C}
    (h : Shape b F) (k : Shape c G)
    (hd : b.Apart c) (p : H.Product F G) : Shape (b ⊔ c) H where
  supp := by rw [p.supp, h.supp, k.supp, axes_sup]
  dom := by rw [p.dom, h.supp, k.supp, h.dom, k.dom, hd.dom]

omit [T.Bridge] [W.Coords] in
lemma Shape.nonempty {b : Frame a} {F : Pen T W.C} (h : Shape b F) : F.dom.Nonempty :=
  h.dom.symm ▸ (mixedDom.cofinal _ _ _).nonempty

def pre (A : Lane a → Pen T W.C) (b : Frame a) : Pen T W.C :=
  if h : b.slots.Nonempty then A h.choose else W.marker T b.mark

variable {A : Lane a → Pen T W.C} {b c : Frame a}

lemma pre_lane (A) (l : Lane a) :
    pre (T := T) (W := W) A ⟨∅,{l}⟩ = A l := by
  have h := Finset.singleton_nonempty l
  rw [pre, dite_eq_left h, Finset.mem_singleton.mp h.choose_spec]

lemma pre_mark (A : Lane a → Pen T W.C) (he : b.slots = ∅) :
    pre A b = W.marker T b.mark :=
  dite_eq_right (by simp [he])

def ink (i : Letter a) : Set ℝ := (decode {i}).colors

def inputPen (A : Lane a → Pen T W.C) (s : Finset (Letter a)) :=
  pre A (decode s)

def pens (A : Lane a → Pen T W.C) (b : Frame a) :=
  Pen.word (inputPen A) ink b.letters

variable [T.Laws] [T.Levels] [Coh.MarkerAPI]

lemma pre_at_mark (A : Lane a → Pen T W.C) (he : b.slots = ∅) :
    AtFrame b (pre A b) := by
  have hx : b.aux = ∅ := by simp [aux, he]
  have ha : b.axes = b.mark := by simp [axes,hx]
  rw [pre_mark _ he]
  have h := W.marker_pd T b.mark
  refine ⟨⟨ha.symm, by rw [Frame.dom,hx,mixedDom.empty_right_zero,h.dom]⟩, h.toEx, h.toLinear,
    fun _ hq => (W.neutral_horiz T.E hq).bundle, ?_⟩
  rw [Frame.colors, ha]
  exact fun _ hq => W.colors_horiz T.E hq

lemma pre_unit (A : Lane a → Pen T W.C) : (inputPen A ∅).IsOne := by
  rw [inputPen, decode_empty, pre_mark _ rfl]
  exact W.marker_isOne T

lemma singleton (h : Seed A) (i : Letter a) :
    AtFrame (decode {i}) (inputPen A {i}) := by
  unfold inputPen
  cases i with
  | inl => rw [decode_inl]; exact pre_at_mark A rfl
  | inr l =>
      rw [decode_inr, pre_lane]
      exact ⟨⟨by simp [h.supp], (h.dom l).trans (Frame.dom_aux (b := ⟨∅,{l}⟩) rfl).symm⟩,
        h.ex l, h.linear l, h.bundle l,
        by simpa [Pen.Colors, Frame.colors] using h.colors l⟩

variable {S : Finset (Letter a)}

lemma input (h : Seed A) (hv : (decode S).Valid) :
    Pen.WordInput (inputPen A) ink S W.Bundle where
  closed := ⟨Pen.bundle_kClosed W, W.bundle_one, Coh.Bundle.mul, Coh.Bundle.flat⟩
  unit := pre_unit A
  ex _ := (h.singleton _).ex
  linear _ := (h.singleton _).linear
  valued _ := (h.singleton _).bundle
  nonempty _ := (h.singleton _).nonempty
  colors _ := (h.singleton _).colors
  ink _ := (axes_decode_nonempty _).to_set.image _
  disjoint hi hj ne := by
    rw [(h.singleton _).supp, (h.singleton _).supp]
    exact (apart_decode hv (Finset.singleton_subset_iff.mpr hi)
      (Finset.singleton_subset_iff.mpr hj) (by simpa)).disj
  separate hi hj ne :=
    (apart_decode hv (Finset.singleton_subset_iff.mpr hi)
      (Finset.singleton_subset_iff.mpr hj) (by simpa)).colors

lemma pre_strict (A : Lane a → Pen T W.C)
    (hv : (decode S).Valid) (he : (decode S).slots = ∅) :
    Pen.StrictOn (inputPen A) ink S := by
  have em {s} (hs : s ⊆ S) : (decode s).slots = ∅ :=
    le_bot_iff.mp ((decode_mono hs).2.trans he.le)
  refine ⟨pre_unit A, fun hs => (pre_at_mark A (em hs)).ex,
    fun hs => (pre_at_mark A (em hs)).linear, ?_, ?_⟩
  · intro s hs
    unfold ink
    rw [← colors_decode]
    exact (pre_at_mark A (em hs)).colors

  · intro s t hs ht hd
    unfold inputPen
    rw [pre_mark _ (em (Finset.union_subset hs ht)), pre_mark _ (em hs), pre_mark _ (em ht),
      decode_union, mark_sup]
    exact W.marker_product T (apart_decode hv hs ht hd).mark

variable [Pen.WordService]

lemma pens_at (h : Seed A) (hb : b.Valid) : AtFrame b (pens A b) := by
  suffices ∀ S, (decode S).Valid →
      AtFrame (decode S) (Pen.word (inputPen A) ink S) by
    simpa [pens] using this b.letters (by simpa)
  intro S hv
  have i := h.input hv
  have r := i.word_strict
  refine ⟨?_, r.ex le_rfl, r.linear le_rfl, i.word_valued,
    by rw [colors_decode]; exact r.colors le_rfl⟩
  refine r.induction (fun s => Shape (decode s)) ?_ ?_ ?_ le_rfl
  · rw [Pen.word_empty, inputPen, decode_empty]
    exact (pre_at_mark A (b := ⊥) rfl).toShape
  · intro i _
    rw [Pen.word_singleton]
    exact (h.singleton i).toShape
  · intro s t hs ht hd p sh th
    rw [decode_union]; exact sh.mul th (apart_decode hv hs ht hd) p

lemma product (h : Seed A) (hd : b.Apart c) :
    (pens A (b ⊔ c)).Product (pens A b) (pens A c) := by
  have hv : (decode (b.letters ∪ c.letters)).Valid := by
    simpa [decode_union] using hd.valid
  unfold pens
  rw [letters_sup]
  exact (h.input hv).word_strict.product Finset.subset_union_left Finset.subset_union_right
    hd.disjoint_letters

lemma marker (h : Seed A) (hb : b.Valid) (he : b.slots = ∅) :
    pens A b = W.marker T b.mark := by
  have hv : (decode b.letters).Valid := by simpa
  rw [pens, (h.input hv).word_fixed (pre_strict A hv (by simpa)),
    inputPen, decode_letters, pre_mark _ he]

lemma mem (h : Seed A) {Q} (hq : b.OK Q) : Q ∈ (pens A b).dom :=
  (h.pens_at hq.valid).dom.symm ▸ hq.dom

def initial (A : Lane a → Pen T W.C) : Mix T W a where
  pen := pens A
  act b Q R _ := (W.η.ob ((pens A b).obj Q)).zero (W.η.ob ((pens A b).obj R))
  act_typed _ _ _ _ := by wt

lemma preliminary (h : Seed A) : (initial A).Preliminary where
  supp hb := (h.pens_at hb).supp
  dom hb := (h.pens_at hb).dom
  ex hb := (h.pens_at hb).ex
  bundle hq := (h.pens_at hq.valid).bundle (h.mem hq)
  colors hq := (h.pens_at hq.valid).colors (h.mem hq)
  unit := by
    change (pens A ⊥).obj 0 = _
    rw [h.marker valid_bot rfl]
    exact W.horiz_zero T.E
  obj_add hd hq hr := (h.product hd).obj (h.mem hq) (h.mem hr)
  map_mul hd hq hq' hr hr' :=
    (h.product hd).map (h.mem hq) (h.mem hq') (h.mem hr) (h.mem hr')
  linear hb := (h.pens_at hb).linear
  front _ hb := h.marker hb.apart.left rfl

public theorem exists_preliminary (h : Seed A) :
    ∃ M : Mix T W a, M.Preliminary ∧ ∀ l, M.pen ⟨∅,{l}⟩ = A l := by
  refine ⟨_, h.preliminary, fun l => ?_⟩
  change pens A _ = _
  rw [← decode_inr, pens, letters_decode, Pen.word_singleton, inputPen, decode_inr, pre_lane]

end Seed
end OAI.NumberTheory.BSD.RADCOM.Mix
