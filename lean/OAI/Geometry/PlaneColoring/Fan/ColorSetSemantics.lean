module
public import OAI.Geometry.PlaneColoring.Cover.LiveInterfaceGraph

public import OAI.Geometry.PlaneColoring.Fan.Model.ProofView
public import OAI.Geometry.PlaneColoring.Fan.Schema.Vertex

/-! # Color-set semantics -/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan

variable {p q : Mask} {a b : C}

lemma palette_or (p q : Mask) : palette (p ||| q) = palette p ∪ palette q := paletteOf_or ..
lemma palette_and (p q : Mask) : palette (p &&& q) = palette p ∩ palette q := paletteOf_and ..
lemma palette_not (p : Mask) : palette (~~~p) = (palette p)ᶜ := paletteOf_not ..

lemma palette_nonempty (hp : p ≠ 0) : (palette p).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun e => hp (palette_injective (e.trans paletteOf_zero.symm))

lemma card_mask (p : Palette) : (mask p).card.toNat = p.card := by
  rw [← palette_card, palette_mask]

lemma palette_two : (palette p).card = 2 ↔ p.card = 2 := by
  rw [palette_card, ← BitVec.toNat_inj]; rfl

lemma card_add (p : Mask) (k : C) :
    (p.card + k).toNat ≤ (palette p).card + k.toNat := by
  rw [BitVec.toNat_add, palette_card]; exact Nat.mod_le ..

lemma cast_add_one (ha : a ≤ 6) : (a + 1).toNat = a.toNat + 1 := by revert a; decide +kernel

lemma codeC_ne {x : Color} (h : x ≠ color a) : codeC x ≠ a := by
  rintro rfl; simp at h

lemma has_codeC {x : Color} : p.has (codeC x) = true ↔ x ∈ palette p := by
  rw [Mask.has_iff, and_iff_right (codeC_lt x), color_codeC]

namespace Schema

lemma VPair.ne (h : VPair a b) : color a ≠ color b :=
  fun e => h.2.2 ((codeC_color h.1).symm.trans ((congrArg codeC e).trans (codeC_color h.2.1)))

lemma VPair.pair_eq (h : VPair a b) : palette (pair a b) = {color a,color b} :=
  palette_pair h.1 h.2.1

lemma one_more {x : Color} (ha : a < 6) (h : x ≠ color a) : VPair a (codeC x) :=
  ⟨ha,codeC_lt _,(codeC_ne h).symm⟩

variable {P : C → Prop}

lemma AnyColor.intro (x : Color) (h : P (codeC x)) : AnyColor P := ⟨_,codeC_lt _,h⟩

lemma AnyOther.intro (x : Color) (ne : x ≠ color a) (h : P (codeC x)) : AnyOther a P :=
  ⟨_,⟨codeC_lt _,codeC_ne ne⟩,h⟩

lemma Hits.intro (x : Color) (hx : x ∈ palette p) (h : P (codeC x)) : Hits p P :=
  ⟨_,has_codeC.mpr hx,h⟩

lemma Contains.use (h : Contains p P) {x} (hx : x ∈ palette p) : P (codeC x) :=
  h _ (has_codeC.mpr hx)

lemma Within.mem (h : Within p P) {x} (hx : P (codeC x)) : x ∈ palette p := by
  by_contra hn
  exact h (.intro x (by rwa [palette_not, Finset.mem_compl]) hx)

variable {m : Palette}

lemma Contains.sub (h : Contains p fun a => color a ∈ m) : palette p ⊆ m :=
  fun _ hx => by simpa using h.use hx

lemma Within.sub (h : Within p fun a => color a ∈ m) : m ⊆ palette p :=
  fun _ hx => h.mem (by simpa)

lemma Exactly.eq (h : Exactly p fun a => color a ∈ m) : palette p = m :=
  h.1.sub.antisymm h.2.sub

lemma Bipartite.use {E} (h : Bipartite p q E) {x y}
    (hx : x ∈ palette p) (hy : y ∈ palette q) (ne : x ≠ y) : E (mask {x,y}) := by
  refine h _ ⟨palette_two.mp ?_, ?_, ?_⟩
  · simp [ne]
  · intro e
    have hw : Disjoint (palette p) (palette (mask {x,y})) := paletteOf_disjoint.mpr e
    rw [palette_mask] at hw
    exact Finset.disjoint_left.mp hw hx (by simp)
  · intro e
    have hw : Disjoint (palette q) (palette (mask {x,y})) := paletteOf_disjoint.mpr e
    rw [palette_mask] at hw
    exact Finset.disjoint_left.mp hw hy (by simp)

end Schema

lemma PairHas.card {p r} (h : PairHas p r) : p.card = 2 := by
  obtain ⟨x,y,ne,rfl,_⟩ := h; simp [ne]

lemma PairHas.get {p r} (h : PairHas p r) (hs : ∀ ⦃a b⦄, r a b → r b a)
    {x y} (e : p = {x,y}) : r x y := by
  obtain ⟨a,b,ne,rfl,hr⟩ := h
  have ha : a ∈ ({x,y} : Palette) := by rw [← e]; simp
  have hb : b ∈ ({x,y} : Palette) := by rw [← e]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact hr | exact hs hr

variable {H : Cover} {w : ℂ}

lemma PairHas.getEdge {p} (h : PairHas p (H.Edge w))
    {x y} (e : p = {x,y}) : H.Edge w x y :=
  h.get (fun _ _ hr => hr.symm) e

lemma PairHas.getR {p} (h : PairHas p (H.R w))
    {x y} (e : p = {x,y}) : H.R w x y :=
  h.get (fun _ _ hr => hr.symm) e

lemma PairHas.getO {p} (h : PairHas p (H.O w))
    {x y} (e : p = {x,y}) : H.O w x y :=
  h.get (fun _ _ hr => hr.symm) e

end OAI.Geometry.PlaneColoring.Fan
