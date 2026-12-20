module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
public import Mathlib.Data.Finset.Sum

/-!
# Frames as words

A letter is either a single marker axis or a single auxiliary lane.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame

abbrev Letter (a : ℕ) := ℕ ⊕ Lane a

variable {a : ℕ} {b c : Frame a} {s t u : Finset (Letter a)}

def letters (b : Frame a) : Finset (Letter a) :=
  b.mark.disjSum b.slots

def decode (s : Finset (Letter a)) : Frame a :=
  ⟨s.toLeft, s.toRight⟩

@[simp] lemma letters_decode (s : Finset (Letter a)) : (decode s).letters = s :=
  Finset.toLeft_disjSum_toRight

@[simp] lemma decode_letters (b : Frame a) : decode b.letters = b :=
  Frame.ext Finset.toLeft_disjSum Finset.toRight_disjSum

@[simp] lemma letters_bot : (⊥ : Frame a).letters = ∅ := by simp [letters]
@[simp] lemma decode_empty : decode ∅ = (⊥ : Frame a) := letters_bot ▸ decode_letters ⊥

lemma letters_sup (b c : Frame a) : (b ⊔ c).letters = b.letters ∪ c.letters := by
  ext l; cases l <;> simp [letters]

lemma decode_union (s t : Finset (Letter a)) : decode (s ∪ t) = decode s ⊔ decode t :=
  Frame.ext Finset.toLeft_union Finset.toRight_union

lemma decode_inl (i) : decode {Sum.inl i} = Frame.mk (a := a) {i} ∅ := by
  ext : 2 <;> simp [decode]

lemma decode_inr (l : Lane a) : decode {Sum.inr l} = Frame.mk ∅ {l} := by
  ext : 2 <;> simp [decode]

lemma decode_mono (h : s ⊆ t) : decode s ≤ decode t :=
  ⟨Finset.toLeft_monotone h, Finset.toRight_monotone h⟩

lemma Apart.disjoint_letters (h : b.Apart c) : Disjoint b.letters c.letters := by
  rw [Finset.disjoint_left]
  rintro (i|l) <;> simp only [letters, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  · exact fun hi => Finset.disjoint_left.mp h.mark hi
  · exact fun hl => Finset.disjoint_left.mp h.slots hl

lemma apart_decode (hu : (decode u).Valid)
    (hs : s ⊆ u) (ht : t ⊆ u) (hd : Disjoint s t) :
    (decode s).Apart (decode t) := by
  have h := decode_mono hs
  have k := decode_mono ht
  refine ⟨hu.mono h, hu.mono k, ?_⟩
  rw [axes, axes, Finset.disjoint_union_left,
    Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨?_, hu.disj.mono h.1 (aux_mono k)⟩, (hu.disj.mono k.1 (aux_mono h)).symm,
    disjoint_μsupp.mpr ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)

lemma axes_decode_nonempty (i : Letter a) : (decode {i}).axes.Nonempty := by
  cases i
  · simp [decode_inl]
  · simp [decode_inr, μsupp_singleton]

lemma colors_decode (s : Finset (Letter a)) :
    (decode s).colors = ⋃ i ∈ s, (decode {i}).colors := by
  induction s using Finset.induction_on with
  | empty => simp [colors]
  | insert i _ _ ih =>
      rw [Finset.set_biUnion_insert, ← ih, Finset.insert_eq, decode_union]
      simp only [colors, axes_sup, Finset.coe_union, Set.image_union]

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
