module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color

/-!
# Frames for mixed horizontal systems

A frame describes a finite set of marker axes and a finite set of
auxiliary quartet blocks (`Lane`). Coordinates are in a common
pool indexed by natural numbers, with even indices for E. A valid
frame uses only E indices and has disjoint marker and auxiliary
axes. Joint constructions use frames that are apart (valid and
using disjoint axes).

`μ l j` is the auxiliary axis j in lane l. Fresh axes `ξ n` are
always available as markers. For instance the smallest relevant
mixed frame could be `⟨{ξ n}, {l}⟩`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

abbrev Lane (a : ℕ) := Fin a × ℕ

variable {a : ℕ}

/-- Auxiliary axis (`l.1` indexes the direction, `l.2` the copy). -/
def μ (l : Lane a) (j : Fin 4) : ℕ := 8 * Encodable.encode (l,j) + 2

/-- Fresh sequence of markers. -/
def ξ (n : ℕ) : ℕ := 8 * n

@[simp] lemma color_μ (l : Lane a) (j) : color (μ l j) = .E := by
  unfold μ color
  exact ite_eq_left (by omega)

@[simp] lemma color_ξ (n) : color (ξ n) = .E := by
  unfold ξ color
  exact ite_eq_left (by omega)

variable {l l' : Lane a} {j j' : Fin 4} {m n : ℕ} {s t : Finset (Lane a)}

@[simp] lemma μ_inj : μ l j = μ l' j' ↔ l = l' ∧ j = j' := by
  simp [μ, Encodable.encode_injective.eq_iff]

lemma μ_injective (l : Lane a) : Function.Injective (μ l) :=
  fun _ _ h => (μ_inj.mp h).2

@[simp] lemma ξ_inj : ξ m = ξ n ↔ m = n := by simp [ξ]

lemma ξ_injective : Function.Injective ξ := fun _ _ => ξ_inj.mp

@[simp] lemma ξ_ne_μ (n) (l : Lane a) (j) : ξ n ≠ μ l j := by
  unfold ξ μ; omega

@[simp] lemma μ_ne_ξ (l : Lane a) (j) (n) : μ l j ≠ ξ n := (ξ_ne_μ _ _ _).symm

/-- Auxiliary axes in a set of lanes. -/
def μsupp (s : Finset (Lane a)) : Finset ℕ :=
  s.biUnion fun l => Finset.univ.image (μ l)

lemma mem_μsupp : n ∈ μsupp s ↔ ∃ l ∈ s, ∃ j, μ l j = n := by
  simp [μsupp]

lemma μsupp_mono (h : s ⊆ t) : μsupp s ⊆ μsupp t :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

@[simp] lemma μsupp_empty : μsupp (a := a) ∅ = ∅ := by simp [μsupp]

@[simp] lemma μsupp_union (s t : Finset (Lane a)) :
    μsupp (s ∪ t) = μsupp s ∪ μsupp t :=
  Finset.union_biUnion

lemma μsupp_singleton (l : Lane a) : μsupp {l} = Finset.univ.image (μ l) := by
  simp [μsupp]

lemma color_μsupp (h : n ∈ μsupp s) : color n = .E := by
  obtain ⟨_, -, _, rfl⟩ := mem_μsupp.mp h
  exact color_μ ..

@[simp] lemma μ_mem_μsupp : μ l j ∈ μsupp s ↔ l ∈ s := by
  simp [mem_μsupp]

@[simp] lemma ξ_notMem_μsupp (n) (s : Finset (Lane a)) : ξ n ∉ μsupp s := by
  simp [mem_μsupp]

@[simp] lemma disjoint_μsupp : Disjoint (μsupp s) (μsupp t) ↔ Disjoint s t := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h l hs ht
    exact h (μ_mem_μsupp (j := 0) |>.mpr hs) (μ_mem_μsupp.mpr ht)
  · intro h n hs ht
    obtain ⟨l, hl, j, rfl⟩ := mem_μsupp.mp hs
    exact h hl (μ_mem_μsupp.mp ht)

/-- Marker and auxiliary frames. -/
@[ext] structure Frame (a : ℕ) where
  mark : Finset ℕ
  slots : Finset (Lane a)
deriving DecidableEq

namespace Frame

variable {b c d e : Frame a}

instance : SemilatticeSup (Frame a) where
  le b c := b.mark ⊆ c.mark ∧ b.slots ⊆ c.slots
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Frame.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)
  sup b c := ⟨b.mark ∪ c.mark, b.slots ∪ c.slots⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h k := ⟨sup_le h.1 k.1, sup_le h.2 k.2⟩

instance : OrderBot (Frame a) where
  bot := ⟨∅, ∅⟩
  bot_le _ := ⟨bot_le, bot_le⟩

lemma le_iff : b ≤ c ↔ b.mark ⊆ c.mark ∧ b.slots ⊆ c.slots := Iff.rfl

@[simp] lemma mark_sup (b c : Frame a) : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
@[simp] lemma slots_sup (b c : Frame a) : (b ⊔ c).slots = b.slots ∪ c.slots := rfl
@[simp] lemma mark_bot : (⊥ : Frame a).mark = ∅ := rfl
@[simp] lemma slots_bot : (⊥ : Frame a).slots = ∅ := rfl

/-- Auxiliary axes. -/
def aux (b : Frame a) := μsupp b.slots

/-- All axes. -/
def axes (b : Frame a) := b.mark ∪ b.aux

lemma mark_sub (b : Frame a) : b.mark ⊆ b.axes := Finset.subset_union_left
lemma aux_sub (b : Frame a) : b.aux ⊆ b.axes := Finset.subset_union_right

lemma aux_mono (h : b ≤ c) : b.aux ⊆ c.aux := μsupp_mono h.2
lemma axes_mono (h : b ≤ c) : b.axes ⊆ c.axes := Finset.union_subset_union h.1 (aux_mono h)

@[simp] lemma aux_mk (I s) : (mk (a := a) I s).aux = μsupp s := rfl
@[simp] lemma axes_mk (I s) : (mk (a := a) I s).axes = I ∪ μsupp s := rfl

@[simp] lemma aux_sup (b c : Frame a) : (b ⊔ c).aux = b.aux ∪ c.aux := μsupp_union ..
@[simp] lemma axes_sup (b c : Frame a) : (b ⊔ c).axes = b.axes ∪ c.axes := by
  simp only [axes, mark_sup, aux_sup]
  ac_rfl

@[simp] lemma aux_bot : (⊥ : Frame a).aux = ∅ := μsupp_empty
@[simp] lemma axes_bot : (⊥ : Frame a).axes = ∅ := by simp [axes]

@[simp] lemma μ_mem_aux : μ l j ∈ b.aux ↔ l ∈ b.slots := μ_mem_μsupp

@[simp] lemma ξ_notMem_aux (n) (b : Frame a) : ξ n ∉ b.aux := ξ_notMem_μsupp _ _

lemma color_aux (h : n ∈ b.aux) : color n = .E := color_μsupp h

/-- Frames usable in the mixed system. -/
structure Valid (b : Frame a) : Prop where
  color_mark : ∀ i ∈ b.mark, color i = .E
  disj : Disjoint b.mark b.aux

lemma Valid.color_axes (h : b.Valid) (i) (hi : i ∈ b.axes) : color i = .E :=
  (Finset.mem_union.mp hi).elim (h.color_mark i) color_aux

lemma Valid.mono (h : b.Valid) (hc : c ≤ b) : c.Valid :=
  ⟨fun i hi => h.color_mark i (hc.1 hi), h.disj.mono hc.1 (aux_mono hc)⟩

@[simp] lemma valid_mk {I} :
    (mk I s).Valid ↔ (∀ i ∈ I, color i = .E) ∧ Disjoint I (μsupp s) :=
  ⟨fun h => ⟨h.color_mark, h.disj⟩, fun h => ⟨h.1,h.2⟩⟩

@[simp] lemma valid_bot : (⊥ : Frame a).Valid := by
  change (mk ∅ ∅).Valid
  simp

/-- Apart frames, for split tensor assertions. -/
structure Apart (b c : Frame a) : Prop where
  left : b.Valid
  right : c.Valid
  disj : Disjoint b.axes c.axes

lemma apart_iff : b.Apart c ↔ b.Valid ∧ c.Valid ∧ Disjoint b.axes c.axes :=
  ⟨fun h => ⟨h.left,h.right,h.disj⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma Apart.symm (h : b.Apart c) : c.Apart b :=
  ⟨h.right,h.left,h.disj.symm⟩

lemma Apart.mono (h : b.Apart c) (hd : d ≤ b) (he : e ≤ c) : d.Apart e :=
  ⟨h.left.mono hd, h.right.mono he, h.disj.mono (axes_mono hd) (axes_mono he)⟩

lemma Apart.mark (h : b.Apart c) : Disjoint b.mark c.mark :=
  h.disj.mono b.mark_sub c.mark_sub

lemma Apart.aux (h : b.Apart c) : Disjoint b.aux c.aux :=
  h.disj.mono b.aux_sub c.aux_sub

lemma Apart.slots (h : b.Apart c) : Disjoint b.slots c.slots :=
  disjoint_μsupp.mp h.aux

lemma Apart.valid (h : b.Apart c) : (b ⊔ c).Valid := by
  refine ⟨fun i hi =>
    (Finset.mem_union.mp hi).elim (h.left.color_mark i) (h.right.color_mark i), ?_⟩
  rw [mark_sup, aux_sup]
  exact (h.left.disj.sup_right (h.disj.mono b.mark_sub c.aux_sub)).sup_left
    ((h.disj.symm.mono c.mark_sub b.aux_sub).sup_right h.right.disj)

lemma Apart.sup_left (h : b.Apart c) (k : b.Apart d) (l : c.Apart d) :
    (b ⊔ c).Apart d :=
  ⟨h.valid, k.right, (axes_sup ..).symm ▸ k.disj.sup_left l.disj⟩

lemma Apart.sup_right (h : b.Apart c) (k : b.Apart d) (l : c.Apart d) :
    b.Apart (c ⊔ d) :=
  (l.sup_left h.symm k.symm).symm

@[simp] lemma apart_bot : b.Apart ⊥ ↔ b.Valid := by simp [apart_iff]
@[simp] lemma bot_apart : Apart ⊥ b ↔ b.Valid := by simp [apart_iff]

lemma split (b : Frame a) : mk b.mark ∅ ⊔ mk ∅ b.slots = b :=
  Frame.ext (by simp) (by simp)

lemma Valid.split (h : b.Valid) : (Frame.mk b.mark ∅).Apart (Frame.mk ∅ b.slots) := by
  simpa [apart_iff, aux] using (show (∀ i ∈ b.mark, color i = .E) ∧ Disjoint b.mark b.aux
    from ⟨h.color_mark,h.disj⟩)

/-- Frame of one marker (indexed by `ξ`) and one lane. -/
def unary (n : ℕ) (l : Lane a) : Frame a := ⟨{ξ n}, {l}⟩

@[simp] lemma mark_unary (n) (l : Lane a) : (unary n l).mark = {ξ n} := rfl
@[simp] lemma slots_unary (n) (l : Lane a) : (unary n l).slots = {l} := rfl

@[simp] lemma valid_unary (n) (l : Lane a) : (unary n l).Valid := by
  simp [unary]

@[simp] lemma apart_unary : (unary m l).Apart (unary n l') ↔ m ≠ n ∧ l ≠ l' := by
  simp only [apart_iff, valid_unary, true_and]
  rw [axes, axes, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right]
  simp [aux]

section
variable {ι : Type*} {s : Finset ι} {f : ι → Frame a}

lemma mark_finset_sup :
    (s.sup f).mark = s.biUnion fun i => (f i).mark := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, mark_sup, ih, Finset.biUnion_insert]

lemma slots_finset_sup :
    (s.sup f).slots = s.biUnion fun i => (f i).slots := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, slots_sup, ih, Finset.biUnion_insert]

lemma aux_finset_sup :
    (s.sup f).aux = s.biUnion fun i => (f i).aux := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, aux_sup, ih, Finset.biUnion_insert]

lemma axes_finset_sup :
    (s.sup f).axes = s.biUnion fun i => (f i).axes := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih => rw [Finset.sup_insert, axes_sup, ih, Finset.biUnion_insert]

lemma valid_finset_sup (hv : ∀ i ∈ s, (f i).Valid)
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) : (s.sup f).Valid := by
  constructor
  · rw [mark_finset_sup]
    intro n hn
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hn
    exact (hv i hi).color_mark n h
  · rw [mark_finset_sup, aux_finset_sup, Finset.disjoint_biUnion_left]
    intro i hi
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    by_cases he : i = j
    · subst j; exact (hv i hi).disj
    exact (hd hi hj he).disj.mono (f i).mark_sub (f j).aux_sub

lemma apart_finset_sup (hb : b.Valid) (hv : ∀ i ∈ s, b.Apart (f i))
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) : b.Apart (s.sup f) := by
  refine ⟨hb, valid_finset_sup (fun i hi => (hv i hi).right) hd, ?_⟩
  rw [axes_finset_sup, Finset.disjoint_biUnion_right]
  exact fun i hi => (hv i hi).disj

end

end Frame
end OAI.NumberTheory.BSD.RADCOM.Mix
