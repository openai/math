module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Magazine

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Brick
public import OAI.NumberTheory.Langlands.Ctx.ShapeSplit

/-!
# Tensor layouts for stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Ctx

/-- Widths of passive slots and chips, with one color (sector scale and label) per axis. -/
@[ext] structure Line {Color : Type} (σ : Color → Cartridge) (I C : Type) where
  w : Shape I
  v : Magazine C
  shade : I → Color

abbrev ExceptOne {I : Type} (i : I) := {j // j ≠ i}

namespace Line

lemma layout_exists (J : Type) [Finite J] : ∃ s : Langlands.Shape, Nonempty (J ≃ s.pos) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e h => obtain ⟨s,⟨f⟩⟩ := h; exact ⟨s,⟨e.symm.trans f⟩⟩
  | h_empty => exact ⟨.one, ⟨Equiv.equivOfIsEmpty _ Empty⟩⟩
  | h_option h =>
    obtain ⟨s,⟨f⟩⟩ := h
    exact ⟨s.pair .leaf,⟨(Equiv.optionEquivSumPUnit _).trans (f.sumCongr (.refl _))⟩⟩

def schema (J : Type) [Finite J] := (layout_exists J).choose

def idx (J : Type) [Finite J] : J ≃ (schema J).pos :=
  Classical.choice (layout_exists J).choose_spec

variable {Color : Type} {σ : Color → Cartridge} {I C : Type} (l : Line σ I C)

def erase (i : I) : Line σ (ExceptOne i) C := ⟨l.w.restrict Subtype.val,l.v,l.shade ∘ Subtype.val⟩

abbrev size (i : I) := (σ (l.shade i)).slot (l.w i)

def lab : I ⊕ C → Cartridge := Sum.elim l.size l.v.label

variable [Finite I] [Finite C]

def ctx : Ctx Cartridge := ⟨schema (I ⊕ C), l.lab ∘ (idx (I ⊕ C)).symm⟩

def coords : I ⊕ C ≃ l.ctx.pos := idx (I ⊕ C)

lemma label (a) : l.ctx.lab (l.coords a) = l.lab a :=
  congrArg l.lab ((idx (I ⊕ C)).symm_apply_apply _)

lemma pos (hσ : ∀ e, 0 < (σ e).width) (a) : 0 < (l.ctx.lab a).width := by
  obtain ⟨i,rfl⟩ := l.coords.surjective a
  rw [label]
  cases i
  · exact mul_pos (hσ _) (l.w.pos _)
  · exact l.v.pos _

def lane (i : I) : (leaf (l.size i)).Emb l.ctx :=
  ⟨fun _ => l.coords (.inl i), fun _ _ _ => rfl, fun _ => l.label _⟩

def car (c : C) : (leaf (l.v.label c)).Emb l.ctx :=
  ⟨fun _ => l.coords (.inr c), fun _ _ _ => rfl, fun _ => l.label _⟩

def both (i : I) (c : C) : ((leaf (l.v.label c)).pair (leaf (l.size i))).Emb l.ctx :=
  (l.car c).join (l.lane i) (fun _ _ e => by cases l.coords.injective e)

lemma both_left (i c) : (Emb.inl ..).trans (l.both i c) = l.car c := rfl
lemma both_right (i c) : (Emb.inr ..).trans (l.both i c) = l.lane i := rfl

section

variable {J D : Type} [Finite J] [Finite D] (m : Line σ J D)
  (f : I ↪ J) (g : C ↪ D) (hw : ∀ i, m.w (f i) = l.w i) (hv : ∀ c, m.v.label (g c) = l.v.label c)
    (hs : ∀ i, m.shade (f i) = l.shade i)

omit [Finite I] [Finite C] [Finite J] [Finite D] in
include hw hv hs in
lemma labels (a) : m.lab (f.sumMap g a) = l.lab a := by
  cases a with
  | inl i =>
    change (σ (m.shade (f i))).slot (m.w (f i)) = _
    rw [hs, hw]; rfl
  | inr => exact hv _

def broad : l.ctx.Emb m.ctx where
  toFun := m.coords ∘ f.sumMap g ∘ l.coords.symm
  injective := m.coords.injective.comp ((f.sumMap g).injective.comp l.coords.symm.injective)
  lab a := by
    simp only [Function.comp_apply,m.label,l.labels m f g hw hv hs,← l.label,l.coords.apply_symm_apply]

lemma broad_coords (a) :
    l.broad m f g hw hv hs (l.coords a) = m.coords (f.sumMap g a) :=
  congrArg (m.coords ∘ f.sumMap g) (l.coords.symm_apply_apply _)

end

def tail (i : I) : (l.erase i).ctx.Emb l.ctx :=
  (l.erase i).broad l (.subtype _) (.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma tail_coords (i a) :
    l.tail i ((l.erase i).coords a) = l.coords (Sum.map Subtype.val id a) :=
  broad_coords ..

lemma tail_car (i c) : ((l.erase i).car c).trans (l.tail i) = l.car c :=
  Emb.ext (fun _ => l.tail_coords i (.inr c))

lemma tail_lane (i) (j : ExceptOne i) :
    ((l.erase i).lane j).trans (l.tail i) = l.lane j :=
  Emb.ext (fun _ => l.tail_coords i (.inl j))

lemma tail_both (i) (j : ExceptOne i) (c) :
    ((l.erase i).both j c).trans (l.tail i) = l.both j c := by
  apply Emb.ext
  rintro (a | a)
  · exact l.tail_coords i (.inr c)
  · exact l.tail_coords i (.inl j)

/-- Appending the omitted axis. -/
def finish (i : I) : ((l.erase i).ctx.pair (leaf (l.size i))).Emb l.ctx :=
  (l.tail i).join (l.lane i) (by
    intro a _
    obtain ⟨j,rfl⟩ := (l.erase i).coords.surjective a
    rw [tail_coords]
    intro h
    replace h := l.coords.injective h
    cases j with
    | inr => cases h
    | inl j => exact j.2 (Sum.inl.inj h))

lemma finish_left (i) : (Emb.inl ..).trans (l.finish i) = l.tail i := rfl
lemma finish_right (i) : (Emb.inr ..).trans (l.finish i) = l.lane i := rfl
lemma finish_both (i c) :
    (((l.erase i).car c).pair (.refl _)).trans (l.finish i) = l.both i c := by
  apply Emb.ext
  rintro (a|a)
  · exact l.tail_coords i (.inr c)
  · rfl

/-- An embedding into the layout houses two given sets of positions. -/
structure Holds {X : Ctx Cartridge} (e : X.Emb l.ctx) (s : Set I) (t : Set C) : Prop where
  lanes : ∀ i ∈ s, (l.lane i).Sub e
  cars : ∀ c ∈ t, (l.car c).Sub e

lemma Holds.both {l : Line σ I C} {X : Ctx Cartridge} {e : X.Emb l.ctx} {s t}
    (h : l.Holds e s t) {i c} (hi : i ∈ s) (hc : c ∈ t) :
    (l.both i c).Sub e := by
  rintro (a|a)
  · exact h.cars c hc a
  · exact h.lanes i hi a

lemma split (s : Set I) (t : Set C) :
    ∃ (X Y : Ctx Cartridge) (p : (X.pair Y).Iso l.ctx),
      l.Holds ((Emb.inl ..).trans p.emb) s t ∧
      l.Holds ((Emb.inr ..).trans p.emb) sᶜ tᶜ := by
  let m : Line σ s t := ⟨l.w.restrict Subtype.val,l.v.restrict Subtype.val,l.shade ∘ Subtype.val⟩
  let e := m.broad l (.subtype _) (.subtype _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have eq (a) : e (m.coords a) = l.coords (Sum.map Subtype.val Subtype.val a) :=
    broad_coords ..
  refine ⟨_,_,e.split.iso,⟨?_,?_⟩,?_⟩
  · exact fun i h _ => ⟨_, (e.split.spec _).trans (eq (.inl ⟨i,h⟩))⟩
  · exact fun c h _ => ⟨_, (e.split.spec _).trans (eq (.inr ⟨c,h⟩))⟩
  have aux (a) (ha : ∀ b : s ⊕ t, Sum.map Subtype.val Subtype.val b ≠ a) :
      ∃ j, e.split.iso (.inr j) = l.coords a := by
    obtain ⟨j|j,h⟩ := e.split.iso.equiv.surjective (l.coords a)
    · obtain ⟨b,rfl⟩ := m.coords.surjective j
      exact (ha b (l.coords.injective (((e.split.spec _).trans (eq b)).symm.trans h))).elim
    · exact ⟨j,h⟩
  constructor
  · intro i h _
    apply aux (.inl i)
    rintro (⟨_,h'⟩|_) he
    · cases he; exact h h'
    · cases he
  · intro c h _
    apply aux (.inr c)
    rintro (_|⟨_,h'⟩) he
    · cases he
    · cases he; exact h h'

end Line

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
