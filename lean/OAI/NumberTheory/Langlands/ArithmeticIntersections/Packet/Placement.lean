module

import Mathlib.Data.Set.Finite.Range
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Word
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-! # Placing and extending words -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cardinal
open scoped Pointwise

@[simp]
theorem Wire.range_place (w : Wire) : w.place.range = {w} := by
  ext
  constructor
  · rintro ⟨_, rfl⟩; exact rfl
  · rintro rfl; exact ⟨(),rfl⟩

namespace Word
variable {X Y Z : Word}

theorem pos_small (X : Word) : #X.pos ≤ 𝔠 :=
  mk_le_aleph0.trans aleph0_le_continuum

theorem exists_placement (X : Word) {s} (hs : Local s) :
    ∃ e : X.Placement, Disjoint e.range s := by
  obtain ⟨w,hw,h,t⟩ := hs.exists_fresh (X.pos_small.trans continuum_lt_copy.le) X.lab
  refine ⟨⟨w,hw,h⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨i,rfl⟩; exact t i

instance : Nonempty X.Placement := by
  obtain ⟨e,_⟩ := X.exists_placement .empty
  exact ⟨e⟩

namespace Placement

variable (e : X.Placement) (d : Y.Placement)

theorem local_range : Local e.range := .range X.pos_small _

theorem wire_mem (i) : e.wire i ∈ e.range := ⟨_,rfl⟩

theorem supports : Supports e.range e :=
  fun _ h => ext (fun i => h _ (e.wire_mem i))

@[simp]
theorem supported : Supported e :=
  e.supports.supported e.local_range

theorem exists_smul (e' : X.Placement) : ∃ g : Sym, g • e = e' := by
  obtain ⟨g,h⟩ := exists_sym X.pos_small e.injective e'.injective
    (fun i => (e'.tag i).trans (e.tag i).symm)
  exact ⟨g, ext h⟩

@[simp]
theorem wire_smul (g : Sym) (i) : (g • e).wire i = g • e.wire i := rfl

@[simp]
theorem range_smul (g : Sym) : (g • e).range = g • e.range :=
  Set.range_comp (g • ·) e.wire

@[simp]
theorem pull_smul (g : Sym) (f : X.Ar Y) : (g • d).pull f = g • (d.pull f) := rfl

theorem pull_subset (f : X.Ar Y) : (d.pull f).range ⊆ d.range := by
  rintro _ ⟨i,rfl⟩; exact d.wire_mem _

theorem pull_injective : Function.Injective (d.pull (X := X)) :=
  fun _ _ h => Ctx.Emb.ext (fun i => d.injective (congrArg (·.wire i) h))

theorem pull_seq (c : Z.Placement) (f : X.Ar Y) (g : Y.Ar Z) :
    c.pull (f.seq g) = (c.pull g).pull f := rfl

theorem exists_pull (h : e.range ⊆ d.range) : ∃ f : X.Ar Y, d.pull f = e := by
  have h' : ∀ i, ∃ j, d.wire j = e.wire i := fun i => h (e.wire_mem i)
  choose g hg using h'
  exact ⟨⟨g, fun i j t => e.injective (by rw [← hg, ← hg, t]),
    fun i => by rw [← d.tag, hg, e.tag]⟩, ext hg⟩

theorem extend (f : X.Ar Y) : ∃ d : Y.Placement, d.pull f = e := by
  obtain ⟨d⟩ : Nonempty Y.Placement := inferInstance
  obtain ⟨g,h⟩ := (d.pull f).exists_smul e
  exact ⟨g • d, h⟩

def pair (h : Disjoint e.range d.range) : (X.pair Y).Placement where
  wire := Sum.elim e.wire d.wire
  injective := Sum.elim_injective.mpr ⟨e.injective, d.injective, fun i j t =>
    Set.disjoint_left.mp h (e.wire_mem i) (t.symm ▸ d.wire_mem j)⟩
  tag := by rintro (i|i); exact e.tag i; exact d.tag i

@[simp]
theorem pull_pair_inl (h) : (e.pair d h).pull (X.inl Y) = e := rfl

@[simp]
theorem pull_pair_inr (h) : (e.pair d h).pull (X.inr Y) = d := rfl

@[simp]
theorem range_pair (h) : (e.pair d h).range = e.range ∪ d.range := by
  ext
  constructor
  · rintro ⟨i|i, rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

theorem exists_cover (s : Set Wire) (hs : s.Finite) :
    ∃ (X : Word) (e : X.Placement), s ⊆ e.range := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_, Wire.place default, Set.empty_subset _⟩
  | @insert w s _ _ ih =>
    obtain ⟨X,e,h⟩ := ih
    by_cases hw : w ∈ e.range
    · exact ⟨X,e,Set.insert_subset_iff.mpr ⟨hw,h⟩⟩
    · refine ⟨_, w.place.pair e (by simpa), ?_⟩
      rw [range_pair, w.range_place, Set.singleton_union]
      exact Set.insert_subset_insert h

theorem finite_range : e.range.Finite := Set.finite_range _

theorem amalg (e : X.Placement) (d : Y.Placement) :
    ∃ (Z : Word) (c : Z.Placement) (f : X.Ar Z) (g : Y.Ar Z),
      c.pull f = e ∧ c.pull g = d := by
  obtain ⟨Z,c,h⟩ := exists_cover _ (e.finite_range.union d.finite_range)
  obtain ⟨f,hf⟩ := e.exists_pull c (Set.subset_union_left.trans h)
  obtain ⟨g,hg⟩ := d.exists_pull c (Set.subset_union_right.trans h)
  exact ⟨Z,c,f,g,hf,hg⟩

end Placement
end Word
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
