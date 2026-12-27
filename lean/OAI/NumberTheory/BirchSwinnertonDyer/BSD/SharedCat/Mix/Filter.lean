module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Reorient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Decomp
public import Mathlib.Data.Set.Card

/-!
# Filtering the deleted join by target rows

An elementary filtration useful in both additive and abelian
arguments. We peel one maximal nonempty-target row at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix

variable {I : Type*} [LinearOrder I] {J K : Finset I}

@[ext]
structure Down (K : Finset I) where
  rows : Set (Faces K)
  lower : IsLowerSet rows

namespace Down

variable (d : Down K)

def size := d.rows.ncard

instance : Bot (Down K) := ⟨⟨∅, fun _ _ _ h => h⟩⟩
instance : Top (Down K) := ⟨⟨Set.univ, fun _ _ _ _ => trivial⟩⟩

omit [LinearOrder I] in
lemma size_bot : (⊥ : Down K).size = 0 := Set.ncard_empty _
omit [LinearOrder I] in
lemma size_top : (⊤ : Down K).size = Nat.card (Faces K) := Set.ncard_univ _

variable (J)

def area : Set (Mix J K) := {x | ∀ A : Faces K, x.tgt = A.1 → A ∈ d.rows}

lemma lower_area : IsLowerSet (d.area J) := by
  intro x y le h A e
  have lt : A.1 ⊆ x.tgt := e ▸ le.2
  exact d.lower (show A ≤ (⟨x.tgt,x.tgt_sub,A.2.2.mono lt⟩ : Faces K) from lt) (h _ rfl)

def cell : Cell (d.area J) :=
  (Mix.cell J K).restrict _ (d.lower_area J).ordConnected

def face : Cell.FaceMap (d.cell J) (Mix.cell J K) :=
  .lower _ _ (d.lower_area J)

lemma bij_top : Function.Bijective ((⊤ : Down K).face J) :=
  ⟨Subtype.val_injective, fun x => ⟨⟨x,fun _ _ => trivial⟩, rfl⟩⟩

lemma source_mem (x : Faces J) : source J K x ∈ d.area J :=
  fun A h => (A.2.2.ne_empty h.symm).elim

def fromSource : Cell.FaceMap (simplex J) (d.cell J) where
  toFun x := ⟨source J K x, d.source_mem J x⟩
  mono := fun _ _ le => (source J K).monotone le
  deg _ := rfl
  inc le := (sourceMap J K).inc le
  bij x := by
    have h := (sourceMap J K).bij x
    refine ⟨fun _ le => h.mapsTo le, ?_, ?_⟩
    · intro _ _ _ _ e
      exact (source J K).injective (congrArg Subtype.val e)
    · intro y le
      obtain ⟨i,le',e⟩ := h.surjOn (a := y.1) le
      exact ⟨i,le',Subtype.ext e⟩

lemma bij_bot : Function.Bijective ((⊥ : Down K).fromSource J) := by
  constructor
  · intro _ _ e
    exact (source J K).injective (congrArg Subtype.val e)
  · intro x
    have h : x.1.tgt = ∅ := by
      by_contra hn
      exact x.2 ⟨x.1.tgt, x.1.tgt_sub, Finset.nonempty_iff_ne_empty.mpr hn⟩ rfl
    obtain ⟨i,e⟩ := mem_range_source.mpr h
    exact ⟨i,Subtype.ext e⟩

omit [LinearOrder I] in
@[elab_as_elim]
lemma induction {P : Down K → Prop}
    (bot : P ⊥)
    (step : ∀ d c (A : Faces K), A ∈ d.rows → c.rows = d.rows \ {A} →
      c.size + 1 = d.size → P c → P d) : P d := by
  induction hn : d.size using Nat.strong_induction_on generalizing d with
  | h n ih =>

    rcases d.rows.eq_empty_or_nonempty with h|h
    · rw [show d = ⊥ from Down.ext h]
      exact bot
    obtain ⟨A,ha,maximal⟩ := d.rows.toFinite.exists_maximal h
    let c : Down K := ⟨d.rows \ {A}, by
      rintro x y le ⟨h₁,h₂⟩
      refine ⟨d.lower le h₁, ?_⟩
      rintro (rfl : y = A)
      exact h₂ (le_antisymm (maximal h₁ le) le)⟩
    have s : c.size + 1 = d.size := Set.ncard_sdiff_singleton_add_one ha
    exact step d c A ha rfl s (ih c.size (by omega) c rfl)

variable {d} {c : Down K} {A : Faces K}

def embed (h : c.rows ⊆ d.rows) : (c.area J) ↪o (d.area J) where
  toFun x := ⟨x.1, fun _ e => h (x.2 _ e)⟩
  inj' _ _ e := Subtype.ext (congrArg (fun y : d.area J => y.1) e)
  map_rel_iff' := .rfl

lemma mem_range_embed (h : c.rows ⊆ d.rows) (x : d.area J) :
    x ∈ Set.range (embed J h) ↔ x.1 ∈ c.area J :=
  ⟨by rintro ⟨x,rfl⟩; exact x.2, fun m => ⟨⟨x.1,m⟩, rfl⟩⟩

lemma lower_embed (h : c.rows ⊆ d.rows) : IsLowerSet (Set.range (embed J h)) := by
  intro x y le hx
  rw [mem_range_embed] at *
  exact c.lower_area J le hx

def embedFace (h : c.rows ⊆ d.rows) : Cell.FaceMap (c.cell J) (d.cell J) where
  toFun := embed J h
  mono := (embed J h).monotone
  bij := bijOn_iic_lower _ (lower_embed J h)
  deg _ := rfl
  inc _ := rfl

def embedRow (h : A ∈ d.rows) : Subsets (J \ A.1) ↪o d.area J where
  toFun s := ⟨row J A s, fun B e => (show A = B from Subtype.ext e) ▸ h⟩
  inj' _ _ e := (row J A).injective (congrArg Subtype.val e)
  map_rel_iff' := (row J A).le_iff_le

lemma mem_range_embedRow (h : A ∈ d.rows) (x : d.area J) :
    x ∈ Set.range (embedRow J h) ↔ x.1.tgt = A.1 := by
  constructor
  · rintro ⟨_,rfl⟩; rfl
  · intro hx
    obtain ⟨s,e⟩ := (mem_range_row ..).mpr hx
    exact ⟨s,Subtype.ext e⟩

lemma compl (ha : A ∈ d.rows) (h : c.rows ⊆ d.rows) (he : c.rows = d.rows \ {A}) :
    (Set.range (embed J h))ᶜ = Set.range (embedRow J ha) := by
  ext x
  rw [Set.mem_compl_iff, mem_range_embed, mem_range_embedRow, not_iff_comm]
  constructor
  · intro hn B e
    rw [he]
    refine ⟨x.2 B e, ?_⟩
    rintro (rfl : B = A)
    exact hn e
  · intro hx e
    have := hx A e
    simp [he] at this

end Down

variable (J) (A : Faces K) (r : ℤ)

/-- Change from row-cell grading and orientation to the standard cube. -/
def rowChange :
    Cell.Change ((rowCell J A).offset r) (cubeFr (J \ A.1)) (-A.1.card - r) where
  e := OrderIso.refl _
  sign s := Cube.moveSign A.1 s.1
  deg s := by
    rw [rowCell_eq, Cell.offset_deg, Cell.offset_deg, Cell.reorient_deg,
      OrderIso.refl_apply]
    omega
  inc s t := by
    rw [rowCell_eq, Cell.offset_inc, Cell.offset_inc, Cell.reorient_inc,
      mul_assoc (_ * _), Units.inv_mul, mul_one]
    rfl


namespace Down

variable {A : Faces K} {d c : Down K}

def lo (h : c.rows ⊆ d.rows) :
    Cell.Embedding ((c.cell J).offset r) ((d.cell J).offset r) where
  e := embed J h
  deg _ := rfl
  inc _ _ := rfl

def hi (ha : A ∈ d.rows) :
    Cell.Embedding ((rowCell J A).offset r) ((d.cell J).offset r) where
  e := embedRow J ha
  deg _ := rfl
  inc _ _ := rfl

lemma decomp (ha : A ∈ d.rows) (h : c.rows ⊆ d.rows)
    (he : c.rows = d.rows \ {A}) :
    Cell.Decomp (lo J r h) (hi J r ha) := by
  refine ⟨?_, (lo J r h).lower (lower_embed J h)⟩
  change IsCompl (Set.range (embed J h)) (Set.range (embedRow J ha))
  rw [← compl J ha h he]
  exact isCompl_compl

end Down

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix
