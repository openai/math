module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Bounds

/-!
# Thick subloci
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


/-- Actual shrinking (insensitive to unused windows). -/
structure Trim (A B : Aster ι G) : Prop where
  face : A.face = B.face
  root : A.root = B.root
  wind (i) (hi : A.Leaf i) : B.wind i ≤ A.wind i

lemma Trim.le {A B : Aster ι G} (h : Trim A B) : A ≤ B :=
  Aster.le_root h.face.le h.root h.wind

omit [Group G] in
section

lemma Trim.refl (A : Aster ι G) : Trim A A :=
  ⟨rfl,rfl,fun _ _ => le_rfl⟩

lemma Trim.leaf {A B : Aster ι G} (h : Trim A B) (i) : A.Leaf i ↔ B.Leaf i := by
  rw [Aster.Leaf, Aster.Leaf, h.face, h.root]

lemma Trim.trans {A B C : Aster ι G} (h : Trim A B) (g : Trim B C) : Trim A C :=
  ⟨h.face.trans g.face,h.root.trans g.root,
   fun _ hi => (g.wind _ ((h.leaf _).mp hi)).trans (h.wind _ hi)⟩

lemma Trim.setWind {A : Aster ι G} {i} {v} (le : v ≤ A.wind i) :
    Trim A (A.setWind i v) where
  face := rfl
  root := rfl
  wind j _ := by
    obtain rfl|n := eq_or_ne j i
    · simpa
    · rw [A.setWind_wind_of_ne n]

end

/-- Density under trimming to short windows. -/
structure Thick (b : Base ι G) (S R : Subtype p → Prop) : Prop where
  sub : R ≤ S
  trim ⦃A B : Subtype p⦄ : S A → Trim A.val B.val → S B
  short (A : Subtype p) (a : S A) : ∃ d > (0:ℝ), ∀ B : Subtype p,
    Trim A.val B.val → b.Short d B.val → R B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
