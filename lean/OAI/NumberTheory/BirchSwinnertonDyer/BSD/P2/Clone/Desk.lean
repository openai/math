module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RoomLink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.TensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.P2.Clone
open SharedCat Gauss

universe u

/-- Two objects with a labeling of pairs of cuts (the pairs themselves
serve as labels). -/
structure Card (C D : TensorCat.{u}) where
  x : C
  y : D
  tag : Subobject x → Subobject y → Prop

variable {C D : TensorCat.{u}}

namespace Card

def Reads (a : Card C D) : Prop :=
  ∃ R, RoomLink R ∧ R ⊤ ⊤ ∧ ∀ ⦃U V⦄, a.tag U V → R U V

/-- Tag the cylinders corresponding to tags in either factor. -/
abbrev tensor (a b : Card C D) : Card C D where
  x := a.x ⊗ b.x
  y := a.y ⊗ b.y
  tag S T :=
    (∃ U V, a.tag U V ∧ S = U.tensor ⊤ ∧ T = V.tensor ⊤) ∨
    (∃ U V, b.tag U V ∧ S = Subobject.tensor ⊤ U ∧ T = Subobject.tensor ⊤ V)

@[simp] lemma tensor_x (a b : Card C D) : (a.tensor b).x = a.x ⊗ b.x := rfl
@[simp] lemma tensor_y (a b : Card C D) : (a.tensor b).y = a.y ⊗ b.y := rfl

lemma tag_left {a : Card C D} (b : Card C D) {U V} (h : a.tag U V) :
    (a.tensor b).tag (U.tensor (⊤ : Subobject b.x)) (V.tensor (⊤ : Subobject b.y)) :=
  .inl ⟨_,_,h,rfl,rfl⟩

lemma tag_right (a : Card C D) {b : Card C D} {U V} (h : b.tag U V) :
    (a.tensor b).tag ((⊤ : Subobject a.x).tensor U) ((⊤ : Subobject a.y).tensor V) :=
  .inr ⟨_,_,h,rfl,rfl⟩

end Card

/-- Polar: every mixed two-factor table (with the first card in
the given family) matches. We include readability of the card itself
so we needn't assume the family includes the tensor unit. -/
def polar (P : Card C D → Prop) (z : Card C D) : Prop :=
  z.Reads ∧ ∀ a, P a → (a.tensor z).Reads

/-- A family of cards whose tables match on **all finite products**,
closed under tensor and saturated by polarity. Saturation makes
verification of additional closure properties (e.g. sums) a two-body
check. -/
structure World (C D : TensorCat.{u}) where
  keeps : Card C D → Prop
  reads {a} : keeps a → a.Reads
  tensor {a b} : keeps a → keeps b → keeps (a.tensor b)
  saturate {a} : (∀ z, polar keeps z → (a.tensor z).Reads) → keeps a

/-- A system of clones in one common Gaussian category. -/
structure Desk (C : TensorCat.{u}) where
  D : TensorCat.{u}
  gaussian : Gaussian D
  world : World C D

/-- The object and all specified labels have clones at this desk.
All such clones, chosen for any objects covered by the same desk, have
matching tables **jointly**. -/
def Desk.Covers (d : Desk C) (x : C) (L : Subobject x → Prop) : Prop :=
  ∃ y tag, d.world.keeps ⟨x,y,tag⟩ ∧ ∀ U, L U → ∃ V, tag U V

lemma Desk.Covers.sub {d : Desk C} {x : C} {L L' : Subobject x → Prop}
    (h : d.Covers x L) (h' : ∀ U, L' U → L U) : d.Covers x L' := by
  obtain ⟨y,tag,w,t⟩ := h
  exact ⟨y,tag,w,fun U u => t U (h' U u)⟩

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
