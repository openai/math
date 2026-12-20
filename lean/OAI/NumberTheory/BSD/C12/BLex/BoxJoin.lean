module

public import OAI.NumberTheory.BSD.C12.BLex.BoxOps
public import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.BLex.XPMap

/-!
# Joining two boxes

Suppose we have a large box. Its factors are partitioned in two groups,
and we also have the two smaller boxes. Then (given linearity of
all three outputs) we can equip the output of the large box with the
structure of a binary box of these smaller outputs, with all the
comparisons compatible.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

/-- The equivalence identifying a partition with the sum of the parts. -/
@[implicit_reducible] def FParts₂.sumEquiv {α : Type*} [DecidableEq α] {s t u : Finset α}
    (h : FParts₂ s t u) : (↥s ⊕ ↥t) ≃ ↥u :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨i.val, h.left i.property⟩)
    (fun i => ⟨i.val, h.right i.property⟩)) <| by
    have ne (i : s) (j : t) : i.val ≠ j.val :=
      fun e => Finset.disjoint_left.mp h.disj (e ▸ i.property) j.property
    constructor
    · rintro (i|i) (j|j) e <;> replace e := congrArg Subtype.val e
      · exact congrArg _ (Subtype.ext e)
      · exact (ne i j e).elim
      · exact (ne j i e.symm).elim
      · exact congrArg _ (Subtype.ext e)
    · intro i
      rcases (h.mem _).mp i.property with hi | hi
      · exact ⟨.inl ⟨_,hi⟩,rfl⟩
      · exact ⟨.inr ⟨_,hi⟩,rfl⟩

namespace BLex.XP
open AG
open RankCircuits.EC (Geo)

variable {A : AC} [A.Tensor] {E : Geo} {s₁ s₂ t : Scope}
variable {k : A.KLin Kalg}
variable {G₁ : BLex (widthChart E s₁) A} {G₂ : BLex (widthChart E s₂) A}
variable {H : BLex (widthChart E t) A}

variable [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

section

variable {ι κ η : Type} [Finite ι] [Finite κ] [Finite η] {s : η → Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) A}

variable (x : IsBox F H)
variable (h : FParts₂ s₁ s₂ t)
variable (e : (ι ⊕ κ) ≃ η)
variable (y : IsBox (fun i => F (e (.inl i))) G₁)
  (z : IsBox (fun j => F (e (.inr j))) G₂)
variable (p : FParts (fun i => s (e (.inl i))) s₁)
  (q : FParts (fun j => s (e (.inr j))) s₂)
variable (lin₁ : G₁.IsLinear k) (lin₂ : G₂.IsLinear k) (lin : H.IsLinear k)
include h lin₁ lin₂ lin

theorem exists_fuse :
    ∃ w : IsBox₂ G₁ G₂ H, w.fuse e F y z p q = x := by
  let b := (h.canBBox k lin₁ lin₂).isBox
  have l := b.isLinear_left (h.boxOK E) lin₁
  have d := ((h.fuse e p q).boxOK E).denseFor l.over lin.over
  let u := b.fuse e F y z p q
  let r := u.compare x d
  let w := b.congr (.refl _) (.refl _) r
  have f := (b.isMap_congr (.refl _) (.refl _) r).fuse e p q
    (fun i => (F i).id) y.isMap_id z.isMap_id
  exact ⟨w, ((u.congr_eq_iff _ (fun i => .refl _) r).mpr f).symm.trans
    ((u.congr_eq_iff _ _ _).mpr (u.isMap_compare x d))⟩

def join : IsBox₂ G₁ G₂ H :=
  (x.exists_fuse h e y z p q lin₁ lin₂ lin).choose

theorem join_fuse :
    (x.join h e y z p q lin₁ lin₂ lin).fuse e F y z p q = x :=
  (x.exists_fuse h e y z p q lin₁ lin₂ lin).choose_spec

end

variable {F : ∀ i : Axis, BLex (widthChart E {i}) A}

/-- Union of two disjoint blocks of unary factors. -/
abbrev joinUnary
    (x : IsBox (fun i : t => F i.val) H)
    (h : FParts₂ s₁ s₂ t)
    (y : IsBox (fun i : s₁ => F i.val) G₁)
    (z : IsBox (fun i : s₂ => F i.val) G₂)
    (lin₁ : G₁.IsLinear k) (lin₂ : G₂.IsLinear k) (lin : H.IsLinear k) : IsBox₂ G₁ G₂ H :=
  x.join h h.sumEquiv y z (.singletons _) (.singletons _) lin₁ lin₂ lin

abbrev boxOneUnary (F : ∀ i : Axis, BLex (widthChart E {i}) A) (a : Axis) :
    IsBox (fun i : ({a} : Scope) => F i.val) (F a) :=
  boxOne _

/-- Peel off a single unary factor. -/
abbrev peel {a : Axis}
    (x : IsBox (fun i : t => F i.val) H)
    (h : FParts₂ {a} s₂ t)
    (z : IsBox (fun i : s₂ => F i.val) G₂)
    (lin₁ : (F a).IsLinear k) (lin₂ : G₂.IsLinear k) (lin : H.IsLinear k) :
    IsBox₂ (F a) G₂ H :=
  x.joinUnary h (boxOneUnary F a) z lin₁ lin₂ lin

end BLex.XP
end OAI.NumberTheory.BSD
