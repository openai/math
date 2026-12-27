module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.PairDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Pair

/-!
# Pair universal properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable [LinearOrder ι]
variable {K L : Finset ι} {i j : ι} {X H Y : Bundle S C} {F G : List (Edge ι)}

lemma PReq.exists_pair (q : PReq K j H X) : Nonempty (PPair q) := by
  exact Impl.pos_exists q

/-- The positive pair. -/
def PReq.pair (q : PReq K j H X) : PPair q :=
  Classical.choice q.exists_pair

namespace PPair
variable {q : PReq K j H X} (P : PPair q)

lemma universal (out : Outside K F) : P.Universal F := by
  exact Impl.pos_universal P out

lemma ext (out : Outside K F) {f g : Y.slot F ⟶ P.bundle.slot F}
    (s : f ≫ P.short.ar F .nil = g ≫ P.short.ar F .nil)
    (t : f ≫ P.top.ar F .nil = g ≫ P.top.ar F .nil) : f = g :=
  (P.universal out).ext s t

lemma hom_ext {f g : Y.obj ⟶ P.bundle.obj}
    (s : f ≫ P.short.hom = g ≫ P.short.hom)
    (t : f ≫ P.top.hom = g ≫ P.top.hom) : f = g :=
  P.ext (Y := Y) .nil s t

section
variable (out : Outside K F) (a : On F Y H) (b : On F Y X) (h : Fits q a b)
include out a b h

def lift : On F Y P.bundle := ((P.universal out).exists_lift a b h).choose

private lemma lift_spec :
    (P.lift out a b h).post P.short = a ∧ (P.lift out a b h).post P.top = b :=
  ((P.universal out).exists_lift a b h).choose_spec

@[reassoc (attr := simp)]
lemma lift_short (g : S.Covers G F) :
    (P.lift out a b h).ar G g ≫ P.short.ar G .nil = a.ar G g :=
  congrArg (fun f => f.ar G g) (P.lift_spec out a b h).1

@[reassoc (attr := simp)]
lemma lift_top (g : S.Covers G F) :
    (P.lift out a b h).ar G g ≫ P.top.ar G .nil = b.ar G g :=
  congrArg (fun f => f.ar G g) (P.lift_spec out a b h).2

end

variable (a : On [] Y H) (b : On [] Y X) (h : Fits q a b)

@[reassoc (attr := simp)]
lemma lift_short_hom :
    (P.lift .nil a b h).hom ≫ P.short.hom = a.hom :=
  P.lift_short .nil a b h .refl

@[reassoc (attr := simp)]
lemma lift_top_hom :
    (P.lift .nil a b h).hom ≫ P.top.hom = b.hom :=
  P.lift_top .nil a b h .refl

end PPair

lemma NReq.exists_pair (q : NReq K j H X) : Nonempty (NPair q) := by
  exact Impl.neg_exists q

/-- The negative pair. -/
def NReq.pair (q : NReq K j H X) : NPair q :=
  Classical.choice q.exists_pair

namespace NPair
variable {q : NReq K j H X} (P : NPair q)

lemma universal (out : Outside K F) : P.Universal F := by
  exact Impl.neg_universal P out

lemma ext (out : Outside K F) {f g : P.bundle.slot F ⟶ Y.slot F}
    (s : P.short.ar F .nil ≫ f = P.short.ar F .nil ≫ g)
    (t : P.top.ar F .nil ≫ f = P.top.ar F .nil ≫ g) : f = g :=
  (P.universal out).ext s t

lemma hom_ext {f g : P.bundle.obj ⟶ Y.obj}
    (s : P.short.hom ≫ f = P.short.hom ≫ g)
    (t : P.top.hom ≫ f = P.top.hom ≫ g) : f = g :=
  P.ext (Y := Y) .nil s t

section
variable (out : Outside K F) (a : On F H Y) (b : On F X Y) (h : Fits q a b)
include out a b h

def desc : On F P.bundle Y := ((P.universal out).exists_desc a b h).choose

private lemma desc_spec :
    (P.desc out a b h).pre P.short = a ∧ (P.desc out a b h).pre P.top = b :=
  ((P.universal out).exists_desc a b h).choose_spec

@[reassoc (attr := simp)]
lemma desc_short (g : S.Covers G F) :
    P.short.ar G .nil ≫ (P.desc out a b h).ar G g = a.ar G g :=
  congrArg (fun f => f.ar G g) (P.desc_spec out a b h).1

@[reassoc (attr := simp)]
lemma desc_top (g : S.Covers G F) :
    P.top.ar G .nil ≫ (P.desc out a b h).ar G g = b.ar G g :=
  congrArg (fun f => f.ar G g) (P.desc_spec out a b h).2

end

variable (a : On [] H Y) (b : On [] X Y) (h : Fits q a b)

@[reassoc (attr := simp)]
lemma desc_short_hom :
    P.short.hom ≫ (P.desc .nil a b h).hom = a.hom :=
  P.desc_short .nil a b h .refl

@[reassoc (attr := simp)]
lemma desc_top_hom :
    P.top.hom ≫ (P.desc .nil a b h).hom = b.hom :=
  P.desc_top .nil a b h .refl

end NPair

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
