module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bundle


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

/-- Positive pair shape for legs `short` (prefix) and `top`. -/
structure PShape {H X E : T ⥤ C} (d : Cut T)
    (short : E ⟶ H) (top : E ⟶ X) where
  gr : tw X (-(d : T)) ⟶ E
  ses : IsSES gr short
  comm : gr ≫ top = inMul X d

attribute [reassoc] PShape.comm

/-- Negative pair shape for legs `short` (prefix) and `top`. -/
structure NShape {H X E : T ⥤ C} (d : Cut T)
    (short : H ⟶ E) (top : X ⟶ E) where
  gr : E ⟶ tw X ((d : T))
  ses : IsSES short gr
  comm : top ≫ gr = outMul X d

attribute [reassoc] NShape.comm

variable [LinearOrder ι]

/-- Positive prescription. -/
structure PReq (K : Finset ι) (j : ι) (H X : Bundle S C) where
  arm {i} (hi : i ∈ K) : On [(i, j)] H X
  agree {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k)
    (F) (ei : S.Covers F [(i, j)]) (ek : S.Covers F [(k, j)]) :
    (arm hi).ar F ei = (arm hk).ar F ek

/-- Positive pair. -/
structure PPair {K} {j} {H X : Bundle S C} (q : PReq K j H X) where
  bundle : Bundle S C
  short : On [] bundle H
  top : On [] bundle X
  leg {i} (hi : i ∈ K) (F) (e : S.Covers F [(i, j)]) :
    short.ar F .nil ≫ (q.arm hi).ar F e = top.ar F .nil
  shape : PShape (S.div K j) short.hom top.hom

attribute [reassoc] PPair.leg

/-- Negative prescription. -/
structure NReq (K : Finset ι) (j : ι) (H X : Bundle S C) where
  arm {i} (hi : i ∈ K) : On [(i, j)] X H
  agree {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k)
    (F) (ei : S.Covers F [(i, j)]) (ek : S.Covers F [(k, j)]) :
    (arm hi).ar F ei = (arm hk).ar F ek

/-- Negative pair. -/
structure NPair {K} {j} {H X : Bundle S C} (q : NReq K j H X) where
  bundle : Bundle S C
  short : On [] H bundle
  top : On [] X bundle
  leg {i} (hi : i ∈ K) (F) (e : S.Covers F [(i, j)]) :
    (q.arm hi).ar F e ≫ short.ar F .nil = top.ar F .nil
  shape : NShape (S.div K j) short.hom top.hom

attribute [reassoc] NPair.leg

variable {K L : Finset ι} {i j : ι} {X H Y : Bundle S C} {F G : List (Edge ι)}

namespace PPair
variable {q : PReq K j H X}

/-- Leg condition for a proposed lift on `F`. -/
def Fits (q : PReq K j H X) (a : On F Y H) (b : On F Y X) : Prop :=
  ∀ ⦃i⦄ (hi : i ∈ K) G (g : S.Covers G F) (e : S.Covers G [(i, j)]),
    a.ar G g ≫ (q.arm hi).ar G e = b.ar G g

structure Universal (P : PPair q) (F : List (Edge ι)) : Prop where
  ext {Y : Bundle S C} {f g : Y.slot F ⟶ P.bundle.slot F}
    (s : f ≫ P.short.ar F .nil = g ≫ P.short.ar F .nil)
    (t : f ≫ P.top.ar F .nil = g ≫ P.top.ar F .nil) : f = g
  exists_lift {Y : Bundle S C} (a : On F Y H) (b : On F Y X) (h : Fits q a b) :
    ∃ f : On F Y P.bundle, f.post P.short = a ∧ f.post P.top = b

end PPair

namespace NPair
variable {q : NReq K j H X}

/-- Leg condition for a proposed desc on `F`. -/
def Fits (q : NReq K j H X) (a : On F H Y) (b : On F X Y) : Prop :=
  ∀ ⦃i⦄ (hi : i ∈ K) G (g : S.Covers G F) (e : S.Covers G [(i, j)]),
    (q.arm hi).ar G e ≫ a.ar G g = b.ar G g

structure Universal (P : NPair q) (F : List (Edge ι)) : Prop where
  ext {Y : Bundle S C} {f g : P.bundle.slot F ⟶ Y.slot F}
    (s : P.short.ar F .nil ≫ f = P.short.ar F .nil ≫ g)
    (t : P.top.ar F .nil ≫ f = P.top.ar F .nil ≫ g) : f = g
  exists_desc {Y : Bundle S C} (a : On F H Y) (b : On F X Y) (h : Fits q a b) :
    ∃ f : On F P.bundle Y, f.pre P.short = a ∧ f.pre P.top = b

end NPair

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
