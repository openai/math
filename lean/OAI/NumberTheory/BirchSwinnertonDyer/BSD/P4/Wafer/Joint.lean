module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RankRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

/-!
Diagonal families as virtual projectives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open CategoryTheory Limits SharedCat


open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] {P : Plot R}

/-- Slot budget on all integer depths. -/
abbrev price : Budget ℤ := .basic fun i => i

abbrev Joint (P : Plot R) := VP P price fun _ => ⊤

namespace Dia

lemma cost (X : Dia (Raw.tameSys P)) :
    (Raw.tameSys P).GoodObj price.v X.x :=
  X.good.mono (Moderate.refl _).ell

abbrev sell (X : Dia (Raw.tameSys P)) : Joint P :=
  .concrete X.x (by intro i j k; trivial) X.cost

lemma strict (X : Dia (Raw.tameSys P)) : X.sell.IsConcrete := rfl

lemma test (X Y : Dia (Raw.tameSys P)) (f : ∀ i, X.x i ⟶ Y.x i) :
    VP.Good X.sell Y.sell f ↔ (Raw.tameSys P).GoodMap price.v f :=
  (VP.good_iff_concrete X.strict Y.strict f).trans (Raw.goodMap_iff X.cost Y.cost).symm

end Dia

/-- Full embedding at depth-linear budget. -/
@[instance_reducible] def trade : Dia (Raw.tameSys P) ⥤ Joint P where
  obj := Dia.sell
  map f := ⟨_,by intro i j k; trivial,(Dia.test ..).mpr f.property⟩

instance : (trade (P := P)).Additive where
  map_add := rfl

instance : (trade (P := P)).Faithful where
  map_injective h := Subtype.ext (congrArg VP.Hom.raw h)

instance : (trade (P := P)).Full where
  map_surjective f := ⟨⟨_,(Dia.test ..).mp f.good⟩,rfl⟩

namespace Joint

abbrev coerce {x y : Joint P} (hx : x.IsConcrete) (hy : y.IsConcrete)
    (e : x.raw = y.raw) : x ⟶ y where
  raw i := eqToHom (congrFun e i)
  over := by intro i j k; trivial
  good := by
    rw [VP.good_iff_concrete hx hy]
    revert e
    generalize y.raw = z
    rintro rfl
    exact hx.good

abbrev swap {x y : Joint P} (hx : x.IsConcrete) (hy : y.IsConcrete)
    (e : x.raw = y.raw) : x ≅ y where
  hom := coerce hx hy e
  inv := coerce hy hx e.symm
  hom_inv_id := VP.Hom.ext fun _ => eqToHom_trans (congrFun e _) (congrFun e.symm _)
  inv_hom_id := VP.Hom.ext fun _ => eqToHom_trans (congrFun e.symm _) (congrFun e _)

end Joint

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
