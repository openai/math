module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushNat

/-!
# Varying the coefficients

A strict diagram is one all of whose transition maps are strict,
i.e. allow every depth pair d,d. On such diagrams we can take
meromorphic sections and jets. The main example is pushing a split
wide object by a family of additive functors. On this family, a
pointwise SES of coefficients yields a WSES.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I C : Type*} [Category* I] [Category* C]

section
variable [Preadditive C] {V : Type}

variable (C) in
/-- Taking one band. -/
def takeBand (v : V) : Wide V C ⥤ Band C where
  obj X := X.band v
  map m := m.localMap v
  map_id _ := rfl
  map_comp _ _ := rfl

instance [Nonempty V] (v : V) : (takeBand C v).Additive where
  map_add := rfl

end

section
variable [Abelian C]

namespace Band

/-- Strict diagram of bands. -/
structure BStrict (X : I ⥤ Band C) : Prop where
  fits {i j} (f : i ⟶ j) : (X.map f).Fits 1

variable [HasLimitsOfSize.{0,0} C]

namespace BStrict
variable {X Y : I ⥤ Band C} (hX : BStrict X) (hY : BStrict Y)

/-- The diagram of jets. -/
def jet (k : ℝ) : I ⥤ C where
  obj i := (X.obj i).J k
  map f := (X.map f).mapJ ((hX.fits f).refl k)
  map_id i := (Hom.congr_mapJ (X.map_id i) _).trans (Hom.mapJ_id_self ..)
  map_comp f g := (Hom.congr_mapJ (X.map_comp f g) _).trans (Hom.mapJ_mapJ ..).symm

instance [Preadditive I] [X.Additive] (k) : (hX.jet k).Additive where
  map_add {_ _ f g} :=
    (Hom.congr_mapJ (X.map_add (f := f) (g := g)) _).trans (Hom.mapJ_add ..)

/-- Map the jets; only the diagrams are required strict, not the map. -/
def mapJet {k k' : ℝ} (α : X ⟶ Y) (a : ∀ i, (α.app i).Allows k k') :
    hX.jet k ⟶ hY.jet k' where
  app i := (α.app i).mapJ (a i)
  naturality _ _ f := by
    dsimp only [jet]
    rw [Hom.mapJ_mapJ, Hom.mapJ_mapJ, Hom.congr_mapJ (α.naturality f)]

end BStrict

variable [HasColimitsOfSize.{0,0} C]

variable (C) in
/-- Laurent realization on all band morphisms. -/
def laurent : Band C ⥤ C where
  obj X := X.L
  map m := m.mapL
  map_id := Hom.mapL_id
  map_comp := fun f g => Hom.mapL_comp f g

instance : (laurent C).Additive where
  map_add {_ _ f g} := Hom.mapL_add f g

end Band

variable {V : Type}

/-- Strict diagram of wide systems. -/
structure WStrict (X : I ⥤ Wide V C) : Prop where
  fits {i j} (f : i ⟶ j) : (X.map f).Fits 1

namespace WStrict

variable {X Y : I ⥤ Wide V C} (hX : WStrict X) (hY : WStrict Y)

lemma band (hX : WStrict X) (v) : Band.BStrict (X ⋙ takeBand C v) :=
  ⟨fun f => hX.fits f v⟩

variable [Nonempty V] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C]

/-- Meromorphic diagram. -/
def mero (S : Set V) : I ⥤ C where
  obj i := (X.obj i).M S
  map f := (X.map f).mapM ((hX.fits f).integral S)
  map_id i := (Hom.congr_mapM (X.map_id i) _).trans (Hom.mapM_id ..)
  map_comp f g := (Hom.congr_mapM (X.map_comp f g) _).trans (Hom.mapM_mapM ..).symm

instance [Preadditive I] [X.Additive] (S) : (hX.mero S).Additive where
  map_add {_ _ f g} :=
    (Hom.congr_mapM (X.map_add (f := f) (g := g)) _).trans (Hom.mapM_add ..)

def mapMero {S : Set V} (α : X ⟶ Y) (a : ∀ i, (α.app i).Integral S) :
    hX.mero S ⟶ hY.mero S where
  app i := (α.app i).mapM (a i)
  naturality _ _ f := by
    dsimp only [mero]
    rw [Hom.mapM_mapM, Hom.mapM_mapM, Hom.congr_mapM (α.naturality f)]

def loc (S : Set V) (v : V) :
    hX.mero S ⟶ X ⋙ takeBand C v ⋙ Band.laurent C where
  app i := (X.obj i).loc S v
  naturality _ _ f := (X.map f).mapM_loc ((hX.fits f).integral S) v

end WStrict
end

section
variable {V : Type} [Preadditive C] {D : Type*} [Category* D] [Abelian D]

section
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  {α : F ⟶ G} {β : G ⟶ H}

namespace Band
lemma pushNat_bses {X : Band C} (xf : X.CanPush F) (xg : X.CanPush G) (xh : X.CanPush H)
    (h : ∀ A, IsSES (α.app A) (β.app A)) :
    BSES (pushNat α xf xg) (pushNat β xg xh) where
  left := pushNat_fits _ _ _
  right := pushNat_fits _ _ _
  app _ _ := by
    rw [pushNat_app, pushNat_app]
    exact h _
end Band

lemma pushNat_wses [Nonempty V] {X : Wide V C}
    (xf : X.CanPush F) (xg : X.CanPush G) (xh : X.CanPush H)
    (h : ∀ A, IsSES (α.app A) (β.app A)) :
    WSES (pushNat α xf xg) (pushNat β xg xh) where
  left := pushNat_fits _ _ _
  right := pushNat_fits _ _ _
  band v := (Band.pushNat_bses (xf.band v) (xg.band v) (xh.band v) h).app
  sections _ _ _ := by
    rw [pushNat_onE, pushNat_onE]
    exact h _
end

variable (F : I ⥤ C ⥤ D) [∀ i, (F.obj i).Additive]

namespace Band
section
variable {X Y Z : Band C}
  (hx : ∀ i, X.CanPush (F.obj i)) (hy : ∀ i, Y.CanPush (F.obj i))
  (hz : ∀ i, Z.CanPush (F.obj i))

/-- Pushforward diagram along a family of additive functors. -/
def pushFamily : I ⥤ Band D where
  obj i := X.push _ (hx i)
  map f := pushNat (F.map f) (hx _) (hx _)
  map_id _ := by rw [F.map_id, pushNat_id]
  map_comp _ _ := by rw [F.map_comp, pushNat_comp]

lemma pushFamily_strict : BStrict (pushFamily F hx) :=
  ⟨fun _ => pushNat_fits _ _ _⟩

instance [Preadditive I] [F.Additive] : (pushFamily F hx).Additive where
  map_add {_ _ _ _} := by
    dsimp only [pushFamily]
    rw [F.map_add]
    exact pushNat_add ..

namespace Hom

def pushFamilyHom (m : X ⟶ Y) : pushFamily F hx ⟶ pushFamily F hy where
  app i := m.push _ (hx i) (hy i)
  naturality _ _ _ := (pushNat_naturality _ (hx _) (hx _) (hy _) (hy _) m).symm

lemma pushFamilyHom_id : pushFamilyHom F hx hx (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun i => push_id _ (hx i))

lemma pushFamilyHom_comp (m : X ⟶ Y) (n : Y ⟶ Z) :
    pushFamilyHom F hx hz (m ≫ n) = m.pushFamilyHom F hx hy ≫ n.pushFamilyHom F hy hz :=
  NatTrans.ext (funext fun i => push_comp _ (hx i) (hy i) (hz i) m n)

end Hom
end
end Band

section
variable {X Y Z : Wide V C}
  (hx : ∀ i, X.CanPush (F.obj i)) (hy : ∀ i, Y.CanPush (F.obj i))
  (hz : ∀ i, Z.CanPush (F.obj i))

/-- Pushforward diagram along a family of additive functors. -/
def pushFamily : I ⥤ Wide V D where
  obj i := X.push _ (hx i)
  map f := pushNat (F.map f) (hx _) (hx _)
  map_id _ := by rw [F.map_id, pushNat_id]
  map_comp _ _ := by rw [F.map_comp, pushNat_comp]

lemma pushFamily_strict : WStrict (pushFamily F hx) :=
  ⟨fun _ => pushNat_fits _ _ _⟩

instance [Nonempty V] [Preadditive I] [F.Additive] : (pushFamily F hx).Additive where
  map_add {_ _ _ _} := by
    dsimp only [pushFamily]
    rw [F.map_add]
    exact pushNat_add ..

namespace Hom

def pushFamilyHom (m : X ⟶ Y) : pushFamily F hx ⟶ pushFamily F hy where
  app i := m.push _ (hx i) (hy i)
  naturality _ _ _ := (pushNat_naturality _ (hx _) (hx _) (hy _) (hy _) m).symm

lemma pushFamilyHom_id : pushFamilyHom F hx hx (𝟙 X) = 𝟙 _ :=
  NatTrans.ext (funext fun i => push_id _ (hx i))

lemma pushFamilyHom_comp (m : X ⟶ Y) (n : Y ⟶ Z) :
    pushFamilyHom F hx hz (m ≫ n) = m.pushFamilyHom F hx hy ≫ n.pushFamilyHom F hy hz :=
  NatTrans.ext (funext fun i => push_comp _ (hx i) (hy i) (hz i) m n)

end Hom
end

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
