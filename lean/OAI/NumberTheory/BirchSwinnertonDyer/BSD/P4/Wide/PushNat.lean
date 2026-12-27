module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict

/-! Push along natural transformations. -/

@[expose] public section
noncomputable section

universe v v' u u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type}
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
variable {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
variable (α : F ⟶ G) (β : G ⟶ H)

namespace Band
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom

variable {X Y : Band C} (xf : X.CanPush F) (xg : X.CanPush G) (xh : X.CanPush H)

def pushNat : X.push F xf ⟶ X.push G xg :=
  (Rep.strict (fun k l => α.app (X.B k l)) (fun _ _ => α.naturality _)).hom

theorem pushNat_fits : (pushNat α xf xg).Fits 1 := Rep.strict_fits _ _

@[reassoc (attr := simp)]
theorem pushNat_app (k l) :
    (pushNat α xf xg).app ((pushNat_fits _ _ _).refl k) ((pushNat_fits _ _ _).refl l) =
      α.app (X.B k l) := Rep.strict_app _ _ _ _

@[simp]
theorem pushNat_id : pushNat (𝟙 F) xf xf = 𝟙 _ :=
  ext_strict (pushNat_fits _ _ _) (Fits.id _) (by simp)

@[reassoc]
theorem pushNat_comp : pushNat α xf xg ≫ pushNat β xg xh = pushNat (α ≫ β) xf xh := by
  have a := pushNat_fits α xf xg
  have b := pushNat_fits β xg xh
  apply ext_strict (a.trans b) (pushNat_fits _ _ _)
  intro k l
  rw [← app_app (a.refl k) (a.refl l) (b.refl k) (b.refl l)]
  simp

@[reassoc]
theorem pushNat_naturality (yf : Y.CanPush F) (yg : Y.CanPush G) (m : X ⟶ Y) :
    m.push F xf yf ≫ pushNat α yf yg = pushNat α xf xg ≫ m.push G xg yg := by
  refine Hom.ext _ _ fun k l => ?_
  obtain ⟨_,hk⟩ := m.low k
  obtain ⟨_,hl⟩ := m.high l
  have a := pushNat_fits α xf xg
  have b := pushNat_fits α yf yg
  refine ⟨_,_,(hk.push F xf yf).comp (b.refl _),(hl.push F xf yf).comp (b.refl _),
    (a.refl _).comp (hk.push G xg yg), (a.refl _).comp (hl.push G xg yg),?_⟩
  rw [← app_app (hk.push F xf yf) (hl.push F xf yf) (b.refl _) (b.refl _),
      ← app_app (a.refl _) (a.refl _) (hk.push G xg yg) (hl.push G xg yg),
      pushNat_app, pushNat_app, m.push_app F xf yf hk hl, m.push_app G xg yg hk hl]
  exact α.naturality _


@[simp]
theorem pushNat_zero : pushNat 0 xf xg = 0 :=
  ext_strict (pushNat_fits _ _ _) (Fits.zero _ _ _) (by simp)

@[simp]
theorem pushNat_add (α' : F ⟶ G) :
    pushNat (α + α') xf xg = pushNat α xf xg + pushNat α' xf xg := by
  have a := pushNat_fits α xf xg
  have b := pushNat_fits α' xf xg
  apply ext_strict (pushNat_fits _ _ _) (a.add b)
  intro k l
  rw [app_add (a.refl k) (a.refl l) (b.refl k) (b.refl l)]
  simp

def pushNatAdd : (F ⟶ G) →+ (X.push F xf ⟶ X.push G xg) :=
  ⟨⟨fun a => pushNat a xf xg,pushNat_zero ..⟩,fun _ _ => pushNat_add ..⟩

end Band


variable {X Y : Wide V C} (xf : X.CanPush F) (xg : X.CanPush G) (xh : X.CanPush H)

theorem pushNat_intertwines {a} (ha : X.High a) :
    Intertwines (X:=X.push F xf) (Y:=X.push G xg)
      (fun v => Band.pushNat α (xf.band v) (xg.band v)) ha ha (α.app (X.E a)) where
  allows v := (Band.pushNat_fits _ (xf.band v) _).refl _
  test v l := ⟨l, (Band.pushNat_fits _ (xf.band v) _).refl _, by
    rw [Band.pushNat_app]
    exact α.naturality _⟩

def pushNat : X.push F xf ⟶ X.push G xg where
  localMap v := Band.pushNat α (xf.band v) (xg.band v)
  fee := ⟨1, fun v => Band.pushNat_fits _ (xf.band v) _⟩
  preserves ha := ⟨_,ha,_,pushNat_intertwines α xf xg ha⟩

@[simp] theorem pushNat_localMap (v) :
    (pushNat α xf xg).localMap v = Band.pushNat α (xf.band v) (xg.band v) := rfl

theorem pushNat_fits : (pushNat α xf xg).Fits 1 := fun v => Band.pushNat_fits _ (xf.band v) _

@[simp] theorem pushNat_id : pushNat (𝟙 F) xf xf = 𝟙 _ :=
  Hom.ext _ _ fun v => Band.pushNat_id (xf.band v)

@[reassoc]
theorem pushNat_comp : pushNat α xf xg ≫ pushNat β xg xh = pushNat (α ≫ β) xf xh :=
  Hom.ext _ _ fun v => Band.pushNat_comp α β (xf.band v) (xg.band v) (xh.band v)


@[reassoc]
theorem pushNat_naturality (yf : Y.CanPush F) (yg : Y.CanPush G) (m : X ⟶ Y) :
    m.push F xf yf ≫ pushNat α yf yg = pushNat α xf xg ≫ m.push G xg yg :=
  Hom.ext _ _ fun v =>
    Band.pushNat_naturality α (xf.band v) (xg.band v) (yf.band v) (yg.band v) (m.localMap v)

variable [Nonempty V]

@[reassoc (attr := simp)] theorem pushNat_onE {a} (ha : X.High a) :
    (pushNat α xf xg).onE ha ha ((pushNat_fits _ _ _).refl a) = α.app (X.E a) :=
  (Hom.intertwines ..).unique (pushNat_intertwines α xf xg ha)

@[simp]
theorem pushNat_zero : pushNat 0 xf xg = 0 :=
  Hom.ext _ _ fun v => Band.pushNat_zero (xf.band v) (xg.band v)

@[simp]
theorem pushNat_add (α' : F ⟶ G) :
    pushNat (α + α') xf xg = pushNat α xf xg + pushNat α' xf xg :=
  Hom.ext _ _ fun v => Band.pushNat_add α (xf.band v) (xg.band v) α'

def pushNatAdd : (F ⟶ G) →+ (X.push F xf ⟶ X.push G xg) :=
  ⟨⟨fun a => pushNat a xf xg,pushNat_zero ..⟩,fun _ _ => pushNat_add ..⟩

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
