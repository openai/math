module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
## Transport by additive functors

Data and morphisms transport if exactness survives (`CanPush`);
in particular this holds in the presence of splittings.
-/

@[expose] public section
noncomputable section

universe v v' u u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type}
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

@[instance_reducible] def Splitting.map {A B Z : C} {i : A ⟶ B} {p : B ⟶ Z}
    (s : Splitting i p) : Splitting (F.map i) (F.map p) where
  r := F.map s.r
  s := F.map s.s
  zero := by rw [← F.map_comp, s.zero, F.map_zero]
  i_r := by rw [← F.map_comp, s.i_r, F.map_id]
  s_p := by rw [← F.map_comp, s.s_p, F.map_id]
  total := by simpa using congrArg F.map s.total

@[instance_reducible] def BandData.pushData (X : BandData C) : BandData D where
  B k l := F.obj (X.B k l)
  tr hk hl := F.map (X.tr hk hl)
  empty h := F.map_isZero (X.empty h)
  tr_refl _ _ := by simp
  tr_tr _ _ _ _ := by rw [← F.map_comp, X.tr_tr]

@[instance_reducible] def Data.pushData (X : Data V C) : Data V D where
  ceil := X.ceil
  floor := X.floor
  localData v := (X.localData v).pushData F
  E a := F.obj (X.E a)
  inc ha ab := F.map (X.inc ha ab)
  read v _ l _ ha hk := F.map (X.read v l ha hk)
  inc_refl _ := by simp
  inc_inc _ _ _ := by rw [← F.map_comp, X.inc_inc]
  inc_read _ _ _ _ _ _ := by rw [← F.map_comp, X.inc_read]
  read_tr v _ _ _ _ _ ha hk hk' hl := by simpa only [BandData.pushData, Functor.map_comp] using congrArg F.map (X.read_tr v ha hk hk' hl)

@[instance_reducible] def BandData.Basis.pushBasis {X : BandData C} (W : X.Basis) :
    (X.pushData F).Basis where
  split hk hl := (W.split hk hl).map F

@[instance_reducible] def Data.Basis.pushBasis {X : Data V C} (W : X.Basis) :
    (X.pushData F).Basis where
  localBasis v := (W.localBasis v).pushBasis F
  bump ha ab := (W.bump ha ab).map F
  detect ha hb ab := (W.detect ha hb ab).map F

def Band.CanPush (X : Band C) : Prop := (X.pushData F).Exact
def CanPush (X : Wide V C) : Prop := (X.pushData F).Exact

@[instance_reducible] def Band.push (X : Band C) (hX : X.CanPush F) : Band D :=
  ⟨X.pushData F,hX⟩

@[instance_reducible] def push (X : Wide V C) (hX : X.CanPush F) : Wide V D :=
  ⟨X.pushData F,hX⟩

theorem Band.Frame.canPush {X : Band C} (W : X.Frame) : X.CanPush F :=
  (W.pushBasis F).exact

theorem Frame.canPush {X : Wide V C} (W : X.Frame) : X.CanPush F :=
  (W.pushBasis F).exact

theorem canPush_of_split (X : Wide V C) (hX : X.IsSplit) : X.CanPush F :=
  (hX.basis.pushBasis F).exact

@[instance_reducible] def Band.Frame.push {X : Band C} (W : X.Frame) :
    (X.push F (W.canPush F)).Frame := W.pushBasis F

@[instance_reducible] def Frame.push {X : Wide V C} (W : X.Frame) :
    (X.push F (W.canPush F)).Frame := W.pushBasis F

@[simp] theorem Band.push_toBandData (X : Band C) (hX : X.CanPush F) :
    (X.push F hX).toBandData = X.pushData F := rfl

@[simp] theorem push_toData (X : Wide V C) (hX : X.CanPush F) :
    (X.push F hX).toData = X.pushData F := rfl

theorem CanPush.band {F : C ⥤ D} [F.Additive] {X : Wide V C} (hX : X.CanPush F) (v) :
    (X.band v).CanPush F := Data.Exact.band hX v

@[simp] theorem push_band (X : Wide V C) (hX : X.CanPush F) (v) :
    (X.push F hX).band v = (X.band v).push F (hX.band v) := rfl

@[simp] theorem BandData.pushData_B (X : BandData C) (k l) :
    (X.pushData F).B k l = F.obj (X.B k l) := rfl
@[simp] theorem BandData.pushData_tr (X : BandData C) {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) :
    (X.pushData F).tr hk hl = F.map (X.tr hk hl) := rfl

namespace Data
variable (X : Data V C)
@[simp] theorem pushData_ceil : (X.pushData F).ceil = X.ceil := rfl
@[simp] theorem pushData_floor : (X.pushData F).floor = X.floor := rfl
@[simp] theorem pushData_localData (v) :
    (X.pushData F).localData v = (X.localData v).pushData F := rfl

@[simp] theorem pushData_E (a) : (X.pushData F).E a = F.obj (X.E a) := rfl
@[simp] theorem pushData_inc {a b} (ha : X.High a) (ab : a ≤ b) :
    (X.pushData F).inc ha ab = F.map (X.inc ha ab) := rfl
@[simp] theorem pushData_read (v) {k} (l) {a} (ha : X.High a) (hk : k ≤ -a v) :
    (X.pushData F).read v l ha hk = F.map (X.read v l ha hk) := rfl
end Data

/-! ### Band morphisms -/
namespace Band.Hom
variable {X Y Z : Band C} (hX : X.CanPush F) (hY : Y.CanPush F) (hZ : Z.CanPush F)
variable (m p : X ⟶ Y) (n : Y ⟶ Z)

def pushRep : Rep (X.push F hX) (Y.push F hY) where
  Allows := m.Allows
  mono := Allows.mono
  exists_toll := m.fits
  app hk hl := F.map (m.app hk hl)
  tr_app _ _ _ _ := by simp [← F.map_comp]
  app_tr _ _ _ _ := by simp [← F.map_comp]

def push : X.push F hX ⟶ Y.push F hY := (m.pushRep F hX hY).hom

variable {k l k' l' : ℝ} {m}

theorem Allows.push (h : m.Allows k k') : (m.push F hX hY).Allows k k' :=
  (m.pushRep F hX hY).allows h

theorem Fits.push {t} (h : m.Fits t) : (m.push F hX hY).Fits t :=
  fun _ => (h _).push F hX hY

variable (m)
@[reassoc]
theorem push_app (hk : m.Allows k k') (hl : m.Allows l l') :
    (m.push F hX hY).app (hk.push F hX hY) (hl.push F hX hY) = F.map (m.app hk hl) :=
  (m.pushRep F hX hY).hom_app hk hl

@[simp]
theorem push_id : push F hX hX (𝟙 X) = 𝟙 _ := by
  refine ext _ _ fun k l =>
    ⟨k,l,(Allows.id X le_rfl).push F hX hX,(Allows.id X le_rfl).push F hX hX,
     Allows.id _ le_rfl, Allows.id _ le_rfl,?_⟩
  rw [push_app _ _ _ _ (Allows.id X le_rfl) (Allows.id X le_rfl),
    app_id_self, F.map_id, app_id_self]
  rfl

theorem push_comp : push F hX hZ (m ≫ n) = m.push F hX hY ≫ n.push F hY hZ := by
  refine ext _ _ fun k l => ?_
  obtain ⟨i,a⟩ := m.low k
  obtain ⟨_,c⟩ := n.low i
  obtain ⟨j,d⟩ := n.high l
  obtain ⟨_,b⟩ := m.high j
  have e := app_app (a.push F hX hY) (b.push F hX hY) (c.push F hY hZ) (d.push F hY hZ)
  rw [m.push_app F hX hY a b, n.push_app F hY hZ c d, ← F.map_comp, app_app] at e
  exact ⟨_,_,_,_,_,_,(push_app F hX hZ _ (a.comp c) (b.comp d)).trans e⟩

@[simp]
theorem push_zero : push F hX hY 0 = 0 :=
  ext _ _ fun k l => ⟨k,l,_,_,Allows.zero ..,Allows.zero ..,
    (push_app F hX hY _ (Allows.zero ..) (Allows.zero ..)).trans (by simp)⟩

@[simp]
theorem push_add : (m+p).push F hX hY = m.push F hX hY + p.push F hX hY := by
  obtain ⟨_,hm,hp⟩ := m.both p
  refine ext_fits ((hm.add hp).push F hX hY)
    ((hm.push F hX hY).add (hp.push F hX hY)) fun k l => ?_
  rw [app_add ((hm k).push F hX hY) ((hm l).push F hX hY)
        ((hp k).push F hX hY) ((hp l).push F hX hY),
      push_app _ _ _ _ ((hm k).add (hp k)) ((hm l).add (hp l)),
      app_add (hm k) (hm l) (hp k) (hp l), F.map_add,
      push_app _ _ _ _ (hm k) (hm l), push_app _ _ _ _ (hp k) (hp l)]

def pushAdd : (X ⟶ Y) →+ (X.push F hX ⟶ Y.push F hY) :=
  ⟨⟨push F hX hY, push_zero ..⟩,fun x y => push_add F hX hY x y⟩

@[simp]
theorem push_neg : (-m).push F hX hY = -(m.push F hX hY) := map_neg (pushAdd ..) m

@[simp]
theorem push_sub : (m-p).push F hX hY = m.push F hX hY - p.push F hX hY :=
  map_sub (pushAdd ..) m p

@[simp]
theorem push_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).push F hX hY = ∑ i ∈ s, (f i).push F hX hY :=
  map_sum (pushAdd ..) f s

end Band.Hom

namespace Intertwines
variable {X Y : Wide V C} (hX : X.CanPush F) (hY : Y.CanPush F)
variable {m : ∀ v, X.band v ⟶ Y.band v} {a b} {ha : X.High a} {hb : Y.High b}

theorem push {f} (h : Intertwines m ha hb f) :
    Intertwines (X:=X.push F hX) (Y:=Y.push F hY)
      (fun v => (m v).push F (hX.band v) (hY.band v)) ha hb (F.map f) where
  allows v := (h.allows v).push F _ _
  test v l := by
    obtain ⟨_,hl,e⟩ := h.test v l
    refine ⟨_,hl.push F _ _,?_⟩
    rw [(m v).push_app _ _ _ (h.allows v) hl]
    exact ((F.map_comp _ _).symm.trans (congrArg F.map e)).trans (F.map_comp _ _)

end Intertwines

namespace Hom
variable {X Y Z : Wide V C} (hX : X.CanPush F) (hY : Y.CanPush F) (hZ : Z.CanPush F)
variable (m p : X ⟶ Y) (n : Y ⟶ Z)

def push : X.push F hX ⟶ Y.push F hY where
  localMap v := (m.localMap v).push F (hX.band v) (hY.band v)
  fee := let ⟨_,h⟩ := m.fits; ⟨_,fun v => (h v).push F _ _⟩
  preserves ha := let ⟨_,hb,_,h⟩ := m.preserves ha; ⟨_,hb,_,h.push F hX hY⟩

@[simp]
theorem localMap_push (v) :
    (m.push F hX hY).localMap v = (m.localMap v).push F (hX.band v) (hY.band v) := rfl

theorem Allows.push {m : X ⟶ Y} {a b} (h : m.Allows a b) : (m.push F hX hY).Allows a b :=
  fun v => (h v).push F _ _

theorem Fits.push {m : X ⟶ Y} {f} (h : m.Fits f) : (m.push F hX hY).Fits f :=
  fun v => (h v).push F _ _

@[simp]
theorem push_id : push F hX hX (𝟙 X) = 𝟙 _ :=
  ext _ _ fun v => Band.Hom.push_id F (hX.band v)

theorem push_comp : push F hX hZ (m ≫ n) = m.push F hX hY ≫ n.push F hY hZ :=
  ext _ _ fun v =>
    Band.Hom.push_comp F (hX.band v) (hY.band v) (hZ.band v) (m.localMap v) (n.localMap v)

variable [Nonempty V]

@[reassoc]
theorem push_onE {a b} (ha : X.High a) (hb : Y.High b) (h : m.Allows a b) :
    (m.push F hX hY).onE ha hb (h.push F hX hY) = F.map (m.onE ha hb h) :=
  (intertwines ..).unique ((m.intertwines ha hb h).push F hX hY)

@[simp]
theorem push_zero : push F hX hY 0 = 0 :=
  ext _ _ fun v => Band.Hom.push_zero F (hX.band v) (hY.band v)

@[simp]
theorem push_add : (m+p).push F hX hY = m.push F hX hY + p.push F hX hY :=
  ext _ _ fun v =>
    Band.Hom.push_add F (hX.band v) (hY.band v) (m.localMap v) (p.localMap v)

def pushAdd : (X ⟶ Y) →+ (X.push F hX ⟶ Y.push F hY) :=
  ⟨⟨push F hX hY, push_zero ..⟩,fun x y => push_add F hX hY x y⟩

@[simp]
theorem push_neg : (-m).push F hX hY = -(m.push F hX hY) := map_neg (pushAdd ..) m

@[simp]
theorem push_sub : (m-p).push F hX hY = m.push F hX hY - p.push F hX hY :=
  map_sub (pushAdd ..) m p

@[simp]
theorem push_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).push F hX hY = ∑ i ∈ s, (f i).push F hX hY :=
  map_sum (pushAdd ..) f s

end Hom
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
