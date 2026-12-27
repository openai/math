module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Faithful
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive

/-!
## Wide systems over a subring

A wide system with a supported frame lifts to one over the
subring. Morphisms there correspond to morphisms here with
support. As the unused `E` needn't be supported we replace them
by zero (at high anchors we use `enter` to compare). We arrange
as many other things as possible definitionally, e.g. on band
maps (`Allows`, `app`); forgetting explicitly via `raw` round trips;
only the section action `onE` uses a choice as usual.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide
open Log

variable {V : Type} {R : Type*} [Ring R] {S : Subring R}

@[instance_reducible]
def Splitting.Over.lift {X Y Z : RawOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {s : Splitting f.raw g.raw} (h : s.Over S) : Splitting f g where
  r := RawOver.liftHom s.r h.r
  s := RawOver.liftHom s.s h.s
  zero := Proj.Hom.raw_ext s.zero
  i_r := Proj.Hom.raw_ext s.i_r
  s_p := Proj.Hom.raw_ext s.s_p
  total := Proj.Hom.raw_ext s.total

namespace Band

structure Liftable (X : Band (Raw R)) (S : Subring R) : Prop where
  exists_frame : ∃ F : X.Frame, F.Over S

namespace Liftable

variable {X : Band (Raw R)} (h : X.Liftable S)

include h

theorem over : X.Over S := h.exists_frame.choose_spec.obj
theorem mono {S' : Subring R} (e : S ≤ S') : X.Liftable S' :=
  ⟨⟨_, h.exists_frame.choose_spec.mono e⟩⟩

@[instance_reducible]
def data : BandData (RawOver S) where
  B k l := RawOver.lift _ (h.over.B k l)
  tr hk hl := RawOver.liftHom _ (h.over.tr hk hl)
  empty e := (Limits.IsZero.iff_id_eq_zero _).mpr (Proj.Hom.raw_ext
    ((Limits.IsZero.iff_id_eq_zero _).mp (X.empty e)))
  tr_refl _ _ := Proj.Hom.raw_ext (X.tr_refl ..)
  tr_tr _ _ _ _ := Proj.Hom.raw_ext (X.tr_tr ..)

@[instance_reducible]
def basis {F : X.Frame} (hF : F.Over S) : h.data.Basis where
  split hk hl := (hF.split hk hl).lift

@[instance_reducible]
def lift : Band (RawOver S) :=
  (h.basis h.exists_frame.choose_spec).toBand

@[instance_reducible]
def frame {F : X.Frame} (hF : F.Over S) : h.lift.Frame := h.basis hF

theorem canForget : h.lift.CanPush (RawOver.forget S) := X.concat

theorem forget_lift : h.lift.push (RawOver.forget S) h.canForget = X := rfl

end Liftable

variable {X Y Z : Band (Raw R)}
variable (hX : X.Liftable S) (hY : Y.Liftable S) (hZ : Z.Liftable S)

variable {m : X ⟶ Y}

@[instance_reducible]
def Hom.Over.lift (hm : m.Over S) : hX.lift ⟶ hY.lift where
  rep := {
    Allows := m.Allows
    mono := Allows.mono
    exists_toll := m.fits
    app hk hl := RawOver.liftHom _ (hm.app hk hl)
    tr_app _ _ hk hl := Proj.Hom.raw_ext (m.tr_app _ _ hk hl)
    app_tr hk hl _ _ := Proj.Hom.raw_ext (m.app_tr hk hl _ _)
  }
  maximal := by
    rintro k l ⟨_,_,hk,hl,e⟩
    exact m.maximal ⟨_,_,hk,hl,congrArg Proj.Hom.raw e⟩

namespace Liftable

variable (f f' : hX.lift ⟶ hY.lift)

@[instance_reducible]
def raw : X ⟶ Y :=
  f.faithfulPush _ hX.canForget hY.canForget

theorem raw_eq_push : hX.raw hY f = f.push _ hX.canForget hY.canForget :=
  f.faithfulPush_eq ..

theorem raw_injective : Function.Injective (hX.raw hY) :=
  Hom.faithfulPush_injective ..

@[simp] theorem raw_over : (hX.raw hY f).Over S :=
  ⟨fun hk hl => (f.app hk hl).raw_over⟩

@[simp] theorem raw_lift (hm : m.Over S) : hX.raw hY (hm.lift hX hY) = m := rfl

@[simp] theorem lift_raw : (hX.raw_over hY f).lift hX hY = f := rfl

@[simp] theorem raw_id : hX.raw hX (𝟙 _) = 𝟙 _ := by
  rw [raw_eq_push]; exact Hom.push_id ..

-- `hY` needed only on RHS; Lean may infer via dependent types.
@[simp] theorem raw_comp (g : hY.lift ⟶ hZ.lift) :
    hX.raw hZ (f ≫ g) = hX.raw hY f ≫ hY.raw hZ g := by
  rw [raw_eq_push, raw_eq_push, raw_eq_push]; exact Hom.push_comp ..

@[simp] theorem raw_zero : hX.raw hY 0 = 0 := by
  rw [raw_eq_push]; exact Hom.push_zero ..

@[simp] theorem raw_add :
    hX.raw hY (f + f') = hX.raw hY f + hX.raw hY f' := by
  rw [raw_eq_push, raw_eq_push, raw_eq_push]; exact Hom.push_add ..

def rawAdd : (hX.lift ⟶ hY.lift) →+ (X ⟶ Y) :=
  ⟨⟨_,hX.raw_zero hY⟩,fun x y => hX.raw_add hY x y⟩

@[simp] theorem raw_neg : hX.raw hY (-f) = -hX.raw hY f := map_neg (rawAdd ..) _

@[simp] theorem raw_sub : hX.raw hY (f - f') = hX.raw hY f - hX.raw hY f' :=
  map_sub (rawAdd ..) _ _

@[simp] theorem raw_sum {ι : Type*} (s : Finset ι) (g : ι → (hX.lift ⟶ hY.lift)) :
    hX.raw hY (∑ i ∈ s, g i) = ∑ i ∈ s, hX.raw hY (g i) :=
  map_sum (rawAdd ..) g s

@[simp] theorem raw_allows (a b) : (hX.raw hY f).Allows a b ↔ f.Allows a b := Iff.rfl

@[simp] theorem raw_fits (t) : (hX.raw hY f).Fits t ↔ f.Fits t := Iff.rfl

theorem raw_app {k l i j} (hk : f.Allows k i) (hl : f.Allows l j) :
    (hX.raw hY f).app hk hl = (f.app hk hl).raw := rfl

end Liftable

variable (hm : m.Over S)

@[simp] theorem Hom.Over.lift_allows (a b) :
    (hm.lift hX hY).Allows a b ↔ m.Allows a b := Iff.rfl

@[simp] theorem Hom.Over.lift_fits (t) :
    (hm.lift hX hY).Fits t ↔ m.Fits t := Iff.rfl

@[simp] theorem Hom.Over.raw_lift_app {k l i j} (hk : m.Allows k i) (hl : m.Allows l j) :
    ((hm.lift hX hY).app hk hl).raw = m.app hk hl := rfl

end Band

/-! Local helpers for moving along an equality `U.raw = A`. -/
namespace CastSee

variable {A B D : Raw R} {U V₁ W : RawOver S}
variable (i : U.raw = A) (j : V₁.raw = B) (k : W.raw = D)

/-- Look through an object equality. Inducting this way ensures
`see rfl rfl` returns exactly the raw morphism. -/
def see (f : U ⟶ V₁) : A ⟶ B :=
  i ▸ j ▸ f.raw

def take (f : A ⟶ B) (h : f.over S) : U ⟶ V₁ := by
  cases i; cases j
  exact RawOver.liftHom f h

theorem ext {f g : U ⟶ V₁} (e : see i j f = see i j g) : f = g := by
  cases i; cases j; exact Proj.Hom.raw_ext e

theorem over (f : U ⟶ V₁) : (see i j f).over S := by
  cases i; cases j; exact f.raw_over

theorem see_id : see i i (𝟙 _) = 𝟙 _ := by cases i; rfl

theorem see_comp (f : U ⟶ V₁) (g : V₁ ⟶ W) :
    see i k (f ≫ g) = see i j f ≫ see j k g := by cases i; cases j; cases k; rfl

theorem see_take (f : A ⟶ B) (h : f.over S) :
    see i j (take i j f h) = f := by cases i; cases j; rfl

def split {f : A ⟶ B} {g : B ⟶ D} {s : Splitting f g}
    (hs : s.Over S) (hf : f.over S) (hg : g.over S) :
    Splitting (take i j f hf) (take j k g hg) := by
  cases i; cases j; cases k; exact hs.lift

def detect {f : A ⟶ B} {s : SplitMono f}
    (hs : s.retraction.over S) (hf : f.over S) :
    SplitMono (take i j f hf) := by
  cases i; cases j
  exact ⟨RawOver.liftHom _ hs,Proj.Hom.raw_ext s.id⟩

def enter (h : A.over S) : RawOver.lift A h ≅ U := by cases i; exact Iso.refl _

theorem room (h : A.over S) (h' : B.over S) (f : U ⟶ V₁) :
    ((enter i h).hom ≫ f ≫ (enter j h').inv).raw = see i j f := by
  cases i; cases j
  change (𝟙 U ≫ f ≫ 𝟙 V₁).raw = f.raw
  rw [Category.comp_id,Category.id_comp]

theorem left (h : A.over S) (f : U ⟶ V₁) :
    ((enter i h).hom ≫ f).raw = see i rfl f := by
  cases i; simp [enter]; rfl

end CastSee

structure Liftable (X : Wide V (Raw R)) (S : Subring R) : Prop where
  exists_frame : ∃ F : X.Frame, F.Over S

namespace Liftable

variable {X : Wide V (Raw R)} (h : X.Liftable S)

include h

theorem over : X.Over S := h.exists_frame.choose_spec.obj
theorem mono {S' : Subring R} (e : S ≤ S') : X.Liftable S' :=
  ⟨⟨_, h.exists_frame.choose_spec.mono e⟩⟩

theorem band (v) : (X.band v).Liftable S :=
  ⟨⟨_, h.exists_frame.choose_spec.band v⟩⟩

open scoped ZeroObject

def stub (a : Pole V) : RawOver S :=
  if ha : X.High a then RawOver.lift _ (h.over.E ha) else 0

theorem here {a} (ha : X.High a) : (h.stub a).raw = X.E a := by
  rw [stub,_root_.dite_eq_left ha]; rfl
@[instance_reducible]
def data : Data V (RawOver S) where
  ceil := X.ceil
  floor := X.floor
  localData v := (h.band v).data
  E := h.stub
  inc ha e := CastSee.take (h.here ha) (h.here (Data.High.mono ha e)) _ (h.over.inc ha e)
  read v _ l _ ha hk := CastSee.take (h.here ha) rfl _ (h.over.read v l ha hk)
  inc_refl ha := CastSee.ext (h.here ha) (h.here ha) <| by
    rw [CastSee.see_id, CastSee.see_take]
    exact X.inc_refl _
  inc_inc ha e e' :=
    CastSee.ext (h.here ha) (h.here (Data.High.mono ha (e.trans e'))) <| by
      rw [CastSee.see_comp _ (h.here (Data.High.mono ha e)),
          CastSee.see_take, CastSee.see_take, CastSee.see_take]
      exact X.inc_inc ..
  inc_read ha e _ _ _ _ :=
    CastSee.ext (h.here ha) rfl <| by
      rw [CastSee.see_comp _ (h.here (Data.High.mono ha e)),
          CastSee.see_take, CastSee.see_take, CastSee.see_take]
      exact X.inc_read ..
  read_tr _ _ _ _ _ _ ha _ _ _ := CastSee.ext (h.here ha) rfl <| by
    rw [CastSee.see_comp _ rfl, CastSee.see_take, CastSee.see_take]
    exact X.read_tr ..

@[instance_reducible]
def basis {F : X.Frame} (hF : F.Over S) : h.data.Basis where
  localBasis v := (h.band v).basis (hF.band v)
  bump ha e := CastSee.split (h.here ha) (h.here (ha.mono e.le)) rfl (hF.bump ha e) _ _
  detect ha hb e := CastSee.detect (h.here hb) rfl (hF.detect ha hb e) _

@[instance_reducible]
def lift : Wide V (RawOver S) :=
  (h.basis h.exists_frame.choose_spec).toWide

@[instance_reducible]
def frame {F : X.Frame} (hF : F.Over S) : h.lift.Frame := h.basis hF

theorem isSplit : h.lift.IsSplit :=
  (h.frame h.exists_frame.choose_spec).isSplit

theorem lift_band (v) : h.lift.band v = (h.band v).lift := rfl

theorem raw_lift_E {a} (ha : X.High a) : (h.lift.E a).raw = X.E a := h.here ha

def enter {a} (ha : X.High a) : RawOver.lift _ (h.over.E ha) ≅ h.lift.E a :=
  CastSee.enter (h.here ha) _

theorem see_read (v l) {k a} (ha : X.High a) (hk : k ≤ -a v) :
    CastSee.see (h.raw_lift_E ha) rfl (h.lift.read v l ha hk) = X.read v l ha hk :=
  CastSee.see_take ..

theorem enter_read (v l) {k a} (ha : X.High a) (hk : k ≤ -a v) :
    ((h.enter ha).hom ≫ h.lift.read v l ha hk).raw = X.read v l ha hk :=
  (CastSee.left ..).trans (h.see_read ..)

theorem enter_inc {a b} (ha : X.High a) (e : a ≤ b) :
    ((h.enter ha).hom ≫ h.lift.inc ha e ≫ (h.enter (ha.mono e)).inv).raw = X.inc ha e :=
  (CastSee.room ..).trans (CastSee.see_take ..)
end Liftable

variable {X Y Z : Wide V (Raw R)}
variable (hX : X.Liftable S) (hY : Y.Liftable S) (hZ : Z.Liftable S)

variable {m : X ⟶ Y}

theorem Liftable.intertwines {a b}
    (ha : X.High a) (hb : Y.High b)
    (u : ∀ v, hX.lift.band v ⟶ hY.lift.band v)
    (g : hX.lift.E a ⟶ hY.lift.E b) :
    Intertwines u ha hb g ↔
    Intertwines (X:=X) (Y:=Y)
      (fun v => (hX.band v).raw (hY.band v) (u v)) ha hb
      (CastSee.see (hX.raw_lift_E ha) (hY.raw_lift_E hb) g) := by
  constructor
  · intro h
    refine ⟨h.allows,fun v l => ?_⟩
    obtain ⟨_,hl,e⟩ := h.test v l
    apply congrArg (CastSee.see (hX.raw_lift_E ha) rfl) at e
    rw [CastSee.see_comp _ rfl,CastSee.see_comp _ (hY.raw_lift_E hb),
      see_read,see_read] at e
    exact ⟨_,hl,e⟩
  · intro h
    refine ⟨h.allows,fun v l => ?_⟩
    obtain ⟨_,hl,e⟩ := h.test v l
    refine ⟨_,hl,CastSee.ext (hX.raw_lift_E ha) rfl ?_⟩
    rw [CastSee.see_comp _ rfl,CastSee.see_comp _ (hY.raw_lift_E hb),
      see_read,see_read]
    exact e

@[instance_reducible]
def Hom.Over.lift (hm : m.Over S) : hX.lift ⟶ hY.lift where
  localMap v := (hm.localMap v).lift (hX.band v) (hY.band v)
  fee := m.fee
  preserves ha := by
    obtain ⟨b,hb,_,h⟩ := m.preserves ha
    have e : m.Allows _ _ := h.allows
    refine ⟨b,hb,CastSee.take (hX.raw_lift_E ha) (hY.raw_lift_E hb) _ (hm.onE ha hb e),?_⟩
    rw [Liftable.intertwines,CastSee.see_take]
    exact m.intertwines ..

namespace Liftable

variable (f f' : hX.lift ⟶ hY.lift)

@[instance_reducible]
def raw : X ⟶ Y where
  localMap v := (hX.band v).raw (hY.band v) (f.localMap v)
  fee := f.fee
  preserves ha :=
    let ⟨_,hb,_,h⟩ := f.preserves ha
    ⟨_,hb,_,(intertwines ..).mp h⟩

theorem raw_injective : Function.Injective (hX.raw hY) := fun _ _ e =>
  Hom.ext _ _ fun v =>
    (hX.band v).raw_injective (hY.band v) (congrArg (Hom.localMap · v) e)

theorem localMap_raw (v) :
    (hX.raw hY f).localMap v = (hX.band v).raw (hY.band v) (f.localMap v) := rfl

@[simp] theorem raw_lift (hm : m.Over S) : hX.raw hY (hm.lift hX hY) = m := rfl

@[simp] theorem raw_id : hX.raw hX (𝟙 _) = 𝟙 _ :=
  Hom.ext _ _ fun v => (hX.band v).raw_id

-- `hY` needed only on RHS; Lean may infer via dependent types.
@[simp] theorem raw_comp (g : hY.lift ⟶ hZ.lift) :
    hX.raw hZ (f ≫ g) = hX.raw hY f ≫ hY.raw hZ g :=
  Hom.ext _ _ fun v => (hX.band v).raw_comp (hY.band v) (hZ.band v) _ _

@[simp] theorem raw_allows (a b) : (hX.raw hY f).Allows a b ↔ f.Allows a b := Iff.rfl

@[simp] theorem raw_fits (t) : (hX.raw hY f).Fits t ↔ f.Fits t := Iff.rfl

variable [Nonempty V]

theorem raw_onE {a b} (ha : X.High a) (hb : Y.High b) (e : f.Allows a b) :
    (hX.raw hY f).onE ha hb e = CastSee.see (hX.raw_lift_E ha) (hY.raw_lift_E hb) (f.onE ha hb e) :=
  ((hX.raw hY f).intertwines ..).unique ((intertwines ..).mp (f.intertwines ..))

@[simp] theorem raw_over : (hX.raw hY f).Over S where
  localMap v := (hX.band v).raw_over (hY.band v) (f.localMap v)
  onE _ _ _ := by rw [raw_onE]; exact CastSee.over _ _ _

@[simp] theorem lift_raw : (hX.raw_over hY f).lift hX hY = f := rfl

@[simp] theorem raw_zero : hX.raw hY 0 = 0 :=
  Hom.ext _ _ fun v => (hX.band v).raw_zero (hY.band v)

@[simp] theorem raw_add :
    hX.raw hY (f + f') = hX.raw hY f + hX.raw hY f' :=
  Hom.ext _ _ fun v => (hX.band v).raw_add (hY.band v) _ _

def rawAdd : (hX.lift ⟶ hY.lift) →+ (X ⟶ Y) :=
  ⟨⟨_,hX.raw_zero hY⟩,fun x y => hX.raw_add hY x y⟩

@[simp] theorem raw_neg : hX.raw hY (-f) = -hX.raw hY f := map_neg (rawAdd ..) _

@[simp] theorem raw_sub : hX.raw hY (f - f') = hX.raw hY f - hX.raw hY f' :=
  map_sub (rawAdd ..) _ _

@[simp] theorem raw_sum {ι : Type*} (s : Finset ι) (g : ι → (hX.lift ⟶ hY.lift)) :
    hX.raw hY (∑ i ∈ s, g i) = ∑ i ∈ s, hX.raw hY (g i) :=
  map_sum (rawAdd ..) g s

end Liftable

variable (hm : m.Over S)

@[simp] theorem Hom.Over.lift_allows (a b) :
    (hm.lift hX hY).Allows a b ↔ m.Allows a b := Iff.rfl

@[simp] theorem Hom.Over.lift_fits (t) :
    (hm.lift hX hY).Fits t ↔ m.Fits t := Iff.rfl

theorem Hom.Over.localMap_lift (v) :
    (hm.lift hX hY).localMap v = (hm.localMap v).lift (hX.band v) (hY.band v) := rfl

theorem Hom.Over.enter_lift_onE [Nonempty V] {a b}
    (ha : X.High a) (hb : Y.High b) (e : m.Allows a b) :
    ((hX.enter ha).hom ≫ (hm.lift hX hY).onE ha hb e ≫ (hY.enter hb).inv).raw =
      m.onE ha hb e :=
  (CastSee.room ..).trans (hX.raw_onE hY (hm.lift hX hY) ha hb e).symm

variable {J : Type*} [Category* J]

structure CanLift (F : J ⥤ Wide V (Raw R)) (S : Subring R) : Prop where
  obj i : (F.obj i).Liftable S
  map {i j} (f : i ⟶ j) : (F.map f).Over S

namespace CanLift

variable {F G : J ⥤ Wide V (Raw R)} (p : CanLift F S) (q : CanLift G S)

@[instance_reducible]
def functor : J ⥤ Wide V (RawOver S) where
  obj i := (p.obj i).lift
  map f := (p.map f).lift _ _
  map_id i := (p.obj i).raw_injective (p.obj i) (by simp)
  map_comp f g := (p.obj _).raw_injective (p.obj _) (by simp)

@[simp] theorem functor_obj (i) : p.functor.obj i = (p.obj i).lift := rfl

@[simp] theorem functor_map {i j} (f : i ⟶ j) :
    p.functor.map f = (p.map f).lift _ _ := rfl

@[instance_reducible]
def nat (α : F ⟶ G) (h : ∀ i, (α.app i).Over S) : p.functor ⟶ q.functor where
  app i := (h i).lift (p.obj i) (q.obj i)
  naturality i j f := (p.obj i).raw_injective (q.obj j) (by simp)

end CanLift
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
