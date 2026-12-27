module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
## Transport along a faithful functor

When pushing along a faithful additive functor (that preserves
exactness of the systems in question) the allowances of a morphism
do not increase, and morphisms push injectively.

We can even use `faithfulPush` for a model of transport defined
literally on all band components, with definitionally equal
allowances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive] [F.Faithful]

namespace Band.Hom

variable {X Y : Band C} (hX : X.CanPush F) (hY : Y.CanPush F) (m : X ⟶ Y)

def faithfulPush : X.push F hX ⟶ Y.push F hY where
  rep := m.pushRep F hX hY
  maximal := by
    rintro k l ⟨_,_,hk,hl,e⟩
    exact m.maximal ⟨_,_,hk,hl,F.map_injective (e.trans (F.map_zero ..).symm)⟩

theorem faithfulPush_eq : m.faithfulPush F hX hY = m.push F hX hY :=
  ext_app _ _ fun _ _ _ _ hk hl _ _ => (m.push_app F hX hY hk hl).symm

theorem push_allows (k l) :
    (m.push F hX hY).Allows k l ↔ m.Allows k l := by
  rw [← m.faithfulPush_eq F]
  rfl

theorem push_fits (t) :
    (m.push F hX hY).Fits t ↔ m.Fits t :=
  forall_congr' fun _ => push_allows ..

theorem injective_push :
    Function.Injective (push F hX hY) := by
  intro m n e
  rw [← m.faithfulPush_eq F, ← n.faithfulPush_eq F] at e
  exact ext_app _ _ fun _ _ _ _ hk hl _ _ => F.map_injective (congr_app e hk hl)

@[simp] theorem faithfulPush_allows (k l) :
    (m.faithfulPush F hX hY).Allows k l ↔ m.Allows k l := Iff.rfl

@[simp] theorem faithfulPush_fits (t) :
    (m.faithfulPush F hX hY).Fits t ↔ m.Fits t := Iff.rfl

@[simp] theorem faithfulPush_app {k l i j}
    (hk : (m.faithfulPush F hX hY).Allows k i) (hl : (m.faithfulPush F hX hY).Allows l j) :
    (m.faithfulPush F hX hY).app hk hl = F.map (m.app hk hl) := rfl

theorem faithfulPush_injective : Function.Injective (faithfulPush F hX hY) := by
  simpa only [funext (faithfulPush_eq F hX hY)] using injective_push F hX hY

end Band.Hom

namespace Hom

variable {X Y : Wide V C} (hX : X.CanPush F) (hY : Y.CanPush F) (m : X ⟶ Y)

def faithfulPush : X.push F hX ⟶ Y.push F hY where
  localMap v := (m.localMap v).faithfulPush F (hX.band v) (hY.band v)
  fee := m.fee
  preserves ha := by
    simp_rw [Band.Hom.faithfulPush_eq]
    exact (m.push F hX hY).preserves ha

theorem faithfulPush_eq : m.faithfulPush F hX hY = m.push F hX hY :=
  ext _ _ fun v => (m.localMap v).faithfulPush_eq F _ _

@[simp] theorem localMap_faithfulPush (v) :
    (m.faithfulPush F hX hY).localMap v =
    (m.localMap v).faithfulPush F (hX.band v) (hY.band v) := rfl

theorem push_allows (k l) :
    (m.push F hX hY).Allows k l ↔ m.Allows k l := by
  rw [← m.faithfulPush_eq F]
  rfl

theorem push_fits (t) :
    (m.push F hX hY).Fits t ↔ m.Fits t :=
  by rw [← m.faithfulPush_eq F]; rfl

theorem injective_push :
    Function.Injective (push F hX hY) := by
  intro m n e
  exact ext _ _ fun v =>
    Band.Hom.injective_push F (hX.band v) (hY.band v) (congrArg (localMap · v) e)

@[simp] theorem faithfulPush_allows (k l) :
    (m.faithfulPush F hX hY).Allows k l ↔ m.Allows k l := Iff.rfl

@[simp] theorem faithfulPush_fits (t) :
    (m.faithfulPush F hX hY).Fits t ↔ m.Fits t := Iff.rfl

@[simp] theorem faithfulPush_onE [Nonempty V] {a b} (ha : X.High a) (hb : Y.High b)
    (h : (m.faithfulPush F hX hY).Allows a b) :
    (m.faithfulPush F hX hY).onE ha hb h = F.map (m.onE ha hb h) := by
  rw [congr_onE (m.faithfulPush_eq F hX hY)]
  exact m.push_onE ..

theorem faithfulPush_injective : Function.Injective (faithfulPush F hX hY) := by
  simpa only [funext (faithfulPush_eq F hX hY)] using injective_push F hX hY

end Hom
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
