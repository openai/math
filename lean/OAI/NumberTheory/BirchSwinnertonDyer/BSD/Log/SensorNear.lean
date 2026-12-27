module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Near
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len

/-!
# The repetition square

If rank is measured by sensors, the near-rank quotient is faithfully
realized by the sensor-family quotient. Using this at bumped budget
and precision gives the bottom of a commutative square

    VP    →   SensorPi
    ↓            ↓
    Near  →   sensor Cat.

All four functors are faithful if sensor lengths are faithful.
The one on the right is also exact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.Log

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {I J : Type}

namespace SizeSystem

variable (E : SizeSystem C) (b : Budget I)

abbrev Expanded := E.Cat b.error

/-- Repeat a sensor family down into the quotient. -/
@[instance_reducible]
def echo : SensorPi C I ⥤ E.Expanded b :=
  { SensorPi.pull Prod.fst ⋙ E.Q b.error with
    obj := fun X => (E.Q b.error).obj ((SensorPi.pull Prod.fst).obj X) }

instance : PreservesFiniteLimits (E.echo b) :=
  comp_preservesFiniteLimits (SensorPi.pull Prod.fst) (E.Q b.error)
instance : PreservesFiniteColimits (E.echo b) :=
  comp_preservesFiniteColimits (SensorPi.pull Prod.fst) (E.Q b.error)
instance : (E.echo b).Additive := Functor.additive_of_preserves_binary_products _

lemma echo_obj (X : SensorPi C I) :
    (E.echo b).obj X = (E.Q b.error).obj ((SensorPi.pull Prod.fst).obj X) := rfl

lemma echo_map {X Y : SensorPi C I} (f : X ⟶ Y) :
    (E.echo b).map f = (E.Q b.error).map ((SensorPi.pull Prod.fst).map f) := rfl

lemma echo_faithful (h : E.Faithful) : (E.echo b).Faithful where
  map_injective {X Y f g} he := by
    rw [← sub_eq_zero] at he ⊢
    rw [← Functor.map_sub, echo_map, E.map_zero_iff] at he
    funext z
    apply ((E.len z.2).rk_eq_zero (h _) _).mp
    have e := b.error_repeat (f := E.rankMass (f-g)) he z.1
    exact le_bot_iff.mp
      ((le_iSup (fun d => (E.len d).rk ((f-g) (z.1,d))) z.2).trans e.le)

end SizeSystem

namespace SensorSystem

variable {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
    {X Y : VP L b S}
    {r : Rank R} {F : SensorSystem R C} (h : F.Measures r) (ρ : ErrorRate I)

namespace Measures

include h

lemma sense_faithful : (F.sense (L := L) (b := b) (S := S)).Faithful where
  map_injective {X Y f g} he := by
    rw [← sub_eq_zero] at he ⊢
    rw [← Functor.map_sub] at he
    apply VP.Hom.ext
    intro i
    rw [VP.Hom.raw_zero]
    exact h.detects (fun d => congrArg (fun e => e (i,d)) he)

lemma rankMass_sense (f : X ⟶ Y) :
    F.rankMass (F.sense.map f) = fun i => ENNReal.ofReal (r.vp f i) :=
  funext (fun i => h (f.raw i))

lemma QSense_zero_iff (f : X ⟶ Y) : (F.QSense ρ).map f = 0 ↔ r.Tiny ρ f := by
  rw [QSense_map, F.map_zero_iff, h.rankMass_sense]
  rfl

/-- Realize the near-rank category in the sensor-family quotient. -/
@[instance_reducible]
def realize : r.Near ρ L b S ⥤ F.Cat ρ :=
  r.lift ρ (F.QSense ρ) (fun _ _ f => (h.QSense_zero_iff ρ f).mpr)

instance : (h.realize (L := L) (b := b) (S := S) ρ).Additive := by
  unfold realize
  infer_instance

lemma realize_obj (X : VP L b S) :
    (h.realize ρ).obj ((r.Q ρ).obj X) = (F.QSense ρ).obj X := rfl

lemma realize_map (f : X ⟶ Y) :
    (h.realize ρ).map ((r.Q ρ).map f) = (F.QSense ρ).map f := rfl

instance : (h.realize (L := L) (b := b) (S := S) ρ).Faithful where
  map_injective := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨g⟩
    change (F.QSense ρ).map f = (F.QSense ρ).map g → (r.Q ρ).map f = (r.Q ρ).map g
    rw [r.map_eq_iff, ← sub_eq_zero, ← Functor.map_sub, h.QSense_zero_iff]
    exact id

lemma square :
    F.sense (L := L) (S := S) ⋙ F.echo b = r.echo b ⋙ h.realize b.error := rfl

lemma square_map (f : X ⟶ Y) :
    (h.realize b.error).map ((r.echo b).map f) = (F.echo b).map (F.sense.map f) := rfl

lemma realize_pull (s : J → I) {c} (le : (b.comp s).Le c)
    {T : J → Subring R} (hs : ∀ j, S (s j) ≤ T j) {τ} (hr : ρ.pull s ≤ τ)
    {A B : r.Near ρ L b S} (f : A ⟶ B) :
    (h.realize τ).map ((r.pull ρ s le hs hr).map f) =
      (F.pull s hr).map ((h.realize ρ).map f) := by
  obtain ⟨f⟩ := f
  exact (F.pull_map s hr (F.sense.map f)).symm

end Measures

end SensorSystem

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
