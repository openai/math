module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage

/-! # Bare bearing sensors

Predicate that at wide test packets, a seed arrow reads prescribed quotient.
Applicable to any mask. No upgrades claimed by this file.
 -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

section

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

abbrev program := (x.stage U).bill F m
abbrev tower := (program x U F m).studio
abbrev seed := (program x U F m).seeds.Obj
abbrev showSeed := (x.scene U F m).gen c
abbrev mat (s : seed x U F m) (t : (tower x U F m).test.Packet) :=
  (program x U F m).plate s t.val

section
variable {C : Type*} [Category* C]

/-- Square up to target isomorphism. -/
def Align {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (i : X ≅ X') :=
  ∃ j : Y ≅ Y', f ≫ j.hom = i.hom ≫ g

def Reads {H : Heart} (A : Mint H) {X Y : A.metal.C.Obj} (f : X ⟶ Y)
    {m : H.C} (k : Sb m) (i : X ≅ A.up.obj m) :=
  Align f (A.up.map k.proj) i

end

def Bears (wide : Qty → Prop) (R : Recipe U (x.lamp m) Z) (z : Z)
    (s : seed x U F m) {J : (x.venue U c F m).C.Obj} (u : (showSeed x U c F m).obj s ⟶ J) :=
  ∀ {A : Mint (tower x U F m).heart} {a : ℝ}, A.Good a →
    ∀ (d : (tower x U F m).Sightline F.cone c A) (t : (tower x U F m).test.Packet)
      (h : (tower x U F m).roll.live s t), wide (mat x U F m s t).tag.width →
      Reads A (((tower x U F m).seen F.cone c A t).map u)
        (R.k (mat x U F m s t).tag.width (mat x U F m s t).box z) (d.iso s t h)

end

namespace Align

variable {C D : Type*} [Category* C] [Category* D]
  {X Y X' Y' X'' Y'' : C}
  {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
  {i : X ≅ X'} {i' : X' ≅ X''}

theorem refl (f : X ⟶ Y) : Align f f (Iso.refl _) :=
  ⟨Iso.refl _, by simp⟩

theorem symm (a : Align f g i) : Align g f i.symm := by
  obtain ⟨j,h⟩ := a
  exact ⟨j.symm, by rw [← cancel_mono j.hom]; simp [h]⟩

theorem trans (a : Align f g i) (b : Align g k i') : Align f k (i ≪≫ i') := by
  obtain ⟨j,h⟩ := a
  obtain ⟨j',h'⟩ := b
  exact ⟨j ≪≫ j', by rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h,
    Category.assoc, h', ← Category.assoc]⟩

theorem map (a : Align f g i) (F : C ⥤ D) :
    Align (F.map f) (F.map g) (F.mapIso i) := by
  obtain ⟨j,h⟩ := a
  exact ⟨F.mapIso j, by simpa using congrArg F.map h⟩

theorem nat (f : X ⟶ Y) {F G : C ⥤ D} (e : F ≅ G) :
    Align (F.map f) (G.map f) (e.app X) :=
  ⟨e.app Y, e.hom.naturality f⟩

end Align

/-- A sensor with its target. -/
structure Sensor {C : Type*} [Category* C] (W : C) where
  target : C
  arrow : W ⟶ target

instance {C : Type*} [Category* C] (W : C) : Nonempty (Sensor W) :=
  ⟨⟨W,𝟙 W⟩⟩

def Sensor.pick {C : Type*} [Category* C] {W : C}
    (p : ∀ {J}, (W ⟶ J) → Prop) : Sensor W :=
  Classical.epsilon (fun v => p v.arrow)

theorem Sensor.pick_spec {C : Type*} [Category* C] {W : C}
    (p : ∀ {J}, (W ⟶ J) → Prop) (h : ∃ J, ∃ u : W ⟶ J, p u) :
    p (Sensor.pick p).arrow := by
  obtain ⟨J,u,h⟩ := h
  exact Classical.epsilon_spec (p := fun v : Sensor W => p v.arrow) ⟨⟨J,u⟩,h⟩

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable (wide : Qty → Prop) (R : Recipe U (x.lamp m) (Set Unit))
variable (s : seed x U F m)

/-- A total function for use in families. -/
def radio : Sensor ((showSeed x U c F m).obj s) :=
  Sensor.pick (Bears x U c F m wide R Set.univ s)

theorem radio_bears
    (h : ∃ J, ∃ u : (showSeed x U c F m).obj s ⟶ J, Bears x U c F m wide R Set.univ s u) :
    Bears x U c F m wide R Set.univ s (radio x U c F m wide R s).arrow := by
  unfold radio
  exact Sensor.pick_spec (Bears x U c F m wide R Set.univ s) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
