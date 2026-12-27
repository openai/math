module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory

/-!
Internal kinetic stars. We use these actual short-span systems from
the P4 open port; in particular compared with the paired complex by
formal faces upon any realization.
-/
open Depth P3.Stars P3.Vol OpenPort

section
variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {W : M → Window}
variable {C D : Type*} [Category* C] [Category* D] [Preadditive D]
variable (F : C ⥤ Pond p W D) (h : ∀ Y, (F.obj Y).Laws)

/-- Systems underlying a pond functor. -/
def asStars : C ⥤ Slice.Test p ⥤ D where
  obj Y := (h Y).toLaws.system
  map f := Slice.Hom.toNat (Pond.Hom.slice (F.map f)) _ _
  map_id Y := NatTrans.ext (funext fun a =>
    congrArg (fun f => Pond.Hom.app f a) (F.map_id Y))
  map_comp f g := NatTrans.ext (funext fun a =>
    congrArg (fun f => Pond.Hom.app f a) (F.map_comp f g))

instance [Preadditive C] [F.Additive] : (asStars F h).Additive where
  map_add := NatTrans.ext (funext fun a =>
    congrArg (fun f => Pond.Hom.app f a) F.map_add)

end

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)

def cold (B : Basin) : StaticCat B.R ⥤ EntCat (Ban ℂ B.R.P.up) :=
  PropCat.complexify _ ⋙ EntCat.static _

def thaw (B : Basin) : WetCat B.R ⥤ EntCat (Ban ℂ B.R.P.up) :=
  PMCat.entire _ ⋙ EntCat.complexify _

instance : (thaw B).Additive := by unfold thaw; infer_instance

open Functor in
/-- The short star system. -/
def system : Entries S ⥤ Test ⥤ EntCat (Ban ℂ B.R.P.up) :=
  asStars (inlet B S hs).pmYs (inlet B S hs).pmY_laws ⋙
  (whiskeringLeft ..).obj (route B) ⋙ (whiskeringRight ..).obj (thaw B)

lemma system_arr (Y : Entries S) {a b} (h : a ≤ b) :
    ((system B S hs).obj Y).map (homOfLE h) =
    (thaw B).map (((inlet B S hs).pmY Y).arr (leOfHom ((route B).map (homOfLE h)))) :=
  rfl

lemma system_map {X Y : Entries S} (f : X ⟶ Y) (a) :
    ((system B S hs).map f).app a =
    (thaw B).map (((inlet B S hs).pmYCoeff f).app ((route B).obj a)) :=
  rfl

instance : (system B S hs).Additive where
  map_add {X Y f g} := NatTrans.ext (funext fun a => by
    change _ = ((system B S hs).map f).app a + ((system B S hs).map g).app a
    rw [system_map,system_map,system_map]
    rw [Cove.pmYCoeff,(inlet B S hs).pmYs.map_add]
    exact (thaw B).map_add)

lemma thaw_mist {X Y : StaticCat B.R} (f : X ⟶ Y) :
    (thaw B).map ((mist B.R).map f) = (cold B).map f :=
  EntCat.complexify_static_map _ f

lemma system_map_cold {X Y : Entries S} (f : X ⟶ Y) (a) :
    ((system B S hs).map f).app a =
    (cold B).map (((inlet B S hs).pondYCoeff f).app ((route B).obj a)) :=
  thaw_mist B _

lemma system_arr_zero (Y : Entries S) {a b} (h : a ≤ b) :
    (EntCat.static _).map (EntCat.coeff (((system B S hs).obj Y).map (homOfLE h)) 0) =
    (cold B).map (((inlet B S hs).pondY Y).arr (leOfHom ((route B).map (homOfLE h)))) :=
  congrArg (cold B).map (((inlet B S hs).keepY Y).head_step
    (.arr (leOfHom ((route B).map (homOfLE h)))))

instance : (cold B).Additive := by unfold cold; infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
