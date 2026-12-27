module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Cove.Keep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Test.Socket.SocketDigit

/-!
# Star systems after clock twist

We have archived all arithmetic operations at infinity, at actual
cutoff zero, producing `pondY` and the allied Laurent systems
`pondL` of a Cove. These systems live on static Banach objects,
over the reals.

Twisting gives `pmY` and `pmL`: same objects; arrows now series
in the polynomial-moment system. Projection and β still intertwine.
One can always read these as entire series afterwards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Depth P3.Vol P3.Stars Slice

namespace Pond
variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {W : M → Window}
    {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
    {X Y Z : Pond p W (PropCat C)} {E : Type*} [Category* E]

namespace KeepsTime
variable (h : X.KeepsTime) (k : Y.KeepsTime) (l : Z.KeepsTime)

lemma twistMap_app (f : X ⟶ Y) (a) :
    (h.twistMap k f).app a = (PMCat.static C).map (f.app a) := rfl

lemma twistMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    h.twistMap l (f ≫ g) = h.twistMap k f ≫ k.twistMap l g :=
  hom_ext fun _ => (PMCat.static C).map_comp ..

lemma twistMap_id : h.twistMap h (𝟙 X) = 𝟙 _ :=
  hom_ext fun _ => (PMCat.static C).map_id _

lemma twistMap_add (f g : X ⟶ Y) :
    h.twistMap k (f + g) = h.twistMap k f + h.twistMap k g :=
  hom_ext fun _ => (PMCat.static C).map_add ..

lemma twistMap_square {Z' : Pond p W (PropCat C)} (l' : Z'.KeepsTime)
    {f : X ⟶ Y} {g : Y ⟶ Z'} {f' : X ⟶ Z} {g' : Z ⟶ Z'}
    (e : f ≫ g = f' ≫ g') :
    h.twistMap k f ≫ k.twistMap l' g = h.twistMap l f' ≫ l.twistMap l' g' := by
  rw [← twistMap_comp,← twistMap_comp,e]

/-- Step formula with an arbitrary clock frame at the old center. -/
lemma twist_step' {a b} (e : Step p W a b) (s : b.Socket) (hs : s.j = a.center) :
    h.twist.step e = (PMCat.static C).map (X.step e) ≫ (h.clock s).exp := by
  rw [twist_step,h.exp_congr s e.socket hs]

end KeepsTime

@[instance_reducible]
def twistFunctor (F : E ⥤ Pond p W (PropCat C)) (h : ∀ i, (F.obj i).KeepsTime) :
    E ⥤ Pond p W (PMCat C) where
  obj i := (h i).twist
  map f := (h _).twistMap (h _) (F.map f)
  map_id i := by rw [F.map_id,KeepsTime.twistMap_id]
  map_comp f g := by rw [F.map_comp,← KeepsTime.twistMap_comp]

instance [Preadditive E] (F : E ⥤ Pond p W (PropCat C)) [F.Additive] (h) :
    (twistFunctor F h).Additive where
  map_add {i j _ _} :=
    (congrArg ((h i).twistMap (h j)) F.map_add).trans ((h i).twistMap_add (h j) _ _)

end Pond

namespace OpenPort
open P2 Log Wide Shore
local notation "Places" => Place ℚ

abbrev WetCat (R : Realization) := PMCat (Ban ℝ R.P.up)
@[instance_reducible]
def mist (R : Realization) : StaticCat R ⥤ WetCat R := PMCat.static _

instance (R : Realization) : (mist R).Additive := by unfold mist; infer_instance

namespace Cove
variable {B : Basin} (c : Cove B)

@[instance_reducible]
def pmLs (v : Places) : Primary ⥤ c.Systems (WetCat B.R) :=
  Pond.twistFunctor (c.pondLs v) (fun Y => c.keepL Y v)

instance (v) : (c.pmLs v).Additive := by unfold pmLs; infer_instance

@[instance_reducible]
def pmYs : Entries c.S ⥤ c.Systems (WetCat B.R) :=
  Pond.twistFunctor c.pondYs c.keepY

instance : c.pmYs.Additive := by unfold pmYs; infer_instance

section
variable (Y : Primary) (v : Places)

@[instance_reducible]
def pmL := (c.keepL Y v).twist
abbrev clockL {a : c.Test} := (c.keepL Y v).clock (a := a)

lemma pmL_laws : (c.pmL Y v).Laws := (c.keepL Y v).twist_laws
lemma pmL_split : (c.pmL Y v).toSlice.Split :=
  (c.keepL Y v).twist_split (c.pondL_split Y v)

variable {a b : c.Test}

lemma pmL_step (e : c.Step a b) :
    (c.pmL Y v).step e =
    (mist B.R).map ((c.pondL Y v).step e) ≫ (c.clockL Y v e.socket).exp :=
  (c.keepL Y v).twist_step e

end


section
variable (Y : Entries c.S)

@[instance_reducible]
def pmY := (c.keepY Y).twist
abbrev clockY {a : c.Test} := (c.keepY Y).clock (a := a)

lemma pmY_laws : (c.pmY Y).Laws := (c.keepY Y).twist_laws
lemma pmY_split : (c.pmY Y).toSlice.Split :=
  (c.keepY Y).twist_split (c.pondY_split Y)

variable {a b : c.Test}

lemma pmY_step (e : c.Step a b) :
    (c.pmY Y).step e =
    (mist B.R).map ((c.pondY Y).step e) ≫ (c.clockY Y e.socket).exp :=
  (c.keepY Y).twist_step e

end

abbrev pmLCoeff (v : Places) {Y Z : Primary} (f : Y ⟶ Z) : c.pmL Y v ⟶ c.pmL Z v :=
  (c.pmLs v).map f

lemma pmLCoeff_app (v : Places) {Y Z : Primary} (f : Y ⟶ Z) (a) :
    (c.pmLCoeff v f).app a = (mist B.R).map ((c.pondLCoeff v f).app a) := rfl


abbrev pmYCoeff {Y Z : Entries c.S} (f : Y ⟶ Z) : c.pmY Y ⟶ c.pmY Z :=
  (c.pmYs).map f

lemma pmYCoeff_app {Y Z : Entries c.S} (f : Y ⟶ Z) (a) :
    (c.pmYCoeff f).app a = (mist B.R).map ((c.pondYCoeff f).app a) := rfl

@[instance_reducible]
def pmProj (Y : Entries c.S) (v : opens c.S) : c.pmL Y.obj v ⟶ c.pmY Y :=
  (c.keepL Y.obj v).twistMap (c.keepY Y) (c.pondProj Y v)

@[reassoc]
lemma pmProj_natural (v : opens c.S) {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pmLCoeff v f.hom ≫ c.pmProj Z v =
    c.pmProj Y v ≫ c.pmYCoeff f :=
  Pond.KeepsTime.twistMap_square (c.keepL _ _) (c.keepL _ _) (c.keepY _) (c.keepY _)
    (c.pondProj_natural v f)

@[instance_reducible]
def pmBeta (Y : Primary) : c.pmL Y arch ⟶ c.pmL Y.shadow arch :=
  (c.keepL Y arch).twistMap (c.keepL Y.shadow arch) (c.pondBeta Y)

@[reassoc]
lemma pmBeta_natural {Y Z : Primary} (f : Y ⟶ Z) :
    c.pmLCoeff arch f ≫ c.pmBeta Z =
    c.pmBeta Y ≫ c.pmLCoeff arch (glassCoeff f) :=
  Pond.KeepsTime.twistMap_square (c.keepL _ _) (c.keepL _ _) (c.keepL _ _) (c.keepL _ _)
    (c.pondBeta_natural f)

lemma pmL_narrow {h : ℝ} (le : h ≤ c.h) (Y : Primary) (v : Places) :
    (c.narrow le).pmL Y v = (c.pmL Y v).restrict (c.narrow_le le) := rfl

lemma pmL_relabel {N : Type} [Finite N] (s : N → c.M) (Y : Primary) (v : Places) :
    (c.relabel s).pmL Y v = (c.pmL Y v).relabel s := rfl


lemma pmY_narrow {h : ℝ} (le : h ≤ c.h) (Y : Entries c.S) :
    (c.narrow le).pmY Y = (c.pmY Y).restrict (c.narrow_le le) := rfl

lemma pmY_relabel {N : Type} [Finite N] (s : N → c.M) (Y : Entries c.S) :
    (c.relabel s).pmY Y = (c.pmY Y).relabel s := rfl

end Cove
end OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
