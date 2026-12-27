module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower

/-! # Compatibility with the square-root union

The functor `Depth.growth`, used throughout this formalization on
propagators in the plane, realizes the union of levels of square-root
growth on a disk, after holomorphic substitution. This file exhibits
its objects as nurseries and checks that its morphisms have the agreed
meaning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3 Vol Germ Precision

namespace BSD.Depth.Lv

variable {S : Probe} [S.Saturated] {D : Disk} {X Y : EntCat (Ban ℂ S)}

lemma focus_acts {s t : Speed} {f : X ⟶ Y} {b : stage X ⟶ stage Y}
    (h : Acts f s t b) (g : Hol D) :
    Operates ((g.coneCat _).map f) (geo half s) (geo half t) ((g.cone _).map b) := by
  rw [geo_half,geo_half]
  exact h.emits.focus b.isEntire g

/-- Implementation of `cone ⋙ reader` (same objects, potentially different
term for the map on morphisms). -/
structure Channel (g : Hol D) (i : Index) (S : Probe) [S.Saturated] where
  lift {A B : Entire (Ban ℂ S)} (f : A ⟶ B) :
    ((reader i D).obj ((g.cone _).obj A) ⟶ (reader i D).obj ((g.cone _).obj B))
  eq {A B : Entire (Ban ℂ S)} (f : A ⟶ B) :
    lift f = (reader i D).map ((g.cone _).map f)

namespace Channel

variable {g : Hol D} {i : Index} (c : Channel g i S)

@[instance_reducible] def F : Entire (Ban ℂ S) ⥤ (i.site S).RAb where
  obj A := (reader i D).obj ((g.cone _).obj A)
  map := c.lift
  map_id _ := by rw [c.eq,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  map_comp _ _ := by rw [c.eq,c.eq,c.eq,Functor.map_comp,Functor.map_comp]

lemma rise (X : EntCat (Ban ℂ S)) {s t : Speed} (e : s ≤ t) :
    c.F.map (Depth.raise X e) =
      (reader i D).map (Room.rise ((g.coneCat _).obj X) half e).jump := by
  refine (c.eq _).trans (congrArg (reader i D).map ?_)
  exact (focus_acts (acts_raise X e) g).unique_of_eq (Room.operates _)
    (CategoryTheory.Functor.map_id ..)

@[instance_reducible] def nursery (X : EntCat (Ban ℂ S)) :
    Nursery half (reader i D) ((g.coneCat _).obj X) where
  pool := (growth c.F).obj X
  leg := growthι c.F X
  rise e := by erw [← c.rise X e]; exact growthι_raise ..
  hom_ext h := growth_ext _ h
  has_desc p h := ⟨_, growthι_desc c.F X p (fun e => by rw [c.rise]; exact h e)⟩

lemma pools (f : X ⟶ Y) :
    Pools (c.nursery X) (c.nursery Y) ((g.coneCat _).map f) ((growth c.F).map f) := by
  refine .test fun s => ?_
  obtain ⟨t,b,h⟩ := f.exists_acts s
  exact ⟨_,_,focus_acts h g, (h.naturality c.F).trans (congrArg (· ≫ _) (c.eq b))⟩

@[instance_reducible] def canonical (g : Hol D) (i : Index) : Channel g i S :=
  ⟨_,fun _ => rfl⟩

@[instance_reducible] def self (i : Index) (D : Disk) : Channel (Hol.self D) i S :=
  ⟨(O i D).map, fun f => (arcSelf i f).symm⟩

end Channel

abbrev oldNursery (i : Index) (D : Disk) (X : EntCat (Ban ℂ S)) :=
  (Channel.self i D).nursery X

lemma oldPools (i : Index) (D : Disk) (f : X ⟶ Y) :
    Pools (oldNursery i D X) (oldNursery i D Y)
      (((Hol.self D).coneCat _).map f) ((growth (O i D)).map f) :=
  (Channel.self i D).pools f

lemma oldLeg (i : Index) (D : Disk) (X : EntCat (Ban ℂ S)) (s : Speed) :
    (oldNursery i D X).leg s = growthι (O i D) X s := rfl

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
