module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Coastline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Smudge

/-!
# Finite rim markings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)

open P3.Raw

abbrev crag (s : B.Rim) := B.rock (B.bay s)

lemma crag_valid (s : B.Rim) : (B.crag s).Valid B.toContext := B.rock_valid (B.bay s)

lemma crag_via {s t : B.Rim} (h : s ≤ t) : (B.crag s).Via (B.crag t) :=
  B.rock_via (a := B.bay s) (b := B.bay t) h

lemma coast_map {s t : B.Rim} (h : s ≤ t) :
    ((B.coast y).map (homOfLE h)).under =
      (B.crag_valid s).ferry (B.crag_valid t) (B.crag_via h) Y := rfl

lemma coast_coeff (f : Y ⟶ Z) (s) :
    ((B.coastCoeff y z f).app s).under = ((B.crag_valid s).coeff f).carry := rfl

abbrev blank := Sheet.base B.toContext

lemma crag_base (s : B.Rim) : (B.crag s).base = B.blank := rfl

abbrev rimSea (Y : Primary) (s : B.Rim) := (B.crag_valid s).shore Y
abbrev rimReel (Y : Primary) (s : B.Rim) := (B.rimSea Y s).reel (Air.lee J)

@[instance_reducible] def mintQ : C := (B.ash J).obj B.blank.lamp.rational
abbrev mint : IP C := IP.const.obj (B.mintQ J)


@[instance_reducible] def rimπ (s : B.Rim) (v : p.S) :
    (B.rimN J y).obj s ⟶ (B.rimReel J Y s v).laur :=
  biproduct.π _ v

lemma rimπ_ext {s} {A} {f g : A ⟶ (B.rimN J y).obj s}
    (h : ∀ v, f ≫ B.rimπ J y s v = g ≫ B.rimπ J y s v) : f = g :=
  biproduct.hom_ext f g h

open Rec.Scribe in
private lemma bank_π {s : Finset Nat.Primes} {a b : Restrict B.R s}
    (f : a ⟶ b) (v : s) :
    (Restrict.bank (Air.lee J) s).map f ≫ biproduct.π _ v =
      biproduct.π _ v ≫ (f.under.reel (Air.lee J) v).laurMap := by
  unfold Restrict.bank
  rw [sound_map,biproduct.map_π]
  rfl

@[reassoc] lemma rimN_π {s t : B.Rim} (h : s ≤ t) (v) :
    (B.rimN J y).map (homOfLE h) ≫ B.rimπ J y t v =
      B.rimπ J y s v ≫
        (((B.crag_valid s).ferry (B.crag_valid t) (B.crag_via h) Y).reel (Air.lee J) v).laurMap :=
  bank_π B J ((B.coast y).map (homOfLE h)) v


@[reassoc] lemma rimNMap_π (f : Y ⟶ Z) (s v) :
    (B.rimNMap J y z f).app s ≫ B.rimπ J z s v =
      B.rimπ J y s v ≫ (((B.crag_valid s).coeff f).carry.reel (Air.lee J) v).laurMap :=
  bank_π B J ((B.coastCoeff y z f).app s) v

@[reassoc] lemma rimJ_π (s v) :
    (B.rimJ J y).app s ≫ B.rimπ J y s v =
      (B.rimSea Y s).merLocal (Air.lee J) p.S v :=
  Restrict.toBank_π (Air.lee J) p.S ((B.coast y).obj s) v


variable (m : Marking Y) (e : p.Admits m.E) (u : p.Admits Primary.unit)

abbrev smudge (s : B.Rim) (v : Nat.Primes) :=
  m.smudge (B.crag_valid s) B.blank v (Air.lee J)

def dash (s) : B.mint J ⟶ (B.rimN J e).obj s :=
  biproduct.lift (fun v => (B.smudge J m s v).pour)

@[reassoc] lemma dash_π (s v) :
    B.dash J m e s ≫ B.rimπ J e s v = (B.smudge J m s v).pour :=
  biproduct.lift_π _ _

def swipeB : B.Shoreline (B.rimN J e) (B.mint J) where
  go := B.dash J m e
  across {s t} h := by
    refine B.rimπ_ext _ _ fun v => ?_
    rw [assoc,rimN_π,dash_π_assoc,Wide.Band.Local.pour_map,dash_π]
    exact congrArg Wide.Band.Local.pour
      (m.smudge_ferry _ _ _ _ _ (B.crag_base s) (B.crag_base t) (B.crag_via h))


@[reassoc] lemma swipeB_π (s v) :
    (B.swipeB J m e).go s ≫ B.rimπ J e s v = (B.smudge J m s v).pour :=
  B.dash_π ..

@[reassoc] lemma swipeB_unit (s v) :
    (B.swipeB J m e).go s ≫ (B.rimNMap J e u m.π).app s ≫ B.rimπ J u s v =
      (Marking.gloss (B.crag_valid s) B.blank v (Air.lee J)).pour := by
  rw [rimNMap_π, swipeB_π_assoc, Wide.Band.Local.pour_map]
  exact congrArg Wide.Band.Local.pour (m.smudge_pi _ _ _ _ (B.crag_base s))

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
