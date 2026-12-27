module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TailMap

/-!
# Space of pane readings

On every face, the outer pro object of all compatible plate readings
above the floor. Equivalent description by the expanding common-end
cubes there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat Category

attribute [local instance_reducible] Tunnel.id
attribute [local instance_reducible] IP.const PIP.const

universe v
variable {p : Cfg}
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E]
    {X : Raw p C} {Y : Raw p D} {Z : Raw p E}
    {x : Valid X} {y : Valid Y} {z : Valid Z}

abbrev markPlate (B : Plate) : Frame p := .eye (.cell B)

def RoofIndex (p : Cfg) [Flooring p] (i : Finset ℝ) :=
  { B : Plate // B.Above p.level ∧ i ⊆ B.face ∧ i.Nonempty }

instance (p : Cfg) [Flooring p] (i) : Preorder (RoofIndex p i) := by unfold RoofIndex; infer_instance

variable [fl : Flooring p]
namespace Valid
variable (x : Valid X)
variable {i j : Finset ℝ}

@[instance_reducible] def roofDiagram (i) : RoofIndex p i ⥤ PIP C where
  obj B := PIP.const.obj (X.sight.cell B.val)
  map h := PIP.const.map (X.sight.act h.le)
  map_id B := by rw [x.sight.act_id,PIP.const.map_id]
  map_comp f g := by rw [← PIP.const.map_comp,x.sight.act_act]

@[instance_reducible] def roof (i) := limit (x.roofDiagram i)

open Classical in
def cell (B : Plate) (high : B.Above p.level) (here : i ⊆ B.face) :
    x.roof i ⟶ PIP.const.obj (X.sight.cell B) :=
  if h : i.Nonempty then
    limit.π (x.roofDiagram i) ⟨B, high, here, h⟩
  else 0


lemma roof_ext {W} {l r : W ⟶ x.roof i}
    (e : ∀ (_ : i.Nonempty) B hi he, l ≫ x.cell B hi he = r ≫ x.cell B hi he) :
    l = r :=
  (limit.isLimit (x.roofDiagram i)).hom_ext (by
    rintro ⟨B,hi,he,n⟩
    simpa only [cell,_root_.dite_eq_left n] using! e n B hi he)

lemma roof_empty : IsZero (x.roof ∅) :=
  (IsZero.iff_id_eq_zero _).mpr (x.roof_ext fun n ↦ (n.ne_empty rfl).elim)

@[reassoc] lemma cell_act {B D : Plate} (bd : B ≤ D) hb hd (he : i ⊆ B.face) :
    x.cell B hb he ≫ PIP.const.map (X.sight.act bd) = x.cell D hd (he.trans bd.1) := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact x.roof_empty.eq_of_src ..
  simpa only [cell,_root_.dite_eq_left n] using! limit.w (x.roofDiagram i)
    (homOfLE (show (⟨B,hb,he,n⟩ : RoofIndex p i) ≤ ⟨D,hd,he.trans bd.1,n⟩ from bd))



section
variable {W : PIP C}
    (r : ∀ B : Plate, B.Above p.level → i ⊆ B.face → (W ⟶ PIP.const.obj (X.sight.cell B)))
    (w : ∀ {B D} (bd : B ≤ D) hb hd he, r B hb he ≫ PIP.const.map (X.sight.act bd) =
      r D hd (he.trans bd.1))

def roofLift : W ⟶ x.roof i :=
  limit.lift (x.roofDiagram i) ⟨W, {
    app := fun B ↦ r B.val B.property.1 B.property.2.1
    naturality := fun _ _ f ↦ (id_comp _).trans (w f.le ..).symm
  }⟩


@[reassoc] lemma roofLift_cell (n : i.Nonempty) (B hi he) :
    x.roofLift r w ≫ x.cell B hi he = r B hi he := by
  rw [cell,_root_.dite_eq_left n,roofLift]
  exact limit.lift_π ..

end

def roofRes (le : i ⊆ j) : x.roof i ⟶ x.roof j :=
  x.roofLift (fun B h k ↦ x.cell B h (le.trans k)) (fun _ _ _ _ ↦ x.cell_act ..)

@[reassoc] lemma roofRes_cell (le : i ⊆ j) (B hi he) :
    x.roofRes le ≫ x.cell B hi he = x.cell B hi (le.trans he) := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact x.roof_empty.eq_of_src ..
  unfold roofRes
  apply roofLift_cell
  · exact fun _ _ _ _ ↦ x.cell_act ..
  exact n.mono le

/-- The pane quotient of the compact readings. -/
@[instance_reducible] def A : Finset ℝ ⥤ PIP C where
  obj := x.roof
  map f := x.roofRes f.le
  map_id _ := x.roof_ext fun _ _ _ _ ↦ by rw [roofRes_cell,id_comp]
  map_comp _ _ := x.roof_ext fun _ _ _ _ ↦ by rw [roofRes_cell,assoc,roofRes_cell,roofRes_cell]

@[reassoc] lemma A_cell (le : i ⟶ j) (B hi he) :
    x.A.map le ≫ x.cell B hi he = x.cell B hi (le.le.trans he) :=
  x.roofRes_cell le.le ..


end Valid
namespace Cfg
variable (p : Cfg) [Flooring p]
abbrev paneSlab (b : ℝ) : Slabs := fun i ↦ ⟨p.level i,b⟩
end Cfg

namespace Valid
variable (x : Valid X)
variable {i : Finset ℝ} (n : i.Nonempty)

open Opposite

/-- The prefix cubes form a cofinal system (among plates *over* i). -/
@[instance_reducible]
def paneIndex (p : Cfg) [Flooring p] (n : i.Nonempty) : ℝᵒᵖ ⥤ RoofIndex p i where
  obj b := ⟨(p.paneSlab b.unop).plate i n,fun _ _ ↦ le_rfl,le_rfl,n⟩
  map h := homOfLE ⟨le_rfl,fun _ _ ↦ ⟨le_rfl,h.unop.le⟩⟩

instance : (paneIndex p n).Initial := by
  rw [CategoryTheory.Functor.initial_iff_of_isCofiltered]
  refine ⟨fun B ↦ ?_,fun _ _ ↦ ⟨_,𝟙 _,Subsingleton.elim _ _⟩⟩
  exact ⟨op (i.sup' n (fun j ↦ (B.val.slab j).hi)),
    ⟨homOfLE ⟨B.property.2.1,fun j hj ↦
      ⟨B.property.1 j (B.property.2.1 hj),Finset.le_sup' (fun j ↦ (B.val.slab j).hi) hj⟩⟩⟩⟩


@[instance_reducible] def paneTower : ℝᵒᵖ ⥤ PIP C :=
  paneIndex p n ⋙ x.roofDiagram i

/-- Cubical pane. -/
abbrev pane (b) : x.A.obj i ⟶ PIP.const.obj (X.sight.cell ((p.paneSlab b).plate i n)) :=
  x.cell _ (fun _ _ ↦ le_rfl) le_rfl

@[instance_reducible] def paneCone : Cone (x.paneTower n) where
  pt := x.A.obj i
  π := {
    app := fun b ↦ x.pane n b.unop
    naturality := fun _ _ _ ↦ (id_comp _).trans (x.cell_act ..).symm
  }

def paneLimit : IsLimit (x.paneCone n) := by
  have w : ∀ b, (Cone.whisker (paneIndex p n) (limit.cone (x.roofDiagram i))).π.app b =
      (x.paneCone n).π.app b := fun b ↦ by
    change _ = x.pane n b.unop
    erw [pane,cell,_root_.dite_eq_left n]; rfl
  refine IsLimit.ofIsoLimit ((CategoryTheory.Functor.Initial.isLimitWhiskerEquiv
    (paneIndex p n) _).symm (limit.isLimit (x.roofDiagram i))) ?_
  exact Cone.ext (Iso.refl _) (fun b ↦ ((id_comp _).trans (w b).symm).symm)


lemma A_empty : IsZero (x.A.obj ∅) := x.roof_empty

structure ASource (x : Valid X) (D : Finset ℝ ⥤ PIP C) where
  empty : IsZero (D.obj ∅)
  read {i : Finset ℝ} (B : Plate) (hi : B.Above p.level) (he : i ⊆ B.face) :
    D.obj i ⟶ PIP.const.obj (X.sight.cell B)
  act {i : Finset ℝ} {B D : Plate} (bd : B ≤ D) hb hd (he : i ⊆ B.face) :
    read B hb he ≫ PIP.const.map (X.sight.act bd) = read D hd (he.trans bd.1)
  res {i j : Finset ℝ} (le : i ⟶ j) B hi he :
    D.map le ≫ read B hi he = read B hi (le.le.trans he)


variable {H : Finset ℝ ⥤ PIP C} (d : x.ASource H)

def liftAHere (i) : H.obj i ⟶ x.A.obj i :=
  x.roofLift d.read d.act

@[reassoc] lemma liftAHere_cell (i B hi he) :
    x.liftAHere d i ≫ x.cell B hi he = d.read B hi he := by
  rcases i.eq_empty_or_nonempty with rfl|ne
  · exact d.empty.eq_of_src ..
  exact x.roofLift_cell d.read d.act ne ..

def liftA : H ⟶ x.A where
  app := x.liftAHere d
  naturality _ _ _ := x.roof_ext fun _ _ _ _ ↦ by
    rw [assoc,assoc,liftAHere_cell,A_cell,liftAHere_cell,d.res]

@[reassoc] lemma liftA_cell (i B hi he) :
    (x.liftA d).app i ≫ x.cell B hi he = d.read B hi he :=
  x.liftAHere_cell ..

end Valid

namespace Between
variable (f : Between x y)

def AMap : x.A ⋙ f.t.pip ⟶ y.A :=
  y.liftA {
    empty := f.t.pip.map_isZero x.A_empty
    read := fun B hi he ↦ f.t.pip.map (x.cell B hi he) ≫ f.herePIP (markPlate B)
    act := by
      intro i B D bd hb hd he
      rw [← x.cell_act bd hb hd he,f.t.pip.map_comp_assoc,assoc]
      exact _ ≫= (f.herePIP_square (Frame.Edge.eyeEdge (Eye.Edge.act bd))).symm
    res := by
      intro i j le B hi he
      rw [Functor.comp_map,← f.t.pip.map_comp_assoc,x.A_cell]
  }


@[reassoc] lemma AMap_cell (i B hi he) :
    f.AMap.app i ≫ y.cell B hi he =
      f.t.pip.map (x.cell B hi he) ≫ f.herePIP (markPlate B) := by
  unfold AMap
  rw [y.liftA_cell]

lemma Tri.AMap {f : Between x y} {g : Between y z} {k : Between x z}
    (tr : Tri f g k) (i) :
    Arc (F := f.t.pip) (G := g.t.pip) (x := x.A.obj i)
      tr.η.pip (f.AMap.app i) (g.AMap.app i) (k.AMap.app i) := by
  apply z.roof_ext
  intro _ B hi he
  exact (tr.herePIP (markPlate B)).post (x := x.A.obj i) (y := y.A.obj i) (z := z.A.obj i)
    (a := x.cell B hi he) (b := y.cell B hi he) (c := z.cell B hi he)
    (f := f.AMap.app i) (g := g.AMap.app i) (h := k.AMap.app i)
    (f.AMap_cell i B hi he).symm (g.AMap_cell i B hi he).symm (k.AMap_cell i B hi he).symm

def paneTowerMap {i : Finset ℝ} (n : i.Nonempty) :
    x.paneTower n ⋙ f.t.pip ⟶ y.paneTower n where
  app b := f.herePIP (markPlate ((p.paneSlab b.unop).plate i n))
  naturality b c h := f.herePIP_square (Frame.Edge.eyeEdge (Eye.Edge.act
    (A := (p.paneSlab b.unop).plate i n) (B := (p.paneSlab c.unop).plate i n)
    ⟨le_rfl, fun _ _ ↦ ⟨le_rfl,h.unop.le⟩⟩))

lemma AMap_iso {i} (h : f.IsoOn i) : IsIso (f.AMap.app i) := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact ⟨0,(f.t.pip.map_isZero x.A_empty).eq_of_src ..,y.A_empty.eq_of_src ..⟩
  exact iso_via_lim (isLimitOfPreserves f.t.pip (x.paneLimit n)) (y.paneLimit n)
    (f.paneTowerMap n)
    (fun b ↦ h.herePIP (markPlate ((p.paneSlab b.unop).plate i n)) rfl)
    (fun b ↦ f.AMap_cell i ((p.paneSlab b.unop).plate i n) (fun _ _ ↦ le_rfl) le_rfl)

end Between


lemma zero_ses {U V W : C} (a : IsZero U) (b : IsZero V) (c : IsZero W)
    (f : U ⟶ V) (g : V ⟶ W) : IsSES f g :=
  ⟨ExactPair.of_isKernel (a.eq_of_src ..)
    (KernelFork.IsLimit.ofι _ _ (fun _ _ ↦ 0) (fun _ _ ↦ b.eq_of_tgt ..)
      (fun _ _ _ _ ↦ a.eq_of_tgt ..)),
    ⟨fun _ _ _ ↦ a.eq_of_tgt ..⟩,
    ⟨fun _ _ _ ↦ c.eq_of_src ..⟩⟩


variable {Y Z : Raw p C} {y : Valid Y} {z : Valid Z}
namespace RawSeq
variable (w : RawSeq x y z)

lemma AMap (i : Finset ℝ) : IsSES (w.a.AMap.app i) (w.b.AMap.app i) := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact zero_ses x.A_empty y.A_empty z.A_empty _ _
  refine IsSES.of_isLimit (x.paneLimit n) (y.paneLimit n) (z.paneLimit n)
    (w.a.paneTowerMap n) (w.b.paneTowerMap n) ?_
    (fun b ↦ w.a.AMap_cell i ((p.paneSlab b.unop).plate i n) (fun _ _ ↦ le_rfl) le_rfl)
    (fun b ↦ w.b.AMap_cell i ((p.paneSlab b.unop).plate i n) (fun _ _ ↦ le_rfl) le_rfl)
  intro b
  let j := markPlate (p := p) ((p.paneSlab b.unop).plate i n)
  change IsSES ((x.hom y w.f).herePIP j) ((y.hom z w.g).herePIP j)
  rw [Valid.hom_herePIP, Valid.hom_herePIP]
  exact (w.exact j).map _

end RawSeq
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
