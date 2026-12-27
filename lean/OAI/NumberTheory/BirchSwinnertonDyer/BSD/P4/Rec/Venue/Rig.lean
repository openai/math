module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Clarity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue.Visor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Kite

/-! # The pane identified by kites -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive
open scoped BSD.P4.Rect.TopWeight



namespace BSD.P4.Rec.Venue
open SharedCat SplitCube Rect Shore

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {I J K : Slab} {i j : Face}

abbrev sail := E.B.sail
abbrev foil (I) := E.B.kite E.Y I ⋙ E.vqa
abbrev Narrow (l : I ≤ J) : E.foil I ⟶ E.foil J :=
  Functor.whiskerRight (E.B.nip E.Y l) E.vqa

abbrev rig := E.L.stack.image E.visor
abbrev mast := E.rig.J

abbrev prism (h : I ≤ iris) : Prism (E.foil I) E.mast :=
  (E.B.prism E.Y h).map E.vqa

abbrev Glass := E.B.along ⋙ E.raw.A

lemma empty : IsZero (E.Glass.obj ∅) := E.raw.A_empty
lemma kite_empty (I) : IsZero ((E.B.kite E.Y I).obj ∅) := E.B.sail_empty E.Y I

lemma foil_empty (I) : IsZero ((E.foil I).obj ∅) := by
  have := E.vqa.preservesZeroMorphisms_of_additive
  exact E.vqa.map_isZero (E.kite_empty I)
abbrev Tall (I : Slab) := 100*T₀ ≤ I.lo


def edge (I i) :
    E.rawCell (E.sail I i) ≅ (E.foil I).obj i :=
  E.align _

lemma edge_narrow (l : I ≤ J) (i) :
    (E.edge I i).hom ≫ (E.Narrow l).app i =
    E.rawAct (E.B.sail_narrow l i) ≫ (E.edge J i).hom :=
  E.align_act (E.B.sail_narrow l i)

lemma edge_map (I) (n : i.Nonempty) (f : i ⟶ j) :
    (E.edge I i).hom ≫ (E.foil I).map f =
    E.rawAct (E.B.sail_grow I n f.le) ≫ (E.edge I j).hom := by
  rw [Functor.comp_map,E.B.kite_map E.Y I n]
  exact E.align_act (E.B.sail_grow I n f.le)

def glow (h : Tall I) (i) :
    E.Glass.obj i ⟶ (E.foil I).obj i :=
  E.raw.cell _ (E.B.sail_above h i) (E.B.anchor_sub i) ≫ (E.edge I i).hom

lemma glow_map (h : Tall I) (f : i ⟶ j) :
    E.Glass.map f ≫ E.glow h j = E.glow h i ≫ (E.foil I).map f := by
  rcases i.eq_empty_or_nonempty with rfl|n
  · exact E.empty.eq_of_src ..
  rw [glow, glow, assoc,E.edge_map _ n,Functor.comp_map,E.raw.A_cell_assoc,rawAct,
    E.raw.cell_act_assoc]

@[instance_reducible] def gloss (h : Tall I) : E.Glass ⟶ E.foil I :=
  ⟨E.glow h, fun _ _ f => E.glow_map h f⟩

lemma glow_narrow (l : I ≤ J) (h : Tall I) (i) :
    E.glow h i ≫ (E.Narrow l).app i = E.glow (h.trans l.1) i := by
  rw [glow, glow, assoc,E.edge_narrow,rawAct,
    E.raw.cell_act_assoc]

lemma gloss_narrow (l : I ≤ J) (h : Tall I) :
    E.gloss h ≫ E.Narrow l = E.gloss (h.trans l.1) :=
  NatTrans.ext (funext fun i => E.glow_narrow l h i)

lemma narrow_id (I) : E.Narrow (le_refl I) = 𝟙 _ := by
  rw [Narrow,E.B.nip_id]
  simp

lemma narrow_narrow (h : I ≤ J) (k : J ≤ K) :
    E.Narrow h ≫ E.Narrow k = E.Narrow (h.trans k) := by
  rw [Narrow, Narrow,Narrow, ← Functor.whiskerRight_comp,E.B.nip_nip]

abbrev Cloth := {I : Slab // Tall I}

instance : IsCofiltered Cloth := by
  have : Nonempty Cloth := ⟨⟨⟨_,0⟩,le_rfl⟩⟩
  have : IsCodirectedOrder Cloth := by
    constructor
    rintro ⟨I,h⟩ ⟨J,k⟩
    exact ⟨⟨I ⊓ J, le_min h k⟩,
      show I ⊓ J ≤ I from inf_le_left,
      show I ⊓ J ≤ J from inf_le_right⟩
  infer_instance

@[instance_reducible] def warps : Cloth ⥤ Face ⥤ PIP C where
  obj I := E.foil I
  map f := E.Narrow f.le
  map_id _ := E.narrow_id _
  map_comp _ _ := (E.narrow_narrow ..).symm

@[instance_reducible] def fabric : Cone E.warps where
  pt := E.Glass
  π := {
    app I := E.gloss I.2
    naturality I _ f := (id_comp _).trans (E.gloss_narrow f.le I.2).symm
  }

@[instance_reducible] def index (n : i.Nonempty) :
    Cloth ⥤ RoofIndex E.p.cfg (i.map E.B.axis) where
  obj I := ⟨_, E.B.sail_above I.prop i,E.B.anchor_sub i,n.map⟩
  map f := homOfLE (E.B.sail_narrow f.le i)


instance (n : i.Nonempty) : (E.index n).Initial := by
  rw [Functor.initial_iff_of_isCofiltered]
  refine ⟨fun B => ?_,fun _ _ => ⟨_,𝟙 _,Subsingleton.elim _ _⟩⟩
  let I : Slab := ⟨100*T₀,B.val.face.sup' B.val.nonempty (fun j => (B.val.slab j).hi)⟩
  refine ⟨⟨I,le_rfl⟩,⟨homOfLE ?_⟩⟩
  have l : E.B.anchor i ⊆ B.val.face := (E.B.anchor_eq n).le.trans B.prop.2.1
  refine ⟨l, fun j hj => ?_⟩
  change Basin.liftSlab I i ≤ _
  rw [Basin.liftSlab_eq n]
  exact ⟨B.prop.1 _ (l hj),Finset.le_sup' (fun j => (B.val.slab j).hi) (l hj)⟩

def indexEdge (n : i.Nonempty) :
    E.index n ⋙ E.raw.roofDiagram _ ≅ E.warps ⋙ (evaluation _ _).obj i :=
  NatIso.ofComponents (fun _ => E.edge _ i) (fun f => (E.edge_narrow f.le _).symm)

lemma glow_eq (n : i.Nonempty) (I : Cloth) :
    E.glow I.2 i =
      limit.π (E.raw.roofDiagram _) ((E.index n).obj I) ≫ (E.edge I i).hom := by
  erw [glow,Valid.cell, dite_eq_left n.map]
  rfl

def fabricLimitHere (n : i.Nonempty) :
    IsLimit (((evaluation _ _).obj i).mapCone E.fabric) :=
  ((((IsLimit.postcomposeHomEquiv (E.indexEdge n) _).symm)
    ((Functor.Initial.isLimitWhiskerEquiv (E.index n) _).symm
      (limit.isLimit (E.raw.roofDiagram _))))).ofIsoLimit
    (Cone.ext (Iso.refl _) (fun I => ((id_comp _).trans (E.glow_eq n I)).symm))

def fabricLimit : IsLimit E.fabric := by
  classical
  refine evaluationJointlyReflectsLimits _ fun i =>
    if n : i.Nonempty then E.fabricLimitHere n else ?_
  obtain rfl : i = ∅ := Finset.not_nonempty_iff_eq_empty.mp n
  exact {
    lift := fun _ => 0
    fac := fun _ I => (E.foil_empty I).eq_of_tgt ..
    uniq := fun _ _ _ => E.empty.eq_of_tgt ..
  }

def tuck (l : I ≤ J) : FaceMap (E.foil J) (E.foil I) :=
  fun i => E.vqa.map (E.B.tuck E.Y l i)

lemma tuck_narrow (l : I ≤ J) (i) :
    E.tuck l i ≫ (E.Narrow l).app i = 𝟙 _ :=
  (E.vqa.map_comp ..).symm.trans
    ((congrArg E.vqa.map (E.B.tuck_nip E.Y l i)).trans (E.vqa.map_id _))

lemma tuck_inter {L} (a : I ≤ J) (b : I ≤ K) (c : J ≤ L) (d : K ≤ L)
    (h : L.set = J.set ∩ K.set) (i) :
    E.tuck a i ≫ (E.Narrow b).app i = (E.Narrow c).app i ≫ E.tuck d i :=
  (E.vqa.map_comp ..).symm.trans
    ((congrArg E.vqa.map (E.B.tuck_nip_inter E.Y a b c d h i)).trans (E.vqa.map_comp ..))
def leap (I i) : E.mast ⟶ (E.foil I).obj i :=
  E.vqa.map (E.B.leap E.Y I i)

@[reassoc] lemma leap_nip (l : I ≤ J) (i) :
    E.leap I i ≫ (E.Narrow l).app i = E.leap J i :=
  (E.vqa.map_comp ..).symm.trans (congrArg E.vqa.map (E.B.leap_nip E.Y l i))

@[reassoc] lemma leap_map (I) (n : i.Nonempty) (f : i ⟶ j) :
    E.leap I i ≫ (E.foil I).map f = E.leap I j :=
  (E.vqa.map_comp ..).symm.trans (congrArg E.vqa.map (E.B.leap_map E.Y I n f))


lemma prism_point (h : I ≤ iris) (i) :
    (E.prism h).point i = E.leap I i :=
  ((E.B.prism E.Y h).map_point E.vqa i).symm.trans
    (congrArg E.vqa.map (E.B.prism_point E.Y h i))

instance (l : I ≤ J) : Epi (E.Narrow l) := by
  have : ∀ i, Epi ((E.Narrow l).app i) := fun _ => epi_of_epi_fac (E.tuck_narrow ..)
  exact NatTrans.epi_of_epi_app _

instance (h : Tall I) : Epi (E.gloss h) :=
  E.fabricLimit.epi_π_of_epi_map (⟨I,h⟩ : Cloth)
    (fun f => inferInstanceAs (Epi (E.Narrow f.le)))

attribute [local instance] ab4

abbrev Skin (I) := co (E.foil I)
def down (l : I ≤ J) : E.Skin I ⟶ E.Skin J := box.cochainFunctor.map (E.Narrow l)
def spread (h : Tall I) : E.Loch ⟶ E.Skin I := box.cochainFunctor.map (E.gloss h)
def hang (h : Tall I) : E.R ⟶ E.Skin I := E.RA ≫ E.spread h

instance (h : Tall I) : Epi (E.spread h) := by
  have := box.cochain_preserves_finite_colimits (C:=PIP C)
  exact box.cochainFunctor.map_epi (E.gloss h)

instance (h : Tall I) : Epi (E.hang h) := by
  have := E.ses.epi
  unfold hang; infer_instance


@[reassoc] lemma down_π (l : I ≤ J) (n i) :
    (E.down l).f n ≫ box.π _ n i = box.π _ n i ≫ (E.Narrow l).app i :=
  box.cochainMap_π ..

@[reassoc] lemma spread_π (h : Tall I) (n i) :
    (E.spread h).f n ≫ box.π _ n i = box.π E.Glass n i ≫ E.glow h i :=
  box.cochainMap_π (E.gloss h) ..

lemma hang_down (h : Tall I) (l : I ≤ J) :
    E.hang h ≫ E.down l = E.hang (h.trans l.1) := by
  erw [hang, assoc, spread, down, ← box.cochainFunctor.map_comp (E.gloss h),E.gloss_narrow]
  rfl

lemma down_seed (l : I ≤ J) (m : J ≤ iris) :
    (E.prism (l.trans m)).seed ≫ (E.down l).f 1 =
      (E.prism m).seed := by
  refine FaceBig.vertices_ext _ fun k => ?_
  rw [assoc,down_π,Prism.seed_single_assoc,Prism.seed_single,prism_point,prism_point,E.leap_nip]

abbrev collapse (h : I ≤ iris) := (E.prism h).collapse E.rig.root

lemma down_quasi (l : I ≤ J) (m : J ≤ iris) {n} (ne : n ≠ 0) :
    QuasiIsoAt (E.down l) n :=
  (E.collapse (l.trans m)).compare (E.collapse m) _
    ((assoc _ _ _).trans (congrArg (_ ≫ ·) (E.down_seed l m))) ne

lemma spread_quasi (h : Tall I) (m : I ≤ iris) {n} (ne : n ≠ 0) :
    QuasiIsoAt (E.spread h) n :=
  quasi_proj (isLimitOfPreserves box.cochainFunctor E.fabricLimit) ⟨I,h⟩ n fun _ f => E.down_quasi f.le m ne

abbrev glassCone (i : Face) := ((evaluation _ _).obj i).mapCone E.fabric
def glassLimit (i) : IsLimit (E.glassCone i) := isLimitOfPreserves _ E.fabricLimit

def springboard (i) : Cone (E.warps ⋙ (evaluation _ _).obj i) where
  pt := E.mast
  π := {
    app I := E.leap I i
    naturality _ _ f := (id_comp _).trans (E.leap_nip f.le i).symm
  }

def hop (i) : E.mast ⟶ E.Glass.obj i :=
  (E.glassLimit i).lift (E.springboard i)

@[reassoc] lemma hop_glow (h : Tall I) (i) : E.hop i ≫ E.glow h i = E.leap I i :=
  (E.glassLimit i).fac (E.springboard i) ⟨I,h⟩

lemma hop_map (n : i.Nonempty) (f : i ⟶ j) : E.hop i ≫ E.Glass.map f = E.hop j := by
  refine (E.glassLimit j).hom_ext ?_
  rintro ⟨I,h⟩
  change _ ≫ E.glow h j = _ ≫ E.glow h j
  rw [assoc,glow_map,hop_glow_assoc,E.leap_map _ n,hop_glow]

def kiteString : E.mast ⟶ E.Loch.X 1 :=
  FaceBig.vertices E.Glass (fun k => E.hop {k})

@[reassoc] lemma string_spread (h : Tall I) (k) :
    E.kiteString ≫ (E.spread h).f 1 ≫ box.π _ 1 {k} = E.leap I {k} := by
  rw [spread_π,kiteString]
  erw [FaceBig.vertices_π_assoc, hop_glow]

lemma string_seed (h : Tall I) (m : I ≤ iris) :
    E.kiteString ≫ (E.spread h).f 1 = (E.prism m).seed :=
  FaceBig.vertices_ext _ fun _ => by
    rw [assoc,string_spread,Prism.seed_single,E.prism_point]

lemma string_cycle : E.kiteString ≫ E.Loch.d 1 2 = 0 :=
  FaceBig.vertices_cycle E.Glass (fun _ => E.hop _) fun _ _ _ =>
    (E.hop_map (Finset.singleton_nonempty _) _).trans
      (E.hop_map (Finset.singleton_nonempty _) _).symm

lemma string_lift :
    ∃ (W : PIP C) (e : W ⟶ E.mast) (x : W ⟶ E.R.X 1) (y : W ⟶ E.silver.F.complex.X 2),
      Epi e ∧ x ≫ E.RA.f 1 = e ≫ E.kiteString ∧ y ≫ E.germIn.f 2 = x ≫ E.R.d 1 2 := by
  let e := pullback.snd (E.RA.f 1) E.kiteString
  let x := pullback.fst (E.RA.f 1) E.kiteString
  have w : x ≫ E.RA.f 1 = e ≫ E.kiteString := pullback.condition
  have c (i) : IsSES (E.germIn.f i) (E.RA.f i) := E.ses.map (HomologicalComplex.eval _ _ i)
  have := (c 1).epi
  have z : (x ≫ E.R.d 1 2) ≫ E.RA.f 2 = 0 := by
    rw [assoc, ← E.RA.comm,reassoc_of% w,E.string_cycle,comp_zero]
  exact ⟨_,e,x,(c 2).lift _ z,inferInstance,w,(c 2).lift_f _ z⟩

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
