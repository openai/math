module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermStars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.StarBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pointwise

/-!
# Tests for germs

At a fixed root, tests hold for each tail start by passing through
limits or colimits of slices. The germs are in turn limits or colimits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open SharedCat P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C}

section

variable {I J D : Type*} [Category* I] [Category* J] [Category* D]

namespace StarTests

variable [Abelian D] {p' : Scene → Prop}

lemma pointwise {S : Subtype p' ⥤ J ⥤ D}
    (h : ∀ j, StarTests X (S ⋙ (evaluation _ _).obj j)) :
    StarTests X S where
  toSubdivision := .of_pointwise fun j => (h j).toSubdivision
  shrink := .of_pointwise fun j => (h j).shrink
  insert k _ l a := .of_pointwise fun j => (h j).insert k l a

lemma inverse [HasLimitsOfShape J D] [HasExactLimitsOfShape J D]
    {S : Subtype p' ⥤ J ⥤ D} (h : StarTests X S)
    (T : Subtype p' ⥤ D)
    (π : ∀ s, (Functor.const _).obj (T.obj s) ⟶ S.obj s)
    (l : ∀ s, IsLimit (Cone.mk _ (π s)))
    (e : ∀ {s t} (f : s ⟶ t) j, T.map f ≫ (π t).app j = (π s).app j ≫ (S.map f).app j) :
    StarTests X T := by
  have := Functor.additive_of_preserves_binary_products (lim : (J ⥤ D) ⥤ D)
  refine (h.post lim).iso (NatIso.ofComponents (fun s =>
    (limit.isLimit _).conePointUniqueUpToIso (l s)) ?_)
  intro s t f
  apply (l t).hom_ext
  intro j
  change (lim.map (S.map f) ≫ _) ≫ _ = _
  erw [assoc, assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
  erw [e, IsLimit.conePointUniqueUpToIso_hom_comp_assoc]
  exact limMap_π ..

lemma direct [HasColimitsOfShape J D] [HasExactColimitsOfShape J D]
    {S : Subtype p' ⥤ J ⥤ D} (h : StarTests X S)
    (T : Subtype p' ⥤ D)
    (ι : ∀ s, S.obj s ⟶ (Functor.const _).obj (T.obj s))
    (l : ∀ s, IsColimit (Cocone.mk _ (ι s)))
    (e : ∀ {s t} (f : s ⟶ t) j, (ι s).app j ≫ T.map f = (S.map f).app j ≫ (ι t).app j) :
    StarTests X T := by
  have := Functor.additive_of_preserves_binary_products (colim : (J ⥤ D) ⥤ D)
  refine (h.post colim).iso (NatIso.ofComponents (fun s =>
    (colimit.isColimit _).coconePointUniqueUpToIso (l s)) ?_)
  intro s t f
  apply colimit.hom_ext
  intro j
  change _ ≫ colimMap (S.map f) ≫ _ = _
  erw [ι_colimMap_assoc, IsColimit.comp_coconePointUniqueUpToIso_hom,
    IsColimit.comp_coconePointUniqueUpToIso_hom_assoc]
  exact (e f j).symm

end StarTests
end


namespace Valid

namespace Course

variable {D : Type*} [Category* D] [Abelian D]
  {F : C ⥤ D} [F.Additive] {x : Valid X}
  {r : ∀ s, ((x.panel s).post F).Roll}
  (d : Course x r) (q : Spot p)

@[instance_reducible]
def stripe (a : ℝ) : q.Stars ⥤ D where
  obj s := (r (q.play s)).obj a
  map f := d.go ((q.elem f).flow le_rfl)
  map_id _ := d.id ..
  map_comp _ _ := (d.comp ..).symm

@[instance_reducible]
def descending : q.Stars ⥤ ℝᵒᵖ ⥤ D where
  obj s := (r (q.play s)).down
  map f := {
    app _ := d.go ((q.elem f).flow le_rfl)
    naturality _ _ _ := d.jump (q.elem f) _ _
  }
  map_id _ := by ext; exact d.id ..
  map_comp _ _ := by ext; exact (d.comp ..).symm

@[instance_reducible]
def ascending : q.Stars ⥤ ℝ ⥤ D where
  obj s := (r (q.play s)).up
  map f := {
    app _ := d.go ((q.elem f).flow le_rfl)
    naturality _ _ _ := d.jump (q.elem f) _ _
  }
  map_id _ := by ext; exact d.id ..
  map_comp _ _ := by ext; exact (d.comp ..).symm

end Course


variable (x : Valid X) (q : Spot p)

def tallSlices (a : ℝ) : q.Stars ⥤ ℝ ⥤ C where
  obj s := (x.panel (q.play s)).tall a
  map {s t} f := {
    app _ := X.sight.turn (s := q.play s) (t := q.play t) ((q.elem f).pass le_rfl)
    naturality i j g := x.sight.pad_turn_elem (s := q.play s) (t := q.play t) (q.elem f)
      (show (⟨a,j⟩ : Slab) ≤ ⟨a,i⟩ from ⟨le_rfl, g.le⟩)
  }
  map_id s := NatTrans.ext (funext fun _ => (x.sight.slice q _).map_id s)
  map_comp f g := NatTrans.ext (funext fun _ => (x.sight.slice q _).map_comp f g)

def shortSlices (a : ℝ) : q.Stars ⥤ ℝᵒᵖ ⥤ C where
  obj s := (x.panel (q.play s)).short a
  map {s t} f := {
    app _ := X.sight.turn (s := q.play s) (t := q.play t) ((q.elem f).pass le_rfl)
    naturality i j g :=
      (x.sight.turn_turn _ _ ((q.elem f).pass
        (show (⟨a,i.unop⟩ : Slab) ≤ ⟨a,j.unop⟩ from ⟨le_rfl, g.unop.le⟩))).trans
        (x.sight.turn_turn ..).symm
  }
  map_id s := NatTrans.ext (funext fun _ => (x.sight.slice q _).map_id s)
  map_comp f g := NatTrans.ext (funext fun _ => (x.sight.slice q _).map_comp f g)


lemma e_stripe_tests (a) : StarTests X (x.eMove.stripe q a) := by
  have h : StarTests X
      (x.tallSlices q a ⋙ (Functor.whiskeringRight _ _ _).obj IP.const) :=
    .pointwise fun j => (x.slice_tests q ⟨a,j⟩).post IP.const
  refine h.direct _ (fun s => ((x.E (q.play s)).cocone a).ι)
    (fun s => (x.panel _).eColim a) ?_
  intro s t f j
  exact x.eMove.put (q.elem f) le_rfl ⟨a,j⟩

lemma hat_stripe_tests (a) : StarTests X (x.hatMove.stripe q a) := by
  have h : StarTests X
      (x.shortSlices q a ⋙ (Functor.whiskeringRight _ _ _).obj Pro.const) :=
    .pointwise fun j => (x.slice_tests q ⟨a,j.unop⟩).post Pro.const
  refine h.inverse _ (fun s => ((x.hat (q.play s)).cone a).π)
    (fun s => (x.panel _).hatLim a) ?_
  intro s t f j
  exact x.hatMove.get (I := ⟨a,j.unop⟩) ((q.elem f).flow le_rfl)
    le_rfl le_rfl ((q.elem f).pass le_rfl)


lemma k_tests_spot :
    StarTests X ((restrict q.ok).obj x.k) := by
  have h : StarTests X
      (x.eMove.descending q ⋙ (Functor.whiskeringRight _ _ _).obj Pro.const) :=
    .pointwise fun a => (x.e_stripe_tests q a.unop).post Pro.const
  refine h.inverse _ (fun s => (x.panel (q.play s)).germCone.π)
    (fun s => (x.panel _).germLimit) ?_
  intro s t f a
  exact x.k_map_inc (s := q.play s) (t := q.play t) (homOfLE f.le) ((q.elem f).flow le_rfl)

lemma z_tests_spot :
    StarTests X ((restrict q.ok).obj x.z) := by
  have h : StarTests X
      (x.hatMove.ascending q ⋙ (Functor.whiskeringRight _ _ _).obj Ind.yoneda) :=
    .pointwise fun a => (x.hat_stripe_tests q a).post Ind.yoneda
  refine h.direct _ (fun s => (x.panel (q.play s)).residueCocone.ι)
    (fun s => (x.panel _).residueColimit) ?_
  intro s t f a
  exact x.residueπ_z_map (s := q.play s) (t := q.play t) (homOfLE f.le) ((q.elem f).flow le_rfl)

lemma k_tests_impl : StarTests X x.k :=
  .of_fixed fun i => x.k_tests_spot (p.fixed i)

lemma z_tests_impl : StarTests X x.z :=
  .of_fixed fun i => x.z_tests_spot (p.fixed i)


/-! ## Completed germ system -/

variable {s t : p.Plays} {a b : ℝ}

lemma exists_γMove (h : Flow s t a b) :
    ∃ q : (x.panel s).HatGerm ⟶ (x.panel t).HatGerm,
      q ≫ (x.panel t).hatInc b =
        (x.panel s).hatInc a ≫ PIP.ofPro.map (x.hatMove.go h) := by
  apply (x.panel t).factors_hatInc
  intro c
  let j : b ≤ (⟨b,c⟩ : Slab).lo := le_rfl
  change _ ≫ PIP.ofPro.map ((x.panel t).hat.get j) = _
  obtain ⟨I,i,g⟩ := h.lift j
  rw [assoc, ← PIP.ofPro.map_comp, x.hatMove.get h j i g,
    PIP.ofPro.map_comp, Panel.hatInc_get_assoc, zero_comp]

def γMove (h : Flow s t a b) := (x.exists_γMove h).choose

@[reassoc] lemma γMove_inc (h : Flow s t a b) :
    x.γMove h ≫ (x.panel t).hatInc b =
      (x.panel s).hatInc a ≫ PIP.ofPro.map (x.hatMove.go h) :=
  (x.exists_γMove h).choose_spec

@[instance_reducible]
def γOrbit : Orbit (fun s => (x.panel s).HatGerm) where
  move := x.γMove
  self {s a b} h := by
    rw [← cancel_mono ((x.panel s).hatInc b), id_comp, γMove_inc, x.hatMove.self h, Panel.hatInc_jump]
  comp {s t u a b c} h k l := by
    rw [← cancel_mono ((x.panel u).hatInc c), assoc, γMove_inc, γMove_inc, γMove_inc_assoc,
      ← PIP.ofPro.map_comp, x.hatMove.comp h k l]

@[instance_reducible]
def γ : p.Plays ⥤ PIP C := x.γOrbit.system


@[reassoc] lemma γ_map_inc (f : s ⟶ t) (h : Flow s t a b) :
    x.γ.map f ≫ (x.panel t).hatInc b =
      (x.panel s).hatInc a ≫ PIP.ofPro.map (x.hatMove.go h) := by
  change x.γOrbit.system.map f ≫ _ = _
  rw [x.γOrbit.map_eq f h]
  exact x.γMove_inc h

lemma γ_tests_spot :
    StarTests X ((restrict q.ok).obj x.γ) := by
  have h : StarTests X
      (x.hatMove.descending q ⋙ (Functor.whiskeringRight _ _ _).obj PIP.ofPro) :=
    .pointwise fun a => (x.hat_stripe_tests q a.unop).post PIP.ofPro
  refine h.inverse _ (fun s => (x.panel (q.play s)).hatGermCone.π)
    (fun s => (x.panel _).hatGermLimit) ?_
  intro s t f a
  exact x.γ_map_inc (s := q.play s) (t := q.play t) (homOfLE f.le) ((q.elem f).flow le_rfl)

lemma γ_tests : StarTests X x.γ :=
  .of_fixed fun i => x.γ_tests_spot (p.fixed i)

def kγ : x.k ⟶ x.γ where
  app s := (x.panel s).germToHat
  naturality s t f := by
    obtain ⟨a,b,h⟩ := Orbit.flow f
    rw [← cancel_mono ((x.panel t).hatInc b), assoc, Panel.germToHat_inc, assoc, x.γ_map_inc f h,
      x.k_map_inc_assoc f h, Panel.germToHat_inc_assoc]
    exact _ ≫= ((Pro.const.map_comp ..).symm.trans ((congrArg Pro.const.map
      (x.go_toHat h)).trans (Pro.const.map_comp ..)))


def γz : x.γ ⟶ x.z ⋙ Pro.const where
  app s := (x.panel s).hatToResidue
  naturality s t f := by
    obtain ⟨a,b,h⟩ := Orbit.flow f
    rw [(x.panel t).hatToResidue_eq b, (x.panel s).hatToResidue_eq a, assoc,
      x.γ_map_inc_assoc f h]
    exact _ ≫= ((Pro.const.map_comp ..).symm.trans ((congrArg Pro.const.map
      (x.residueπ_z_map f h).symm).trans (Pro.const.map_comp ..)))

lemma γ_ses : IsSES x.kγ x.γz :=
  .of_app fun s => (x.panel s).germSequence

variable {Y : Raw p C} (y : Valid Y) (f : X ⟶ Y)

def γdownMap (s) : (x.panel s).hat.down ⟶ (y.panel s).hat.down where
  app a := (x.hom y f).hatMap s a.unop
  naturality a b _ := (x.hom y f).hatMap_jump s a.unop b.unop

def γhomComponent (s) : x.γ.obj s ⟶ y.γ.obj s :=
  (y.panel s).hatGermLimit.map (x.panel s).hatGermCone (Functor.whiskerRight (x.γdownMap y f s) _)

@[reassoc] lemma γhomComponent_inc (s a) :
    x.γhomComponent y f s ≫ (y.panel s).hatInc a =
      (x.panel s).hatInc a ≫ PIP.ofPro.map ((x.hom y f).hatMap s a) :=
  (y.panel s).hatGermLimit.map_π (x.panel s).hatGermCone (Functor.whiskerRight (x.γdownMap y f s) _)
    (op a)


def γhom : x.γ ⟶ y.γ where
  app := x.γhomComponent y f
  naturality s t e := by
    obtain ⟨a,b,h⟩ := Orbit.flow e
    rw [← cancel_mono ((y.panel t).hatInc b), assoc, γhomComponent_inc, assoc,
      y.γ_map_inc e h, x.γ_map_inc_assoc e h, γhomComponent_inc_assoc,
      ← PIP.ofPro.map_comp, ← PIP.ofPro.map_comp]
    exact _ ≫= congrArg PIP.ofPro.map ((x.hom y f).hatMap_go h)

lemma khom_kγ : x.khom y f ≫ y.kγ = x.kγ ≫ x.γhom y f := by
  ext s : 2
  change ((x.hom y f).kMap.app s) ≫ (y.panel s).germToHat =
    (x.panel s).germToHat ≫ x.γhomComponent y f s
  rw [← cancel_mono ((y.panel s).hatInc 0), assoc, Panel.germToHat_inc,
    (x.hom y f).kMap_inc_assoc, x.hom_EvMap]
  rw [assoc, γhomComponent_inc, Panel.germToHat_inc_assoc]
  rw [← Pro.const.map_comp, (x.hom y f).eMap_toHat, Pro.const.map_comp]
  exact _ ≫= (_ ≫= congrArg Pro.const.map (Tunnel.id_up_proIP _))

lemma γhom_γz : x.γhom y f ≫ y.γz = x.γz ≫ Functor.whiskerRight (x.zhom y f) _ := by
  ext s : 2
  change x.γhomComponent y f s ≫ (y.panel s).hatToResidue =
    (x.panel s).hatToResidue ≫ Pro.const.map ((x.zhom y f).app s)
  rw [Panel.hatToResidue, Panel.hatToResidue, assoc, γhomComponent_inc_assoc,
    ← Pro.const.map_comp, x.residueπ_zhom]
  rw [Pro.const.map_comp]
  rfl

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
