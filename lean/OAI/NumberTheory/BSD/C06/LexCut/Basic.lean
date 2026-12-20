module
public import OAI.NumberTheory.BSD.C06.LexCut.Defs
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Basic cut calculus

Restriction of maps; correspondence for monomorphisms and isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S : LexChart} {C : Stage} {F G H : LexMod S C}

namespace Hom

@[simp] theorem id_comap (X : F.Cut) : F.id.comap X = X := by
  apply Cut.ext; intro U; rfl

@[simp] theorem comap_top (p : F.Hom G) : p.comap ⊤ = ⊤ := Cut.ext fun _ => rfl

theorem comap_inf (p : F.Hom G) (X Y : G.Cut) :
    p.comap (X ⊓ Y) = p.comap X ⊓ p.comap Y := Cut.ext fun _ => rfl

theorem ker_eq_bot {p : F.Hom G} : p.ker = ⊥ ↔ ∀ U, Function.Injective (p.app U) := by
  simp_rw [← Obj.Hom.ker_eq_bot]
  exact ⟨fun e U => congrArg (·.obj U) e, fun h => Cut.ext (fun U => h U)⟩

theorem le_comap_iff {X : F.Cut} {Y : G.Cut} {p : F.Hom G} :
    X ≤ p.comap Y ↔ ∀ U, (p.app U).map (X.obj U) ≤ Y.obj U :=
  forall_congr' (fun _ => (Obj.Hom.gc _ _ _).symm)

theorem comap_eq_top {Y : G.Cut} {p : F.Hom G} :
    p.comap Y = ⊤ ↔ ∀ U, (p.app U).range ≤ Y.obj U := by
  rw [← top_le_iff]; exact le_comap_iff

variable (p : F.Hom G)

/-- Restrict codomain. -/
def restrictTo (Y : G.Cut) (h : p.comap Y = ⊤) : F.Hom Y.sub where
  app U := (p.app U).restrict _ (comap_eq_top.mp h U)
  naturality U V f := Obj.Hom.ext fun x => Subtype.ext (p.naturality_apply U V f x)

@[simp] theorem incl_restrictTo (Y : G.Cut) (h) :
    Y.incl.comp (p.restrictTo Y h) = p := rfl

theorem restrictTo_app (Y : G.Cut) (h) (U : S.Obj) :
    (p.restrictTo Y h).app U = (p.app U).restrict _ (comap_eq_top.mp h U) := rfl

/-- Restrict domain and codomain. -/
def subMap (X : F.Cut) (Y : G.Cut) (h : X ≤ p.comap Y) : X.sub.Hom Y.sub where
  app U := (p.app U).subMap _ _ (le_comap_iff.mp h U)
  naturality U V f := Obj.Hom.ext fun x => Subtype.ext (p.naturality_apply U V f x.1)

@[simp] theorem incl_subMap (X : F.Cut) (Y : G.Cut) (h) :
    Y.incl.comp (p.subMap X Y h) = p.comp X.incl := rfl

theorem subMap_app (X : F.Cut) (Y : G.Cut) (h) (U : S.Obj) :
    (p.subMap X Y h).app U = (p.app U).subMap _ _ (le_comap_iff.mp h U) := rfl

section injective

variable (hp : ∀ U, Function.Injective (p.app U))

theorem gc_range (Y : G.Cut) :
    p.range hp ≤ Y ↔ p.comap Y = ⊤ := comap_eq_top.symm

/-- Iso with the cut given by the range. -/
def subIso {Y : G.Cut} (h : p.range hp = Y) : F.Iso Y.sub where
  app U := (p.app U).subIso (hp U) (congrArg (·.obj U) h)
  naturality U V f := Obj.Hom.ext fun x => Subtype.ext (p.naturality_apply U V f x)

@[simp] theorem incl_subIso {Y : G.Cut} (h : p.range hp = Y) :
    Y.incl.comp (p.subIso hp h).hom = p := rfl

theorem subIso_app {Y : G.Cut} (h : p.range hp = Y) (U : S.Obj) :
    (p.subIso hp h).app U = (p.app U).subIso (hp U) (congrArg (·.obj U) h) := rfl

end injective
end Hom

/-- Replace pointwise cuts by equal ones. -/
@[implicit_reducible] def Cut.copy (X : F.Cut) (Y : ∀ U, (F.obj U).Cut) (h : ∀ U, X.obj U = Y U) :
    F.Cut where
  obj := Y
  le_comap U V f := h U ▸ h V ▸ X.le_comap U V f
  comap_eq_ses U V _ _ _ s := by rw [← h, ← h]; exact X.comap_eq_ses _ _ s

theorem Cut.copy_eq (X : F.Cut) (Y : ∀ U, (F.obj U).Cut) (h) : X.copy Y h = X :=
  (Cut.ext h).symm

namespace Hom

variable (p : F.Hom G) (hp : ∀ U, Function.Injective (p.app U))

/-- Image under a pointwise injection, strictly computed objectwise. -/
def mapInj (hp : ∀ U, Function.Injective (p.app U)) (X : F.Cut) : G.Cut :=
  ((p.comp X.incl).range (fun U => (hp U).comp (X.incl_injective U))).copy
    (fun U => (p.app U).map (X.obj U))
    (fun U => (Obj.Hom.range_comp _ _).trans
      (congrArg (p.app U).map (X.obj U).range_incl))

@[simp] theorem mapInj_obj (X : F.Cut) (U : S.Obj) :
    (p.mapInj hp X).obj U = (p.app U).map (X.obj U) := rfl

theorem gc_mapInj : GaloisConnection (p.mapInj hp) p.comap :=
  fun _ _ => le_comap_iff.symm

@[gcongr] theorem mapInj_mono : Monotone (p.mapInj hp) := (p.gc_mapInj hp).monotone_l

@[simp] theorem comap_mapInj (X : F.Cut) :
    p.comap (p.mapInj hp X) = X :=
  Cut.ext fun U => Obj.Hom.comap_map_of_injective (hp U) _

theorem mapInj_comap (Y : G.Cut) :
    p.mapInj hp (p.comap Y) = p.range hp ⊓ Y :=
  Cut.ext fun _ => Obj.Hom.map_comap _ _

@[simp] theorem mapInj_top : p.mapInj hp ⊤ = p.range hp := Cut.ext fun _ => rfl

@[simp] theorem mapInj_bot : p.mapInj hp ⊥ = ⊥ := (p.gc_mapInj hp).l_bot

theorem range_comp_incl (X : F.Cut) :
    (p.comp X.incl).range (fun U => (hp U).comp (X.incl_injective U)) = p.mapInj hp X :=
  (Cut.copy_eq ..).symm

/-- Iso between a cut and its image. -/
def mapInjIso (X : F.Cut) : X.sub.Iso (p.mapInj hp X).sub :=
  (p.comp X.incl).subIso _ (p.range_comp_incl hp X)

@[simp] theorem incl_mapInjIso (X : F.Cut) :
    (p.mapInj hp X).incl.comp (p.mapInjIso hp X).hom = p.comp X.incl := rfl

theorem mapInj_eq_map [C.Full] (X : F.Cut) : p.mapInj hp X = p.map X := by
  apply eq_of_forall_ge_iff
  intro; rw [gc_mapInj, gc]

theorem map_obj_injective [C.Full] (hp : ∀ U, Function.Injective (p.app U))
    (X : F.Cut) (U : S.Obj) :
    (p.map X).obj U = (p.app U).map (X.obj U) := by rw [← mapInj_eq_map p hp]; rfl

section map

variable [C.Full]

@[simp] theorem map_bot : p.map ⊥ = ⊥ := p.gc.l_bot

theorem map_sup (X Y : F.Cut) : p.map (X ⊔ Y) = p.map X ⊔ p.map Y := p.gc.l_sup

theorem map_iSup {ι : Sort*} (X : ι → F.Cut) : p.map (⨆ i, X i) = ⨆ i, p.map (X i) := p.gc.l_iSup

theorem comap_iInf {ι : Sort*} (Y : ι → G.Cut) :
    p.comap (⨅ i, Y i) = ⨅ i, p.comap (Y i) := p.gc.u_iInf

@[simp] theorem id_map (X : F.Cut) : F.id.map X = X := by
  apply eq_of_forall_ge_iff
  intro; rw [gc, id_comap]

theorem comp_map (q : G.Hom H) (p : F.Hom G) (X : F.Cut) :
    (q.comp p).map X = q.map (p.map X) := by
  apply eq_of_forall_ge_iff
  intro; rw [gc, gc, gc, comp_comap]

theorem image_comp (q : G.Hom H) (p : F.Hom G) : (q.comp p).image = q.map p.image := q.comp_map p _

theorem image_le (Y : G.Cut) : p.image ≤ Y ↔ ∀ U, (p.app U).range ≤ Y.obj U :=
  (p.gc _ _).trans le_comap_iff

end map

theorem ker_comp (q : G.Hom H) (p : F.Hom G) : (q.comp p).ker = p.comap q.ker := rfl

end Hom

namespace Cut

variable (X : F.Cut)

@[simp] theorem range_incl :
    X.incl.range X.incl_injective = X := Cut.ext fun U => (X.obj U).range_incl

@[simp] theorem image_incl [C.Full] : X.incl.image = X := by
  rw [X.incl.image_eq_range X.incl_injective, X.range_incl]

@[simp] theorem ker_incl : X.incl.ker = ⊥ := Hom.ker_eq_bot.mpr X.incl_injective

/-- Correspondence of cuts below X with cuts in X. -/
def subOrderIso : Set.Iic X ≃o X.sub.Cut where
  toFun Y := X.incl.comap Y.1
  invFun Y := ⟨X.incl.mapInj X.incl_injective Y, by
    simpa only [Set.mem_Iic, Hom.mapInj_top, range_incl] using
      X.incl.mapInj_mono X.incl_injective (le_top (a := Y))⟩
  left_inv Y := Subtype.ext (by
    dsimp only
    rw [Hom.mapInj_comap, range_incl, inf_eq_right.mpr Y.2])
  right_inv Y := Hom.comap_mapInj _ X.incl_injective Y
  map_rel_iff' := by
    intro Y Z
    change X.incl.comap Y.1 ≤ X.incl.comap Z.1 ↔ Y.1 ≤ Z.1
    rw [← X.incl.gc_mapInj X.incl_injective, Hom.mapInj_comap, range_incl, inf_eq_right.mpr Y.2]

/-- Inclusion between nested cuts. -/
def inclusion (Y : F.Cut) (h : X ≤ Y) : X.sub.Hom Y.sub :=
  F.id.subMap X Y h

@[simp] theorem incl_inclusion (Y : F.Cut) (h) :
    Y.incl.comp (X.inclusion Y h) = X.incl := rfl

theorem inclusion_injective (Y : F.Cut) (h) (U : S.Obj) :
    Function.Injective ((X.inclusion Y h).app U) :=
  fun _ _ e => X.incl_injective U (congrArg (Y.incl.app U) e)

theorem range_inclusion (Y : F.Cut) (h) :
    (X.inclusion Y h).range (X.inclusion_injective Y h) = Y.incl.comap X := by
  refine ext fun U => Obj.Cut.ext fun y => ?_
  rw [Hom.range_obj, Obj.Hom.mem_range]
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hy => ⟨⟨y.1,hy⟩, rfl⟩⟩

def inclusionIso (Y : F.Cut) (h : X ≤ Y) :
    X.sub.Iso (Y.incl.comap X).sub :=
  (X.inclusion Y h).subIso _ (X.range_inclusion Y h)

@[simp] theorem incl_inclusionIso (Y : F.Cut) (h) :
    (Y.incl.comap X).incl.comp (X.inclusionIso Y h).hom = X.inclusion Y h := rfl

end Cut

namespace Iso

variable (e : F.Iso G)

set_option backward.isDefEq.respectTransparency false in
/-- Cut transport; strictly computes the stage cut transport objectwise. -/
def cut : F.Cut ≃o G.Cut where
  toFun := e.hom.mapInj (fun U => (e.app U).injective)
  invFun := e.symm.hom.mapInj (fun U => (e.symm.app U).injective)
  left_inv _ := Cut.ext (fun U => (e.app U).symm_cut_cut _)
  right_inv _ := Cut.ext (fun U => (e.app U).cut_symm_cut _)
  map_rel_iff' {X Y} := by
    have h (U : S.Obj) := (e.app U).injective
    change e.hom.mapInj h X ≤ e.hom.mapInj h Y ↔ _
    rw [Hom.gc_mapInj, Hom.comap_mapInj]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem cut_obj (X : F.Cut) (U : S.Obj) :
    (e.cut X).obj U = (e.app U).cut (X.obj U) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem cut_eq_map [C.Full] (X : F.Cut) :
    e.cut X = e.hom.map X := e.hom.mapInj_eq_map (fun U => (e.app U).injective) X

set_option backward.isDefEq.respectTransparency false in
theorem comap_eq_cut (Y : G.Cut) :
    e.hom.comap Y = e.symm.cut Y := Cut.ext fun U => (e.app U).comap_eq_cut _

set_option backward.isDefEq.respectTransparency false in
theorem cut_apply (X : F.Cut) :
    e.cut X = e.hom.mapInj (fun U => (e.app U).injective) X := rfl

-- Use intentionally rather than simp: on application to a cut these are
-- definitionally equal, but comparing directly can be costly.
set_option backward.isDefEq.respectTransparency false in
theorem cut_symm : e.cut.symm = e.symm.cut := OrderIso.ext <|
  funext fun Y => (e.symm.cut_apply Y).symm

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem cut_symm_cut (Y : G.Cut) : e.cut (e.symm.cut Y) = Y :=
  e.cut.apply_symm_apply Y

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem symm_cut_cut (X : F.Cut) : e.symm.cut (e.cut X) = X :=
  e.cut.symm_apply_apply X

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem cut_refl : (refl F).cut = OrderIso.refl F.Cut :=
  OrderIso.ext (funext (fun _ => Cut.ext fun _ => Obj.Hom.id_map _))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem trans_cut (e' : G.Iso H) (X : F.Cut) :
    (e.trans e').cut X = e'.cut (e.cut X) :=
  Cut.ext (fun U => (e.app U).trans_cut _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Restricted iso between subfunctors. -/
def sub (X : F.Cut) (Y : G.Cut) (h : e.cut X = Y) :
    X.sub.Iso Y.sub :=
  (e.hom.comp X.incl).subIso _
    ((e.hom.range_comp_incl (fun U => (e.app U).injective) X).trans h)

@[simp] theorem incl_sub (X : F.Cut) (Y : G.Cut) (h) :
    Y.incl.comp (e.sub X Y h).hom = e.hom.comp X.incl := rfl

end Iso

def topSubIso (F : LexMod S C) : (⊤ : F.Cut).sub.Iso F :=
  (⊤ : F.Cut).incl.iso (fun U => ⟨(⊤ : F.Cut).incl_injective U, fun x => ⟨⟨x,trivial⟩,rfl⟩⟩)

@[simp] theorem topSubIso_hom : F.topSubIso.hom = (⊤ : F.Cut).incl := rfl

theorem bot_sub_subsingleton (F : LexMod S C) (U : S.Obj) : Subsingleton ((⊥ : F.Cut).sub.obj U) :=
  ⟨fun x y => Subtype.ext ((show x.1 = 0 from x.2).trans (show y.1 = 0 from y.2).symm)⟩

/-! ## Transport of cuts through a left exact functor -/

variable {D : Stage} {F' : LexMod S D}

namespace Cut

variable (X : F.Cut) (P : AddFun C D) [P.LExact]

/-- Push of the inclusion transformation. -/
def pushIncl : (X.sub.push P).Hom (F.push P) where
  app U := P.map (X.incl.app U)
  naturality U V f := by
    rw [push_map, push_map, ← P.map_comp, ← P.map_comp, X.incl.naturality]

theorem pushIncl_injective (U : S.Obj) : Function.Injective ((X.pushIncl P).app U) :=
  P.map_injective (X.incl_injective U)

/-- Push through a left exact functor. -/
def push : (F.push P).Cut := (X.pushIncl P).range (X.pushIncl_injective P)

theorem push_obj (U : S.Obj) : (X.push P).obj U = P.cut (X.obj U) := rfl

def pushSubIso : (X.sub.push P).Iso (X.push P).sub :=
  (X.pushIncl P).subIso (X.pushIncl_injective P) rfl

theorem incl_pushSubIso : (X.push P).incl.comp (X.pushSubIso P).hom = X.pushIncl P := rfl

end Cut

namespace Link

variable {P : AddFun C D} [P.LExact] (l : Link P F F')

/-- Transport of a cut through a link. -/
def sendCut (X : F.Cut) : F'.Cut := l.cut (X.push P)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem sendCut_obj (X : F.Cut) (U : S.Obj) :
    (l.sendCut X).obj U = (l.link U).cut (X.obj U) := rfl

def relCut (X : F.Cut) (X' : F'.Cut) : Prop := l.sendCut X = X'

theorem rel_sendCut (X : F.Cut) : l.relCut X (l.sendCut X) := rfl

variable {X : F.Cut} {X' : F'.Cut}

theorem relCut.eq {l : Link P F F'} (h : l.relCut X X') : l.sendCut X = X' := h

set_option backward.isDefEq.respectTransparency false in
theorem relCut_iff :
    l.relCut X X' ↔ ∀ U, (l.link U).relCut (X.obj U) (X'.obj U) :=
  ⟨fun e U => congrArg (fun x : F'.Cut => x.obj U) e.eq, fun h => Cut.ext (fun U => h U)⟩

theorem relCut.obj {l : Link P F F'} (h : l.relCut X X') (U : S.Obj) :
    (l.link U).relCut (X.obj U) (X'.obj U) :=
  l.relCut_iff.mp h U

/-- Transport on corresponding subfunctors. -/
def linkSub (h : l.relCut X X') : Link P X.sub X'.sub :=
  (X.pushSubIso P).trans (l.sub _ _ h)

theorem linkSub_link (h : l.relCut X X') (U : S.Obj) :
    (l.linkSub h).link U = (l.link U).sub (h.obj U) := rfl

end Link
end OAI.NumberTheory.BSD.LexMod
