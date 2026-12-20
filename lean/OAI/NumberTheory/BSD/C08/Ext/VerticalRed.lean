module

import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.C08.Ext.Vertical
public import OAI.NumberTheory.BSD.C07.Persistence.Red
public import OAI.NumberTheory.BSD.C08.Ext.Regular
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
public import OAI.NumberTheory.BSD.C06.LexCut.Red
public import OAI.NumberTheory.BSD.C03.RegularOps

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.VerticalExt

open AG

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {E : Geo} {i : Axis}
variable {R : Rot V G} {R' : Rot V' G} {M : V.Map V'} {k' : A'.KLin Kalg}
variable (v : VerticalExt E i R R' M k')

section integral

variable (σ τ : VerticalSlot R)

/-- Integrality of a generic arrow extending an old-slot arrow need only
be checked on the renewed bag. -/
theorem integral_genHom {f : σ.bag.fiber ⟶ₒ τ.bag.fiber} {f'}
    (h : (v.bagLink σ).fiber.relHom (v.bagLink τ).fiber f f') :
    (v.slot σ).Integral (v.slot τ) (v.genHom σ τ f) ↔
      (v.bag σ).Integral (v.bag τ) f' :=
  Iff.trans
    (BLex.integral_iff_eval v.hasLines (v.exact_slot σ) 0)
    (v.integral_genHom_eval_zero σ τ h)

theorem integral_genHom_of_rel {f : σ.bag.fiber ⟶ₒ τ.bag.fiber}
    (f' : v.bag σ ⟶ᵦ v.bag τ)
    (h : (v.bagLink σ).fiber.relHom (v.bagLink τ).fiber f f'.fiber) :
    (v.slot σ).Integral (v.slot τ) (v.genHom σ τ f) :=
  (v.integral_genHom σ τ h).mpr f'.integral

/-! In particular full → slot is integral; moreover it is surjective
at good widths. -/

variable [A.TorsionComplete] [BagAPI]

theorem integral_proj :
    (v.slot σ.toFull).Integral (v.slot σ) (v.genHom _ _ σ.proj.fiber) :=
  (BLex.integral_iff_eval v.hasLines (v.exact_slot _) 0).mpr (by
    have e := v.proj_fiber _ _ _ σ.w σ.good 0 .zero
    have h := (v.proj _ _ _ σ.w σ.good 0 .zero).integral
    rw [e] at h
    exact h)

/-- Family projection. -/
def projHom : (v.slot σ.toFull).Hom (v.slot σ) := (v.integral_proj σ).lift

theorem projHom_gen : (v.projHom σ).gen = v.genHom _ _ σ.proj.fiber := rfl

theorem projHom_eval (W) (h : GoodWidthIn {i} W) :
    (v.projHom σ).eval W = v.proj _ _ _ σ.w σ.good W h :=
  AC.Bundle.Hom.ext_fiber (v.proj_fiber _ _ _ σ.w σ.good W h).symm

theorem projHom_surjective (W) (h : GoodWidthIn {i} W) :
    Function.Surjective ((v.projHom σ).eval W).obj := by
  rw [v.projHom_eval σ W h]
  exact v.proj_surjective _ _ _ _ _ _ _

theorem projHom_slotIso :
    (v.slotIso σ).hom ∘ᵦ (v.projHom σ).eval 0 =
      (v.renew.obj σ.x).masks.bagProj σ.B σ.K σ.w ∘ᵦ (v.slotIso σ.toFull).hom := by
  apply v.slotIso_naturality _ _ _ _ (v.projHom_gen σ)
  unfold bagLink
  have h := v.renew.bag_proj _ _ _ σ.w σ.good
  rw [← v.renew.bagLink_full σ.x σ.B σ.w σ.toFull.good] at h
  exact h

end integral

section model

variable (σ : VerticalSlot R)

/-- Raw tensor family. -/
@[implicit_reducible] def model : BLex (widthChart E {i}) A' :=
  v.J.tensLeft (M.F.bundle σ.bag)

theorem model_gen : (v.model σ).gen = (v.slot σ).gen := rfl

theorem exact_model : (v.model σ).Exact := v.exact_J.tensLeft _

/-- Model link, before modifying lattices to define the actual family. -/
abbrev modelLink (U) :
    (M.tensorRight (v.J.obj U)).F.Link σ.bag ((v.model σ).obj U) :=
  M.tensorRightLink _ _

variable (p : pr)

theorem modelLink_bireg (U) :
    (V'.place p).Bireg ((M.tensorRight (v.J.obj U)).F.bundle σ.bag)
      ((v.model σ).obj U) (.refl _) :=
  (V'.place p).bireg_fiber (v.modelLink σ U).iso

theorem bireg_eval_zero :
    (V'.place p).Bireg ((v.model σ).eval 0) ((v.slot σ).eval 0) (.refl _) := by
  have h := (v.bagLink σ).good p
  rw [← v.slotIso_fiber] at h
  have t := h.trans ((V'.place p).bireg_fiber (v.slotIso σ)).symm
  rw [Obj.Iso.trans_symm] at t
  have u := (v.modelLink_bireg σ p (.ofTag 0)).symm.trans t
  erw [Obj.Iso.symm_refl, Obj.Iso.refl_trans] at u
  exact u

/-- Generic comparison with raw tensor is biregular. -/
theorem bireg (U) :
    (V'.place p).Bireg ((v.model σ).obj U) ((v.slot σ).obj U) (.refl _) :=
  (BLex.bireg_iff_eval v.hasLines (v.exact_model σ) (v.exact_slot σ)
    0 (e := .refl _)).mpr (v.bireg_eval_zero σ p) U

/-- Weak link from old bag at each object. -/
def link (U) :
    (M.tensorRight (v.J.obj U)).WeakLink σ.bag ((v.slot σ).obj U) where
  fiber := (M.tensorRight (v.J.obj U)).F.G.root σ.bag.fiber
  good q := by
    have h := (v.modelLink_bireg σ q U).trans (v.bireg σ q U)
    erw [Obj.Iso.refl_trans] at h
    exact h

variable (τ : VerticalSlot R)

theorem rel_genHom (f : σ.bag.fiber ⟶ₒ τ.bag.fiber) (U) :
    (v.link σ U).fiber.relHom (v.link τ U).fiber f ((v.genHom σ τ f).app U) :=
  (M.tensorRight (v.J.obj U)).F.G.root_rel_map f

theorem rel_slotIso :
    (v.link σ (.ofTag 0)).fiber.relIso
      (v.bagLink σ).fiber (.refl _) (v.slotIso σ).fiber := by
  rw [slotIso_fiber]
  exact (v.bagLink σ).rel_fiber_iso

end model

/-! ## On reduction -/

variable (p : pr) (t : ℝ)

local notation "P" => V.place p
local notation "Q" => V'.place p

section model

variable (σ : VerticalSlot R)

/-- Reduced comparison with raw tensor model. -/
def redIso (U) :
    (Q).R t ((v.model σ).obj U) ≅ₒ (Q).R t ((v.slot σ).obj U) :=
  (v.bireg σ p U).redIso t

theorem redIso_natural (U W : (widthChart E {i}).Obj) (a : U.vb ⟶ᵥ W.vb) :
    Sq (v.redIso p t σ U).hom (v.redIso p t σ W).hom
      (((v.model σ).map U W a).red Q t)
      (((v.slot σ).map U W a).red Q t) := by
  constructor
  have h := ((v.bireg σ p W).sync t).comp ((Q).sync_map t ((v.model σ).map U W a))
  have k := ((Q).sync_map t ((v.slot σ).map U W a)).comp ((v.bireg σ p U).sync t)
  exact h.unique k

abbrev modelRed (U) :
    (M.tensorRight (v.J.obj U)).F.C.Link ((P).R t σ.bag) ((Q).R t ((v.model σ).obj U)) :=
  M.tensorRightRed (v.J.obj U) p t σ.bag

open PlaceEnv.Map

theorem rel_redIso (U) :
    (v.modelRed p t σ U).relIso
      ((v.link σ U).red p t) (.refl _) (v.redIso p t σ U) := by
  let m := (M.tensorRight (v.J.obj U)).weak (v.modelLink σ U)
  have e : m.red p t = v.modelRed p t σ U := red_weak ..
  rw [← e]
  have h : m.fiber.relIso (v.link σ U).fiber (.refl _) (.refl _) :=
    m.fiber.rel_refl
  exact WeakLink.rel_sync h.hom ((P).sync_id t σ.bag) ((v.bireg σ p U).sync t)

theorem rel_slotIso_red :
    ((v.link σ (.ofTag 0)).red p t).relHom ((v.bagLink σ).red p t)
      ((P).R t σ.bag).id ((v.slotIso σ).hom.red Q t) :=
  WeakLink.rel_sync (v.rel_slotIso σ).hom ((P).sync_id t σ.bag)
    ((Q).sync_map t (v.slotIso σ).hom)

end model

section map

variable (σ τ : VerticalSlot R) (f : (V.place p).R t σ.bag ⟶ₒ (V.place p).R t τ.bag)

/-- Extension on pointwise reduction. -/
def redMap (U) :
    (Q).R t ((v.slot σ).obj U) ⟶ₒ (Q).R t ((v.slot τ).obj U) :=
  ((v.link σ U).red p t).map ((v.link τ U).red p t) f

theorem rel_redMap (U) :
    ((v.link σ U).red p t).relHom ((v.link τ U).red p t) f (v.redMap p t σ τ f U) := rfl

private theorem relSq {S T : Stage} {F : AddFun S T} {X Y : S.Obj} {f : X ⟶ₒ Y}
    {a b c d : T.Obj} {g : a ⟶ₒ b} {h : c ⟶ₒ d} {l : a ⟶ₒ c} {r : b ⟶ₒ d}
    {A : F.Link X a} {B : F.Link Y b} {C : F.Link X c} {D : F.Link Y d}
    (L : A.relHom C X.id l) (R : B.relHom D Y.id r)
    (G : A.relHom B f g) (H : C.relHom D f h) :
    Sq l r g h :=
  ⟨(R.comp G).unique (H.comp L)⟩

theorem redMap_sq (U) :
    Sq (v.redIso p t σ U).hom (v.redIso p t τ U).hom
      ((v.modelRed p t σ U).map (v.modelRed p t τ U) f)
      (v.redMap p t σ τ f U) :=
  relSq (v.rel_redIso p t σ U).hom (v.rel_redIso p t τ U).hom
    ((v.modelRed p t σ U).rel_map (v.modelRed p t τ U) f)
    (v.rel_redMap p t σ τ f U)

private theorem cube {S : Stage} {X Y Z W X' Y' Z' W' : S.Obj}
    {a : X ⟶ₒ Y} {b : Z ⟶ₒ W} {f : X ⟶ₒ Z} {g : Y ⟶ₒ W}
    {a' : X' ⟶ₒ Y'} {b' : Z' ⟶ₒ W'} {f' : X' ⟶ₒ Z'} {g' : Y' ⟶ₒ W'}
    {x : X ≅ₒ X'} {y : Y ⟶ₒ Y'} {z : Z ⟶ₒ Z'} {w : W ⟶ₒ W'}
    (A : Sq x.hom y a a') (B : Sq z w b b')
    (F : Sq x.hom z f f') (G : Sq y w g g')
    (h : Sq f g a b) :
    g' ∘ₒ a' = b' ∘ₒ f' := by
  apply (Obj.Hom.cancel_right x.surjective).mp
  rw [← (A.horiz G).w, h.w, (F.horiz B).w]

theorem redMap_natural (U W : (widthChart E {i}).Obj) (a : U.vb ⟶ᵥ W.vb) :
    v.redMap p t σ τ f W ∘ₒ ((v.slot σ).map U W a).red Q t =
      ((v.slot τ).map U W a).red Q t ∘ₒ v.redMap p t σ τ f U :=
  cube (v.redIso_natural p t σ U W a) (v.redIso_natural p t τ U W a)
    (v.redMap_sq p t σ τ f U) (v.redMap_sq p t σ τ f W)
    ⟨(M.tensorRightRed_natural p t (v.J.map U W a) f).symm⟩

theorem redMap_slotIso {f'}
    (h : ((v.bagLink σ).red p t).relHom ((v.bagLink τ).red p t) f f') :
    Sq ((v.slotIso σ).hom.red Q t) ((v.slotIso τ).hom.red Q t)
      (v.redMap p t σ τ f (.ofTag 0)) f' :=
  relSq (v.rel_slotIso_red p t σ) (v.rel_slotIso_red p t τ) (v.rel_redMap p t σ τ f _) h

theorem redMap_sync {g} (h : (P).Sync t σ.bag τ.bag g f) (U) :
    (Q).Sync t ((v.slot σ).obj U) ((v.slot τ).obj U)
      ((v.genHom σ τ g).app U) (v.redMap p t σ τ f U) :=
  PlaceEnv.Map.WeakLink.sync (v.rel_genHom σ τ g U) (v.rel_redMap p t σ τ f U) h

theorem redMap_eq {g} (h : (P).Sync t σ.bag τ.bag g f)
    (e : (v.slot σ).Hom (v.slot τ)) (he : e.gen = v.genHom σ τ g) (U) :
    v.redMap p t σ τ f U = (e.app U).red Q t := by
  have s := v.redMap_sync p t σ τ f h U
  rw [← he] at s
  exact s.unique ((Q).sync_map t (e.app U))

end map

/-! ## Point functor -/

variable [AC.BarePlace.EvalGap] [A'.TorsionComplete] (ht : 0 < t)
local notation "D" => AC.Place.point Q t ht

variable (σ τ : VerticalSlot R) (f : (V.place p).R t σ.bag ⟶ₒ (V.place p).R t τ.bag)

theorem redMap_natural_point (U W : (widthChart E {i}).Obj) (a : U.vb ⟶ᵥ W.vb) :
    (Q).wrapRKHom t _ _ (v.redMap p t σ τ f W) ∘ₒ (D).map ((v.slot σ).map U W a) =
      (D).map ((v.slot τ).map U W a) ∘ₒ (Q).wrapRKHom t _ _ (v.redMap p t σ τ f U) :=
  congrArg ((Q).wrapRKHom t ((v.slot σ).obj U) ((v.slot τ).obj W))
    (v.redMap_natural p t σ τ f U W a)

/-- Arrow on reduced elliptic families extending an old reduction arrow. -/
def redHom : ((v.slot σ).red D).Hom ((v.slot τ).red D) :=
  (v.slot σ).redLift D
    (fun U => (v.slot τ).compare D U ∘ₒ (Q).wrapRKHom t _ _ (v.redMap p t σ τ f U))
    (fun U W a => by rw [Obj.Hom.assoc, v.redMap_natural_point,
      ← Obj.Hom.assoc, (v.slot τ).compare_map, Obj.Hom.assoc])

theorem redHom_compare (U) :
    (v.redHom p t ht σ τ f).app U ∘ₒ (v.slot σ).compare D U =
      (v.slot τ).compare D U ∘ₒ (Q).wrapRKHom t _ _ (v.redMap p t σ τ f U) :=
  (v.slot σ).redLift_app D _ _ ((v.exact_slot σ).canRed D).lexifies U

/-- Comparison renewed slot → family on reduction. -/
def redSlotIso :
    (D).obj (v.bag σ) ≅ₒ ((v.slot σ).red D).eval 0 :=
  ((D).mapIso (v.slotIso σ)).symm.trans
    (((v.exact_slot σ).canRed D).iso (.ofTag 0) ((v.exact_slot σ).acyclic _))

theorem redHom_sq {f'}
    (h : ((v.bagLink σ).red p t).relHom ((v.bagLink τ).red p t) f f') :
    Sq (v.redSlotIso p t ht σ).hom (v.redSlotIso p t ht τ).hom
      ((Q).wrapRKHom t _ _ f') ((v.redHom p t ht σ τ f).eval 0) := by
  have a : Sq ((D).mapIso (v.slotIso σ)).hom ((D).mapIso (v.slotIso τ)).hom
      ((Q).wrapRKHom t _ _ (v.redMap p t σ τ f (.ofTag 0)))
      ((Q).wrapRKHom t _ _ f') :=
    ⟨congrArg ((Q).wrapRKHom t ((v.slot σ).eval 0) (v.bag τ)) (v.redMap_slotIso p t σ τ f h).w⟩
  exact a.vinv.vert ⟨(v.redHom_compare p t ht σ τ f _).symm⟩

end OAI.NumberTheory.BSD.VerticalExt
