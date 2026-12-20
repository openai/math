module

public import OAI.NumberTheory.BSD.C06.XP.BasicOps
public import OAI.NumberTheory.BSD.C06.XP.Split
public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.XP.BaseSplit
import OAI.NumberTheory.BSD.AG.Stage.Basic
import OAI.NumberTheory.BSD.Cat.NaryBasic

/-!
# Basic operations on box witnesses

`splitTo` formulas and some specializations from general XP.

-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

variable [stage.GradeAPI]

namespace XP

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F F' : ∀ i, LexMod (widthChart E (s i)) C}
  {G G' : LexMod (widthChart E t) C}
variable (x : IsBox F G)
variable (h : FParts s t) (W : ι → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)

theorem congr_splitTo (e : ∀ i, (F i).Iso (F' i)) (d : G.Iso G') :
    (x.congr e d).splitTo h W V hW hv =
      (d.eval V).symm.trans ((x.splitTo h W V hW hv).trans (Obj.Iso.tensor fun i => (e i).eval (W i))) :=
  x.congr_via ..

theorem congr_split (e : ∀ i, (F i).Iso (F' i)) (d : G.Iso G') :
    (x.congr e d).split h W hW =
      (d.eval _).symm.trans ((x.split h W hW).trans (Obj.Iso.tensor fun i => (e i).eval (W i))) :=
  x.congr_splitTo ..

theorem splitTo_eq_split [EncodeAPI] :
    x.splitTo h W V hW hv = (G.evalCongr (congrArg _ hv)).trans (x.split h W hW) := by
  subst V
  rw [evalCongr_refl]
  rfl

end XP

namespace XP₂

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ F₁' : LexMod (widthChart E s₁) C} {F₂ F₂' : LexMod (widthChart E s₂) C}
  {G G' : LexMod (widthChart E t) C}
variable (x : IsBox₂ F₁ F₂ G)
variable (h : FParts₂ s₁ s₂ t) (W₁ : Width) (W₂ : Width) (V : Width)
  (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂)

theorem congr_splitTo (e₁ : F₁.Iso F₁') (e₂ : F₂.Iso F₂') (d : G.Iso G') :
    (x.congr e₁ e₂ d).splitTo h W₁ W₂ V hW₁ hW₂ hv =
      (d.eval V).symm.trans ((x.splitTo h W₁ W₂ V hW₁ hW₂ hv).trans ((e₁.eval W₁).tens (e₂.eval W₂))) :=
  x.congr_via ..

theorem congr_split (e₁ : F₁.Iso F₁') (e₂ : F₂.Iso F₂') (d : G.Iso G') :
    (x.congr e₁ e₂ d).split h W₁ W₂ hW₁ hW₂ =
      (d.eval _).symm.trans ((x.split h W₁ W₂ hW₁ hW₂).trans ((e₁.eval W₁).tens (e₂.eval W₂))) :=
  x.congr_splitTo ..

theorem splitTo_eq_split [EncodeAPI] :
    x.splitTo h W₁ W₂ V hW₁ hW₂ hv = (G.evalCongr (congrArg _ hv)).trans (x.split h W₁ W₂ hW₁ hW₂) := by
  subst V
  rw [evalCongr_refl]
  rfl

end XP₂

namespace XP

section Bool

variable {s : Bool → Scope} {t : Scope}
variable {F F' : ∀ i, LexMod (widthChart E (s i)) C}
  {G G' : LexMod (widthChart E t) C}
variable (x : IsBox F G)
variable (h : FParts s t) (W : Bool → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)

omit [stage.GradeAPI] in
theorem pair_sum {V : Width} {W : Bool → Width} (hv : V = ∑ i, W i) :
    V = W false + W true := by rw [hv, Fintype.sum_bool, add_comm]

theorem bool_splitTo :
    x.bool.splitTo (FParts₂.bool_iff.mp h) (W false) (W true) V (hW _) (hW _) (pair_sum hv) =
      (x.splitTo h W V hW hv).trans (Obj.tensorBool fun i => (F i).eval (W i)) := by
  rw [XP₂.splitTo, x.bool_via (fun i => .ofTag (W i)), ← x.splitTo_eq_via h W V hW hv]
  exact (XP₂.splitFrame ..).iso_isPerm.trans (VB.prodTensorBool_isPerm _).symm

variable (F)

/-- From binary to Bool (for any given Bool-indexed data). -/
abbrev boxOfBool (y : IsBox₂ (F false) (F true) G) : IsBox F G :=
  ofBool _ F G y

theorem ofBool_splitTo (y : IsBox₂ (F false) (F true) G) :
    (boxOfBool F y).splitTo h W V hW hv =
      (y.splitTo (FParts₂.bool_iff.mp h) (W false) (W true) V (hW _) (hW _) (pair_sum hv)).trans
        (Obj.tensorBool fun i => (F i).eval (W i)).symm := by
  rw [boxOfBool, splitTo, ofBool_via, ← y.splitTo_eq_via _ _ _ _ (hW _) (hW _) (pair_sum hv)]
  exact (splitFrame ..).iso_isPerm.trans (VB.prodTensorBool_isPerm _)

end Bool

end XP

omit [stage.GradeAPI] in
/-- Bool-indexed witness from binary, using `Bool.rec`. For
already chosen Bool-indexed data, use `XP.boxOfBool`. -/
abbrev XP₂.toBoxBool {s₁ s₂ t : Scope}
    {F₁ : LexMod (widthChart E s₁) C} {F₂ : LexMod (widthChart E s₂) C}
    {G : LexMod (widthChart E t) C} (x : IsBox₂ F₁ F₂ G) :
    IsBox (s := Bool.rec s₁ s₂) (Bool.rec F₁ F₂) G :=
  XP.boxOfBool _ x

namespace XP

section Reindex

variable {ι κ : Type} {s : ι → Scope} {t : Scope}
variable {F : ∀ i, LexMod (widthChart E (s i)) C}
  {G : LexMod (widthChart E t) C}

variable (F) in
abbrev boxUnreindex [Finite ι] [Finite κ] (e : κ ≃ ι) (y : IsBox (fun j => F (e j)) G) : IsBox F G :=
  unreindex _ F e y

variable [Fintype ι] [Fintype κ]
variable (x : IsBox F G)
variable (h : FParts s t) (W : ι → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)
variable (e : κ ≃ ι)

theorem reindex_splitTo :
    (x.reindex e).splitTo (h.reindex e) (fun j => W (e j)) V (fun j => hW (e j))
      (hv.trans (e.sum_comp W).symm) =
      (x.splitTo h W V hW hv).trans (Obj.tensorEquiv e fun i => (F i).eval (W i)).symm := by
  rw [splitTo, x.reindex_via e (fun i => .ofTag (W i)), ← x.splitTo_eq_via h W V hW hv]
  exact (splitFrame ..).iso_isPerm.trans (VB.prodTensorEquiv_isPerm _ _)

variable (F)

theorem unreindex_splitTo (y : IsBox (fun j => F (e j)) G) :
    (boxUnreindex F e y).splitTo h W V hW hv =
      (y.splitTo (h.reindex e) (fun j => W (e j)) V (fun j => hW (e j))
        (hv.trans (e.sum_comp W).symm)).trans
        (Obj.tensorEquiv e fun i => (F i).eval (W i)) := by
  rw [boxUnreindex, splitTo, unreindex_via, ← y.splitTo_eq_via (h.reindex e) _ V _
    (hv.trans (e.sum_comp W).symm)]
  exact (splitFrame ..).iso_isPerm.trans (VB.prodTensorEquiv_isPerm _ _).symm

end Reindex

section One

omit [stage.GradeAPI] in
theorem _root_.OAI.NumberTheory.BSD.LexMod.boxProj_self (E : Geo) (s : Scope) :
    boxProj E s s = .id _ := stage.resize_self

variable {ι : Type} [Unique ι] {s : ι → Scope}
variable (F : ∀ i, LexMod (widthChart E (s i)) C)

abbrev boxOne : IsBox F (F default) :=
  one F _ (boxProj_self _ _)

omit [stage.GradeAPI] in
variable {F} in
theorem isMap_boxOne {F' : ∀ i, LexMod (widthChart E (s i)) C}
    (f : ∀ i, (F i).Hom (F' i)) :
    (boxOne F).IsMap (boxOne F') f (f default) :=
  isMap_one _ _ f

variable [Fintype ι] (W : ι → Width) (hW : ∀ i, GoodWidthIn (s i) (W i))

theorem boxOne_splitTo :
    (boxOne F).splitTo (.of_subsingleton s default) W (W default) hW (Fintype.sum_unique W).symm =
      (Obj.tensorOne fun i => (F i).eval (W i)).symm := by
  have ht := (splitFrame E (.of_subsingleton s default) W (W default) hW (Fintype.sum_unique W).symm).iso_isPerm.trans
    (splitOne_isPerm (fun i => (widthChart E (s i)).X) (fun i => boxProj E (s default) (s i))
      (boxProj_self ..) (fun i => (tagLine E (s i) (W i)).vb))
  rw [splitTo, boxOne, one_via, ht.unique (.refl _) (inferInstanceAs (Subsingleton Unit)), mapIso_refl]
  rfl

end One

section Empty

variable {ι : Type} [IsEmpty ι] {s : ι → Scope} {t : Scope}
variable (F : ∀ i, LexMod (widthChart E (s i)) C)
variable (G : LexMod (widthChart E t) C) (e : G.base ≅ₒ C.unit)

abbrev boxEmpty : IsBox F G :=
  empty _ F G e

variable [Fintype ι] (h : FParts s t)

theorem boxEmpty_splitTo [EncodeAPI] (W : ι → Width) :
    (boxEmpty F G e).splitTo h W 0 (fun i => isEmptyElim i) (by simp) =
      G.evalZero.trans (e.trans (Obj.tensorEmpty fun i => (F i).eval (W i)).symm) := by
  rw [Subsingleton.elim W (fun _ => 0)]
  refine Obj.Iso.ext fun x => (Obj.tensorEmpty _).injective ?_
  rw [Obj.Iso.trans_apply, Obj.Iso.trans_apply, Obj.Iso.apply_symm_apply]
  have ht := (boxEmpty F G e).evalZero_base h
  have sq := Obj.tensorEmpty_sq (fun i => (F i).evalZero.hom)
  calc
    _ = (Obj.tensorEmpty _) (((boxEmpty F G e).splitTo h (fun _ => 0) 0 (fun _ => .zero) (by simp)).trans
          (Obj.Iso.tensor fun i => (F i).evalZero) x) := (DFunLike.congr_fun sq.w _).symm
    _ = _ := by rw [← ht, boxEmpty, empty_base, Obj.Iso.trans_apply, Obj.Iso.trans_apply,
        Obj.Iso.apply_symm_apply]

end Empty

end XP

end OAI.NumberTheory.BSD.LexMod
