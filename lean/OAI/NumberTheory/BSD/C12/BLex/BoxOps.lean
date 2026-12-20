module

public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C12.BLex.XPOps
public import OAI.NumberTheory.BSD.C12.BLex.WidthChange
public import OAI.NumberTheory.BSD.C12.BLex.XPTensorTwo
public import OAI.NumberTheory.BSD.C06.XP.BoxBinary
import OAI.NumberTheory.BSD.C06.XP.BaseSplit

/-! Operations on boxes and formulas for split evaluations. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD.AC
open OAI.NumberTheory.BSD.LexMod (boxProj_comp boxProj_self)
open OAI.NumberTheory.BSD.LexMod.XP (pair_sum flatten_sum flatten_valid)
open OAI.NumberTheory.BSD.LexMod.XP₂ (combine_sum fuse_sum)

namespace OAI.NumberTheory.BSD.BLex
open AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

variable [stage.GradeAPI] [EncodeAPI]

namespace XP
variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) C}
  {G : BLex (widthChart E t) C}

variable (x : IsBox F G) (h : FParts s t)

theorem evalZero_base :
    G.evalZero.trans x.base =
      (x.splitTo h (fun _ => 0) 0 (fun _ => .zero) (by simp)).trans
        (Bundle.Iso.tensor fun i => (F i).evalZero) :=
  Bundle.Iso.ext (LexMod.XP.evalZero_base x.over h)

end XP

namespace XP₂
variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ : BLex (widthChart E s₁) C} {F₂ : BLex (widthChart E s₂) C}
  {G : BLex (widthChart E t) C}

variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)

theorem evalZero_base :
    G.evalZero.trans x.base =
      (x.splitTo h 0 0 0 .zero .zero (by simp)).trans
        (F₁.evalZero.tens F₂.evalZero) :=
  Bundle.Iso.ext (LexMod.XP₂.evalZero_base x.over h)

end XP₂

end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex
open AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

variable [stage.GradeAPI]

namespace XP

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F F' : ∀ i, BLex (widthChart E (s i)) C}
  {G G' : BLex (widthChart E t) C}
variable (x : IsBox F G)
variable (h : FParts s t) (W : ι → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)

theorem congr_splitTo (e : ∀ i, (F i).Iso (F' i)) (d : G.Iso G') :
    (x.congr e d).splitTo h W V hW hv =
      (d.eval V).symm.trans ((x.splitTo h W V hW hv).trans (Bundle.Iso.tensor fun i => (e i).eval (W i))) :=
  Bundle.Iso.ext (LexMod.XP.congr_splitTo x.over h W V hW hv (fun i => (e i).over) d.over)

theorem congr_split (e : ∀ i, (F i).Iso (F' i)) (d : G.Iso G') :
    (x.congr e d).split h W hW =
      (d.eval _).symm.trans ((x.split h W hW).trans (Bundle.Iso.tensor fun i => (e i).eval (W i))) :=
  x.congr_splitTo ..

theorem splitTo_eq_split [EncodeAPI] :
    x.splitTo h W V hW hv = (G.evalCongr (congrArg _ hv)).trans (x.split h W hW) :=
  Bundle.Iso.ext (LexMod.XP.splitTo_eq_split x.over h W V hW hv)

end XP

namespace XP₂

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ F₁' : BLex (widthChart E s₁) C} {F₂ F₂' : BLex (widthChart E s₂) C}
  {G G' : BLex (widthChart E t) C}
variable (x : IsBox₂ F₁ F₂ G)
variable (h : FParts₂ s₁ s₂ t) (W₁ : Width) (W₂ : Width) (V : Width)
  (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂)

theorem congr_splitTo (e₁ : F₁.Iso F₁') (e₂ : F₂.Iso F₂') (d : G.Iso G') :
    (x.congr e₁ e₂ d).splitTo h W₁ W₂ V hW₁ hW₂ hv =
      (d.eval V).symm.trans ((x.splitTo h W₁ W₂ V hW₁ hW₂ hv).trans ((e₁.eval W₁).tens (e₂.eval W₂))) :=
  Bundle.Iso.ext (LexMod.XP₂.congr_splitTo x.over h W₁ W₂ V hW₁ hW₂ hv e₁.over e₂.over d.over)

theorem congr_split (e₁ : F₁.Iso F₁') (e₂ : F₂.Iso F₂') (d : G.Iso G') :
    (x.congr e₁ e₂ d).split h W₁ W₂ hW₁ hW₂ =
      (d.eval _).symm.trans ((x.split h W₁ W₂ hW₁ hW₂).trans ((e₁.eval W₁).tens (e₂.eval W₂))) :=
  x.congr_splitTo ..

theorem splitTo_eq_split [EncodeAPI] :
    x.splitTo h W₁ W₂ V hW₁ hW₂ hv = (G.evalCongr (congrArg _ hv)).trans (x.split h W₁ W₂ hW₁ hW₂) :=
  Bundle.Iso.ext (LexMod.XP₂.splitTo_eq_split x.over h W₁ W₂ V hW₁ hW₂ hv)

end XP₂

namespace XP

section Bool

variable {s : Bool → Scope} {t : Scope}
variable {F F' : ∀ i, BLex (widthChart E (s i)) C}
  {G G' : BLex (widthChart E t) C}
variable (x : IsBox F G)
variable (h : FParts s t) (W : Bool → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)

theorem bool_splitTo :
    x.bool.splitTo (FParts₂.bool_iff.mp h) (W false) (W true) V (hW _) (hW _) (pair_sum hv) =
      (x.splitTo h W V hW hv).trans (Bundle.tensorBool fun i => (F i).eval (W i)) :=
  Bundle.Iso.ext (LexMod.XP.bool_splitTo x.over h W V hW hv)

variable (F)

/-- From binary to Bool (for any given Bool-indexed data). -/
abbrev boxOfBool (y : IsBox₂ (F false) (F true) G) : IsBox F G :=
  ofBool _ F G y

theorem ofBool_splitTo (y : IsBox₂ (F false) (F true) G) :
    (boxOfBool F y).splitTo h W V hW hv =
      (y.splitTo (FParts₂.bool_iff.mp h) (W false) (W true) V (hW _) (hW _) (pair_sum hv)).trans
        (Bundle.tensorBool fun i => (F i).eval (W i)).symm :=
  Bundle.Iso.ext (LexMod.XP.ofBool_splitTo (fun i => (F i).over) h W V hW hv y.over)

end Bool

end XP

omit [stage.GradeAPI] in
/-- Bool-indexed witness from binary, using `Bool.rec`. For
already chosen Bool-indexed data, use `XP.boxOfBool`. -/
abbrev XP₂.toBoxBool {s₁ s₂ t : Scope}
    {F₁ : BLex (widthChart E s₁) C} {F₂ : BLex (widthChart E s₂) C}
    {G : BLex (widthChart E t) C} (x : IsBox₂ F₁ F₂ G) :
    IsBox (s := Bool.rec s₁ s₂) (Bool.rec F₁ F₂) G :=
  XP.boxOfBool _ x

namespace XP

section Reindex

variable {ι κ : Type} {s : ι → Scope} {t : Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) C}
  {G : BLex (widthChart E t) C}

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
      (x.splitTo h W V hW hv).trans (Bundle.tensorEquiv e fun i => (F i).eval (W i)).symm :=
  Bundle.Iso.ext (LexMod.XP.reindex_splitTo x.over h W V hW hv e)

variable (F)

theorem unreindex_splitTo (y : IsBox (fun j => F (e j)) G) :
    (boxUnreindex F e y).splitTo h W V hW hv =
      (y.splitTo (h.reindex e) (fun j => W (e j)) V (fun j => hW (e j))
        (hv.trans (e.sum_comp W).symm)).trans
        (Bundle.tensorEquiv e fun i => (F i).eval (W i)) :=
  Bundle.Iso.ext (LexMod.XP.unreindex_splitTo (fun i => (F i).over) h W V hW hv e y.over)

end Reindex

section One

variable {ι : Type} [Unique ι] {s : ι → Scope}
variable (F : ∀ i, BLex (widthChart E (s i)) C)

abbrev boxOne : IsBox F (F default) :=
  one F _ (boxProj_self _ _)

omit [stage.GradeAPI] in
variable {F} in
theorem isMap_boxOne {F' : ∀ i, BLex (widthChart E (s i)) C}
    (f : ∀ i, (F i).Hom (F' i)) :
    (boxOne F).IsMap (boxOne F') f (f default) :=
  isMap_one _ _ f

variable [Fintype ι] (W : ι → Width) (hW : ∀ i, GoodWidthIn (s i) (W i))

theorem boxOne_splitTo :
    (boxOne F).splitTo (.of_subsingleton s default) W (W default) hW (Fintype.sum_unique W).symm =
      (Bundle.tensorOne fun i => (F i).eval (W i)).symm :=
  Bundle.Iso.ext (LexMod.XP.boxOne_splitTo (fun i => (F i).over) W hW)

end One

section Empty

variable {ι : Type} [IsEmpty ι] {s : ι → Scope} {t : Scope}
variable (F : ∀ i, BLex (widthChart E (s i)) C)
variable (G : BLex (widthChart E t) C) (e : G.base ≅ᵦ C.unit)

abbrev boxEmpty : IsBox F G :=
  empty _ F G e

variable [Fintype ι] (h : FParts s t)

theorem boxEmpty_splitTo [EncodeAPI] (W : ι → Width) :
    (boxEmpty F G e).splitTo h W 0 (fun i => isEmptyElim i) (by simp) =
      G.evalZero.trans (e.trans (Bundle.tensorEmpty fun i => (F i).eval (W i)).symm) :=
  Bundle.Iso.ext (LexMod.XP.boxEmpty_splitTo (fun i => (F i).over) G.over e.obj h W)

end Empty

end XP

end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex
open AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

namespace XP

variable {ι : Type} {κ : ι → Type} {s : Sigma κ → Scope} {r : ι → Scope} {t : Scope}
variable {G G' : ∀ i, BLex (widthChart E (r i)) C}
variable {H H' : BLex (widthChart E t) C}

section

variable [Finite ι] [∀ i, Finite (κ i)]
variable (x : IsBox G H) (F : ∀ z, BLex (widthChart E (s z)) C)
variable (y : ∀ i, IsBox (fun j => F ⟨i,j⟩) (G i))
variable (p : ∀ i, FParts (fun j => s ⟨i,j⟩) (r i))

abbrev flattenBox : IsBox F H :=
  x.flatten _ F y (fun i j => (boxProj_comp E t ((p i).sub j)).symm)

variable {x F y}
variable {x' : IsBox G' H'} {F' : ∀ z, BLex (widthChart E (s z)) C}
variable {y' : ∀ i, IsBox (fun j => F' ⟨i,j⟩) (G' i)}

theorem IsMap.flattenBox {g : ∀ i, (G i).Hom (G' i)} {k : H.Hom H'} (hk : x.IsMap x' g k)
    (f : ∀ z, (F z).Hom (F' z))
    (hg : ∀ i, (y i).IsMap (y' i) (fun j => f ⟨i,j⟩) (g i)) :
    (x.flattenBox F y p).IsMap (x'.flattenBox F' y' p) f k :=
  hk.flatten _ _ f hg

end

variable [Fintype ι] [∀ i, Fintype (κ i)]
variable (x : IsBox G H) (F : ∀ z, BLex (widthChart E (s z)) C)
variable (y : ∀ i, IsBox (fun j => F ⟨i,j⟩) (G i))
variable (h : FParts r t)
variable (p : ∀ i, FParts (fun j => s ⟨i,j⟩) (r i))

variable (U : Sigma κ → Width) (V : ι → Width) (W : Width)
variable (hU : ∀ z, GoodWidthIn (s z) (U z))
variable (hv : ∀ i, V i = ∑ j, U ⟨i,j⟩) (hw : W = ∑ i, V i)

variable [stage.GradeAPI]

theorem flattenBox_splitTo :
    (x.flattenBox F y p).splitTo (h.flatten p) U W hU (flatten_sum hv hw) =
      (x.splitTo h V W (flatten_valid p hU hv) hw).trans
        ((Bundle.Iso.tensor fun i =>
          (y i).splitTo (p i) (fun j => U ⟨i,j⟩) (V i) (fun j => hU ⟨i,j⟩) (hv i)).trans
          (Bundle.tensorSigma fun z => (F z).eval (U z)).symm) :=
  Bundle.Iso.ext (LexMod.XP.flattenBox_splitTo x.over (fun i => (F i).over) (fun i => (y i).over) h p U V W hU hv hw)

end XP
end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD

namespace BLex.XP₂
open AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

variable {r₁ r₂ t : Scope}
variable {G₁ G₁' : BLex (widthChart E r₁) C}
  {G₂ G₂' : BLex (widthChart E r₂) C}
  {H H' : BLex (widthChart E t) C}
variable (x : IsBox₂ G₁ G₂ H) {x' : IsBox₂ G₁' G₂' H'}

variable {ι κ : Type}

theorem swap_splitTo [stage.GradeAPI]
    (h : FParts₂ r₁ r₂ t) (U V W : Width)
    (hU : GoodWidthIn r₁ U) (hV : GoodWidthIn r₂ V) (hw : W = U + V) :
    x.swap.splitTo h.swap V U W hV hU (hw.trans (add_comm _ _)) =
      (x.splitTo h U V W hU hV hw).trans (Bundle.braid _ _) :=
  Bundle.Iso.ext (LexMod.XP₂.swap_splitTo x.over h U V W hU hV hw)

variable [Finite ι] [Finite κ]

section Combine

variable {s : ι ⊕ κ → Scope}
variable (F : ∀ k, BLex (widthChart E (s k)) C)
  {F' : ∀ k, BLex (widthChart E (s k)) C}
variable (y : IsBox (fun i => F (.inl i)) G₁) (z : IsBox (fun j => F (.inr j)) G₂)
  {y' : IsBox (fun i => F' (.inl i)) G₁'} {z' : IsBox (fun j => F' (.inr j)) G₂'}
variable (p : FParts (fun i => s (.inl i)) r₁) (q : FParts (fun j => s (.inr j)) r₂)

/-- Combine two boxes. -/
abbrev combineBox : IsBox F H :=
  x.combine _ F y z (fun i => (boxProj_comp E t (p.sub i)).symm) (fun j => (boxProj_comp E t (q.sub j)).symm)

variable {F x y z} in
theorem IsMap.combineBox {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'} {l : H.Hom H'}
    (hx : x.IsMap x' g₁ g₂ l) (f : ∀ k, (F k).Hom (F' k))
    (hy : y.IsMap y' (fun i => f (.inl i)) g₁)
    (hz : z.IsMap z' (fun j => f (.inr j)) g₂) :
    (x.combineBox F y z p q).IsMap (x'.combineBox F' y' z' p q) f l :=
  hx.combine _ _ _ f hy hz

variable [Fintype ι] [Fintype κ]

variable (h : FParts₂ r₁ r₂ t) (U : ι ⊕ κ → Width) (V₁ V₂ W : Width)
variable (hU : ∀ k, GoodWidthIn (s k) (U k)) (hV₁ : GoodWidthIn r₁ V₁) (hV₂ : GoodWidthIn r₂ V₂)
variable (hv₁ : V₁ = ∑ i, U (.inl i)) (hv₂ : V₂ = ∑ j, U (.inr j)) (hw : W = V₁ + V₂)

theorem combineBox_splitTo [stage.GradeAPI] :
    (x.combineBox F y z p q).splitTo (h.combine p q) U W hU (combine_sum hv₁ hv₂ hw) =
      (x.splitTo h V₁ V₂ W hV₁ hV₂ hw).trans
        (((y.splitTo p (fun i => U (.inl i)) V₁ (fun _ => hU _) hv₁).tens
          (z.splitTo q (fun j => U (.inr j)) V₂ (fun _ => hU _) hv₂)).trans
          (Bundle.tensorSum fun k => (F k).eval (U k)).symm) :=
  Bundle.Iso.ext (LexMod.XP₂.combineBox_splitTo x.over (fun k => (F k).over) y.over z.over p q h U V₁ V₂ W hU hV₁ hV₂ hv₁ hv₂ hw)

end Combine

section Fuse

variable {η : Type} [Finite η] {s : η → Scope}
variable (e : (ι ⊕ κ) ≃ η)
variable (F : ∀ k, BLex (widthChart E (s k)) C)
  {F' : ∀ k, BLex (widthChart E (s k)) C}
variable (y : IsBox (fun i => F (e (.inl i))) G₁) (z : IsBox (fun j => F (e (.inr j))) G₂)
  {y' : IsBox (fun i => F' (e (.inl i))) G₁'} {z' : IsBox (fun j => F' (e (.inr j))) G₂'}
variable (p : FParts (fun i => s (e (.inl i))) r₁) (q : FParts (fun j => s (e (.inr j))) r₂)

/-- Combine two boxes along an equivalence. -/
abbrev fuse : IsBox F H :=
  XP.boxUnreindex F e (x.combineBox (fun k => F (e k)) y z p q)

variable {F x y z} in
theorem IsMap.fuse {g₁ : G₁.Hom G₁'} {g₂ : G₂.Hom G₂'} {l : H.Hom H'}
    (hx : x.IsMap x' g₁ g₂ l) (f : ∀ k, (F k).Hom (F' k))
    (hy : y.IsMap y' (fun i => f (e (.inl i))) g₁)
    (hz : z.IsMap z' (fun j => f (e (.inr j))) g₂) :
    (x.fuse e F y z p q).IsMap (x'.fuse e F' y' z' p q) f l :=
  (XP.isMap_unreindex e f l _ _).mpr (hx.combineBox p q _ hy hz)

theorem fuse_base :
    (x.fuse e F y z p q).base =
      x.base.trans ((y.base.tens z.base).trans
        ((Bundle.tensorSum fun k => (F (e k)).base).symm.trans (Bundle.tensorEquiv e fun k => (F k).base))) :=
  Bundle.Iso.ext (LexMod.XP₂.fuse_base x.over e (fun k => (F k).over) y.over z.over p q)

variable [Fintype ι] [Fintype κ] [Fintype η]

variable (h : FParts₂ r₁ r₂ t) (U : η → Width) (V₁ V₂ W : Width)
variable (hU : ∀ k, GoodWidthIn (s k) (U k)) (hV₁ : GoodWidthIn r₁ V₁) (hV₂ : GoodWidthIn r₂ V₂)
variable (hv₁ : V₁ = ∑ i, U (e (.inl i))) (hv₂ : V₂ = ∑ j, U (e (.inr j))) (hw : W = V₁ + V₂)

theorem fuse_splitTo [stage.GradeAPI] :
    (x.fuse e F y z p q).splitTo (h.fuse e p q) U W hU (fuse_sum e hv₁ hv₂ hw) =
      (x.splitTo h V₁ V₂ W hV₁ hV₂ hw).trans
        (((y.splitTo p (fun i => U (e (.inl i))) V₁ (fun _ => hU _) hv₁).tens
          (z.splitTo q (fun j => U (e (.inr j))) V₂ (fun _ => hU _) hv₂)).trans
          ((Bundle.tensorSum fun k => (F (e k)).eval (U (e k))).symm.trans
            (Bundle.tensorEquiv e fun k => (F k).eval (U k)))) :=
  Bundle.Iso.ext (LexMod.XP₂.fuse_splitTo x.over e (fun k => (F k).over) y.over z.over p q h U V₁ V₂ W hU hV₁ hV₂ hv₁ hv₂ hw)

end Fuse

end BLex.XP₂
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.BLex
open AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

namespace XP₂

variable [stage.GradeAPI]
variable {r s t : Scope} {F : BLex (widthChart E r) C}
  {G : BLex (widthChart E s) C} {H : BLex (widthChart E t) C}
variable (x : IsBox₂ F G H)
variable (A B : C.Bundle)
variable (h : FParts₂ r s t) (U V W : Width)
  (hU : GoodWidthIn r U) (hV : GoodWidthIn s V) (hw : W = U + V)

theorem tensLeft_splitTo :
    (x.tensLeft A B).splitTo h U V W hU hV hw =
      ((Bundle.Iso.refl (A ⊗ᵦ B)).tens (x.splitTo h U V W hU hV hw)).trans
        (Bundle.interchange A B (F.eval U) (G.eval V)) :=
  x.tensLeft_via A B _ _ _ _

theorem tensLeft_split :
    (x.tensLeft A B).split h U V hU hV =
      ((Bundle.Iso.refl (A ⊗ᵦ B)).tens (x.split h U V hU hV)).trans
        (Bundle.interchange A B (F.eval U) (G.eval V)) :=
  x.tensLeft_via A B _ _ _ _

theorem tensRight_splitTo :
    (x.tensRight A B).splitTo h U V W hU hV hw =
      ((x.splitTo h U V W hU hV hw).tens (Bundle.Iso.refl (A ⊗ᵦ B))).trans
        (Bundle.interchange (F.eval U) (G.eval V) A B) :=
  x.tensRight_via A B _ _ _ _

theorem tensRight_split :
    (x.tensRight A B).split h U V hU hV =
      ((x.split h U V hU hV).tens (Bundle.Iso.refl (A ⊗ᵦ B))).trans
        (Bundle.interchange (F.eval U) (G.eval V) A B) :=
  x.tensRight_via A B _ _ _ _

theorem tensLeft₁_splitTo :
    (x.tensLeft₁ A).splitTo h U V W hU hV hw =
      ((Bundle.Iso.refl A).tens (x.splitTo h U V W hU hV hw)).trans
        (Bundle.assoc A (F.eval U) (G.eval V)).symm :=
  x.tensLeft₁_via A _ _ _ _

theorem tensLeft₁_split :
    (x.tensLeft₁ A).split h U V hU hV =
      ((Bundle.Iso.refl A).tens (x.split h U V hU hV)).trans
        (Bundle.assoc A (F.eval U) (G.eval V)).symm :=
  x.tensLeft₁_via A _ _ _ _

theorem tensRight₂_splitTo :
    (x.tensRight₂ B).splitTo h U V W hU hV hw =
      ((x.splitTo h U V W hU hV hw).tens (Bundle.Iso.refl B)).trans
        (Bundle.assoc (F.eval U) (G.eval V) B) :=
  x.tensRight₂_via B _ _ _ _

theorem tensRight₂_split :
    (x.tensRight₂ B).split h U V hU hV =
      ((x.split h U V hU hV).tens (Bundle.Iso.refl B)).trans
        (Bundle.assoc (F.eval U) (G.eval V) B) :=
  x.tensRight₂_via B _ _ _ _

theorem tensLeft₂_splitTo :
    (x.tensLeft₂ B).splitTo h U V W hU hV hw =
      ((Bundle.Iso.refl B).tens (x.splitTo h U V W hU hV hw)).trans
        (Bundle.exchangeLeft B (F.eval U) (G.eval V)) :=
  x.tensLeft₂_via B _ _ _ _

theorem tensLeft₂_split :
    (x.tensLeft₂ B).split h U V hU hV =
      ((Bundle.Iso.refl B).tens (x.split h U V hU hV)).trans
        (Bundle.exchangeLeft B (F.eval U) (G.eval V)) :=
  x.tensLeft₂_via B _ _ _ _

theorem tensRight₁_splitTo :
    (x.tensRight₁ A).splitTo h U V W hU hV hw =
      ((x.splitTo h U V W hU hV hw).tens (Bundle.Iso.refl A)).trans
        (Bundle.exchangeRight (F.eval U) (G.eval V) A) :=
  x.tensRight₁_via A _ _ _ _

theorem tensRight₁_split :
    (x.tensRight₁ A).split h U V hU hV =
      ((x.split h U V hU hV).tens (Bundle.Iso.refl A)).trans
        (Bundle.exchangeRight (F.eval U) (G.eval V) A) :=
  x.tensRight₁_via A _ _ _ _

end XP₂

end OAI.NumberTheory.BSD.BLex
