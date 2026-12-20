module

public import OAI.NumberTheory.BSD.C06.XP.BoxFlatten
public import OAI.NumberTheory.BSD.C06.XP.BoxBasic
public import OAI.NumberTheory.BSD.C06.XP.BinaryOps

/-!
# Binary box operations: swap, combine, fuse

In a combination, each side corresponds to a family over ι resp. κ,
and the combined box uses arity `ι ⊕ κ`. Fuse generalizes this to
any arity with an equivalence from `ι ⊕ κ`.

-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD

section

variable {α ι κ η : Type*} {t : Finset α}

theorem FParts.unreindex {s : ι → Finset α} (e : κ ≃ ι)
    (h : FParts (fun i => s (e i)) t) : FParts s t := by
  simpa using h.reindex e.symm

variable [DecidableEq α] {r₁ r₂ : Finset α}

theorem FParts₂.combine {s : ι ⊕ κ → Finset α} (h : FParts₂ r₁ r₂ t)
    (p : FParts (fun i => s (.inl i)) r₁)
    (q : FParts (fun j => s (.inr j)) r₂) :
    FParts s t := by
  rw [show s = Sum.elim (fun i => s (.inl i)) (fun j => s (.inr j)) from funext (by rintro (_|_) <;> rfl)]
  exact h.sumElim p q

theorem FParts₂.fuse {s : η → Finset α} (h : FParts₂ r₁ r₂ t) (e : (ι ⊕ κ) ≃ η)
    (p : FParts (fun i => s (e (.inl i))) r₁)
    (q : FParts (fun j => s (e (.inr j))) r₂) :
    FParts s t :=
  FParts.unreindex e (h.combine p q)

end

namespace LexMod.XP₂
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

variable {r₁ r₂ t : Scope}
variable {G₁ G₁' : LexMod (widthChart E r₁) C}
  {G₂ G₂' : LexMod (widthChart E r₂) C}
  {H H' : LexMod (widthChart E t) C}
variable (x : IsBox₂ G₁ G₂ H) {x' : IsBox₂ G₁' G₂' H'}

variable {ι κ : Type}

theorem swap_splitTo [stage.GradeAPI]
    (h : FParts₂ r₁ r₂ t) (U V W : Width)
    (hU : GoodWidthIn r₁ U) (hV : GoodWidthIn r₂ V) (hw : W = U + V) :
    x.swap.splitTo h.swap V U W hV hU (hw.trans (add_comm _ _)) =
      (x.splitTo h U V W hU hV hw).trans (Obj.braid _ _) := by
  rw [splitTo, swap_via, ← x.splitTo_eq_via h U V W hU hV hw]
  exact (splitFrame ..).iso_isPerm.trans (VB.tensorCommPerm ..).iso_isPerm

variable [Finite ι] [Finite κ]

section Combine

variable {s : ι ⊕ κ → Scope}
variable (F : ∀ k, LexMod (widthChart E (s k)) C)
  {F' : ∀ k, LexMod (widthChart E (s k)) C}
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

omit [Finite ι] [Finite κ] in
variable {U V₁ V₂ W} in
include hv₁ hv₂ hw in
theorem combine_sum : W = ∑ k, U k := by rw [hw, hv₁, hv₂, Fintype.sum_sum_type]

theorem combineBox_splitTo [stage.GradeAPI] :
    (x.combineBox F y z p q).splitTo (h.combine p q) U W hU (combine_sum hv₁ hv₂ hw) =
      (x.splitTo h V₁ V₂ W hV₁ hV₂ hw).trans
        (((y.splitTo p (fun i => U (.inl i)) V₁ (fun _ => hU _) hv₁).tens
          (z.splitTo q (fun j => U (.inr j)) V₂ (fun _ => hU _) hv₂)).trans
          (Obj.tensorSum fun k => (F k).eval (U k)).symm) := by
  refine Eq.trans ?_ (x.combine_via (fun k => boxProj E t (s k)) F y z
    (fun i => (boxProj_comp E t (p.sub i)).symm) (fun j => (boxProj_comp E t (q.sub j)).symm)
    (fun k => .ofTag (U k)) (.ofTag V₁) (.ofTag V₂) (.ofTag W)
    (XP.splitFrame E p (fun i => U (.inl i)) V₁ (fun _ => hU _) hv₁).iso
    (XP.splitFrame E q (fun j => U (.inr j)) V₂ (fun _ => hU _) hv₂).iso
    (splitFrame E h V₁ V₂ W hV₁ hV₂ hw).iso)
  exact XP.splitTo_eq_via _ _ _ _ _ _ _
    (((splitFrame ..).iso_isPerm.trans
      (splitIso_isPerm _ _ (XP.splitFrame ..).iso_isPerm (XP.splitFrame ..).iso_isPerm)).trans
        (splitSum_isPerm ..).symm)

end Combine

section Fuse

variable {η : Type} [Finite η] {s : η → Scope}
variable (e : (ι ⊕ κ) ≃ η)
variable (F : ∀ k, LexMod (widthChart E (s k)) C)
  {F' : ∀ k, LexMod (widthChart E (s k)) C}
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
        ((Obj.tensorSum fun k => (F (e k)).base).symm.trans (Obj.tensorEquiv e fun k => (F k).base))) := by
  rw [fuse, XP.boxUnreindex, XP.unreindex_base, combineBox, combine_base]
  rfl

variable [Fintype ι] [Fintype κ] [Fintype η]

variable (h : FParts₂ r₁ r₂ t) (U : η → Width) (V₁ V₂ W : Width)
variable (hU : ∀ k, GoodWidthIn (s k) (U k)) (hV₁ : GoodWidthIn r₁ V₁) (hV₂ : GoodWidthIn r₂ V₂)
variable (hv₁ : V₁ = ∑ i, U (e (.inl i))) (hv₂ : V₂ = ∑ j, U (e (.inr j))) (hw : W = V₁ + V₂)

omit [Finite ι] [Finite κ] [Finite η] in
variable {U V₁ V₂ W} in
include hv₁ hv₂ hw in
theorem fuse_sum : W = ∑ k, U k := by
  rw [← e.sum_comp U]
  exact combine_sum (U := fun k => U (e k)) hv₁ hv₂ hw

theorem fuse_splitTo [stage.GradeAPI] :
    (x.fuse e F y z p q).splitTo (h.fuse e p q) U W hU (fuse_sum e hv₁ hv₂ hw) =
      (x.splitTo h V₁ V₂ W hV₁ hV₂ hw).trans
        (((y.splitTo p (fun i => U (e (.inl i))) V₁ (fun _ => hU _) hv₁).tens
          (z.splitTo q (fun j => U (e (.inr j))) V₂ (fun _ => hU _) hv₂)).trans
          ((Obj.tensorSum fun k => (F (e k)).eval (U (e k))).symm.trans
            (Obj.tensorEquiv e fun k => (F k).eval (U k)))) := by
  rw [fuse, XP.unreindex_splitTo]
  rw [x.combineBox_splitTo (fun k => F (e k)) y z p q h (fun k => U (e k)) V₁ V₂ W (fun k => hU (e k))
    hV₁ hV₂ hv₁ hv₂ hw]
  rfl

end Fuse

end LexMod.XP₂
end OAI.NumberTheory.BSD
