module

public import OAI.NumberTheory.BSD.C06.XP.Flatten
public import OAI.NumberTheory.BSD.C06.XP.Split
import OAI.NumberTheory.BSD.AG.Stage.Basic

/-!
# Flattening box witnesses

Width-specialized version of XP.Flatten (Sigma-indexed).
-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

theorem boxProj_comp (E : Geo) (t : Scope) {s r : Scope} (h : s ⊆ r) :
    (boxProj E r s).comp (boxProj E t r) = boxProj E t s :=
  stage.resize_comp_resize (fun _ hm => h (Finset.mem_inter.mp hm).2)

namespace XP

variable {ι : Type} {κ : ι → Type} {s : Sigma κ → Scope} {r : ι → Scope} {t : Scope}
variable {G G' : ∀ i, LexMod (widthChart E (r i)) C}
variable {H H' : LexMod (widthChart E t) C}

section

variable [Finite ι] [∀ i, Finite (κ i)]
variable (x : IsBox G H) (F : ∀ z, LexMod (widthChart E (s z)) C)
variable (y : ∀ i, IsBox (fun j => F ⟨i,j⟩) (G i))
variable (p : ∀ i, FParts (fun j => s ⟨i,j⟩) (r i))

abbrev flattenBox : IsBox F H :=
  x.flatten _ F y (fun i j => (boxProj_comp E t ((p i).sub j)).symm)

variable {x F y}
variable {x' : IsBox G' H'} {F' : ∀ z, LexMod (widthChart E (s z)) C}
variable {y' : ∀ i, IsBox (fun j => F' ⟨i,j⟩) (G' i)}

theorem IsMap.flattenBox {g : ∀ i, (G i).Hom (G' i)} {k : H.Hom H'} (hk : x.IsMap x' g k)
    (f : ∀ z, (F z).Hom (F' z))
    (hg : ∀ i, (y i).IsMap (y' i) (fun j => f ⟨i,j⟩) (g i)) :
    (x.flattenBox F y p).IsMap (x'.flattenBox F' y' p) f k :=
  hk.flatten _ _ f hg

end

variable [Fintype ι] [∀ i, Fintype (κ i)]
variable (x : IsBox G H) (F : ∀ z, LexMod (widthChart E (s z)) C)
variable (y : ∀ i, IsBox (fun j => F ⟨i,j⟩) (G i))
variable (h : FParts r t)
variable (p : ∀ i, FParts (fun j => s ⟨i,j⟩) (r i))

variable (U : Sigma κ → Width) (V : ι → Width) (W : Width)
variable (hU : ∀ z, GoodWidthIn (s z) (U z))
variable (hv : ∀ i, V i = ∑ j, U ⟨i,j⟩) (hw : W = ∑ i, V i)

variable {U V W} in
include hv hw in
theorem flatten_sum : W = ∑ z, U z := by
  rw [Fintype.sum_sigma, ← Finset.sum_congr rfl (fun i _ => hv i), hw]

variable {U V} in
omit [Fintype ι] in
include hU hv p in
theorem flatten_valid (i : ι) : GoodWidthIn (r i) (V i) := by
  rw [hv]
  exact (p i).sumGoodWidthIn (fun j => hU ⟨i,j⟩)

variable [stage.GradeAPI]

theorem flattenBox_splitTo :
    (x.flattenBox F y p).splitTo (h.flatten p) U W hU (flatten_sum hv hw) =
      (x.splitTo h V W (flatten_valid p hU hv) hw).trans
        ((Obj.Iso.tensor fun i =>
          (y i).splitTo (p i) (fun j => U ⟨i,j⟩) (V i) (fun j => hU ⟨i,j⟩) (hv i)).trans
          (Obj.tensorSigma fun z => (F z).eval (U z)).symm) := by
  refine Eq.trans ?_ (x.flatten_via (fun z => boxProj E t (s z)) F y
    (fun i j => (boxProj_comp E t ((p i).sub j)).symm)
    (fun z => .ofTag (U z)) (fun i => .ofTag (V i)) (.ofTag W)
    (fun i => (splitFrame E (p i) (fun j => U ⟨i,j⟩) (V i) (fun j => hU ⟨i,j⟩) (hv i)).iso)
    (splitFrame E h V W (flatten_valid p hU hv) hw).iso)
  exact splitTo_eq_via _ _ _ _ _ _ _
    (((splitFrame ..).iso_isPerm.trans (splitIso_isPerm _ fun i => (splitFrame ..).iso_isPerm)).trans
      (splitSigma_isPerm ..).symm)

end XP
end OAI.NumberTheory.BSD.LexMod
