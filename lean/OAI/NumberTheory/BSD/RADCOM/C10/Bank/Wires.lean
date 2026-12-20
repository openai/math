module

public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Prog
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops

/-!
# Shared algebra on slot words

In particular the zipper law. Regard slot-power with varying coefficient
as an endofunctor on the sheet. `unzipLetter` identifies the endofunctor
for a product of slots with the composite of the endofunctors for the two
factors. This identification is compatible with decomposing the slot set
(`peel`). We also record a reduction from `rename` to `peel` for program
terms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

open Arr Finset
attribute [local wt] letter_def

variable {S : Sheet} [S.Tensor]

def unzipLetter (X Y : S.Ob) (C : Type*) [Fintype C] (U : S.Ob) : S.Arr :=
  unzipTen univ (fun _ : C => X) (fun _ => Y) * U.id

section
variable (X Y : S.Ob) (C : Type*) [Fintype C]

@[wt] theorem src_unzipLetter (U : S.Ob) :
    (X.unzipLetter Y C U).src = (X * Y).letter C U := by
  unfold unzipLetter
  wt

@[wt] theorem tgt_unzipLetter (U : S.Ob) :
    (X.unzipLetter Y C U).tgt = X.letter C (Y.letter C U) := by
  unfold unzipLetter
  wt

@[wt] theorem iso_unzipLetter (U : S.Ob) : (X.unzipLetter Y C U).Iso := by
  unfold unzipLetter
  wt

theorem unzipLetter_mul (U V : S.Ob) :
    X.unzipLetter Y C (U*V) = X.unzipLetter Y C U * V.id := by
  rw [unzipLetter, id_mul, ← mul_assoc]; rfl

theorem unzipLetter_withCoeff {U V : S.Ob} {f : S.Arr} (hf : f :ₒ U ⟶ V) :
    X.unzipLetter Y C V ⊚ (X * Y).withCoeff C f =
      X.withCoeff C (Y.withCoeff C f) ⊚ X.unzipLetter Y C U := by
  unfold unzipLetter withCoeff
  rwₒ [← comp_mul_comp, comp_id, id_comp,
    ← mul_assoc _ _ f, ← comp_mul_comp, ← id_mul, id_comp, comp_id]

end

variable {C D E : Type*} [Fintype C] [Fintype D] [Fintype E]

local notation:arg X:arg " ^ₜ " C:arg => univ.ten fun _ : C => X
local notation "z(" X ", " Y ", " C ")" => unzipTen univ (fun _ : C => X) (fun _ => Y)

private theorem unzip_split (X Y : S.Ob) (e : C ⊕ D ≃ E) :
    z(X,Y,C) * z(X,Y,D) ⊚ splitTen (fun _ => X * Y) e =
      interchange (X ^ₜ C) (X ^ₜ D) (Y ^ₜ C) (Y ^ₜ D) ⊚
        splitTen (fun _ => X) e * splitTen (fun _ => Y) e ⊚ z(X,Y,E) := by
  rwₒ [← unzipTen_splitTen, ← comp_assoc, interchange_interchange, id_comp]

theorem unzipLetter_peel (X Y : S.Ob) (e : C ⊕ D ≃ E) (U V : S.Ob) :
    X.unzipLetter Y C U * X.unzipLetter Y D V ⊚ (X * Y).peel e U V =
      X.peel e (Y.letter C U) (Y.letter D V) ⊚ X.withCoeff E (Y.peel e U V) ⊚
        X.unzipLetter Y E (U * V) := by
  -- Naturality of interchanging next to the trailing coefficients.
  have n := interchange_nat_on
    (unzipTen_on univ (fun _ : C => X) (fun _ => Y))
    (unzipTen_on univ (fun _ : D => X) (fun _ => Y))
    (show U.id :ₒ U ⟶ U by wt)
    (show V.id :ₒ V ⟶ V by wt)
  unfold unzipLetter
  rwₒ [peel_eq, ← comp_assoc, ← n, comp_assoc, ← id_mul,
    ← comp_mul_id, unzip_split, comp_mul_id, ← comp_assoc, interchange_three_rows]
  rwₒ [comp_mul_id, mul_assoc (splitTen (fun _ => X) e),
    comp_assoc, ← comp_assoc _ (splitTen (fun _ => X) e * _),
    ← comp_mul_comp, id_comp, ← peel_eq]
  symm
  rwₒ [peel_eq, comp_assoc, ← comp_assoc _ (X.withCoeff E _), withCoeff,
    ← comp_mul_comp, comp_id, id_comp]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

namespace OAI.NumberTheory.BSD.RADCOM.C10.Prog

variable {s : Kit} {Ω : Samples} (g : Prog s Ω)
variable {C D : Type} [Fintype C] [Fintype D] {Y Z : s.N.Ob}

/-- Cast along equality of trailing coefficients. -/
def castCoeff (h : Y = Z) (T : g.Tpl C Y) : g.Tpl C Z :=
  T.cast (congrArg _ h)

def withEmpty (a : C ≃ D) : C ⊕ Empty ≃ D :=
  (Equiv.sumEmpty C Empty).trans a

theorem rename_eq_peel (a : C ≃ D) (T : g.Tpl C Y) :
    g.rename a T = g.castCoeff (mul_one Y) (g.peel (withEmpty a) 1 T) := by
  rw [rename, castCoeff, peel, Term.cast_map, g.Cf.peel_empty_right _ a (fun _ => rfl),
    mul_one, g.Cf.letter_empty (I := Empty), Term.amp_one, Term.map_cast]
  rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Prog
