module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element.ElementLanguage

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RegularModel.Language.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Algebra.Category.Grp.Limits

/-!
# Building the elements

The language of Parts satisfies the regular doctrine axioms on reduced abelian sheaves.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Probe.Element.Existence

variable {P : Probe}

private theorem base {X Y Z W : P.RAb} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (pb : IsPullback p q f g)
    (S : X.Part) (T : Y.Part) (h : S.image f ≤ T.image g) :
    S ≤ (S.preimage p ⊓ T.preimage q).image p := by
  intro U x hx
  have m := h (RAb.Part.mem_image f hx)
  rw [RAb.Part.image_apply] at m ⊢
  refine m.mono ?_
  rintro V a ⟨y,hy,e⟩
  rw [f.natural] at e
  have pb' := (Types.isPullback_iff ..).mp (pb.map (RAb.eval V ⋙ forget _))
  obtain ⟨w,r,s⟩ := pb'.2.2 (X.res a x) y e.symm
  change p w = _ at r
  change q w = _ at s
  exact ⟨w, ⟨show S (p w) from r.symm ▸ S.res a hx, show T (q w) from s.symm ▸ hy⟩,r⟩

local instance : (language P).Law where
  refl _ := fun _ _ h => h
  trans h g := fun _ _ x => g (h x)
  top _ := fun _ _ _ => trivial
  meet _ _ _ := le_inf_iff
  adj _ _ _ := RAb.Part.image_le_iff_le_preimage
  id _ := rfl
  comp _ _ _ := rfl
  zero _ T := RAb.Part.image_le_iff_le_preimage.mpr fun _ _ _ => RAb.Part.zero T
  base := base

public theorem exists_model (P : Probe) : Nonempty (language P).Model :=
  (language P).exists_model

end BSD.Probe.Element.Existence

end OAI.NumberTheory.BirchSwinnertonDyer
