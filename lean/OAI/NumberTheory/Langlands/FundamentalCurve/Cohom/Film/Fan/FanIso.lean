module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Fan
public import OAI.NumberTheory.Langlands.AF.Frame

/-!
# Transport for complexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Fan

open CategoryTheory.Langlands

open Page Lens

variable {C D : Ac}
    (F : AF C D) (X : Q.cat C) (Y : Q.cat D)
    (e : ∀ r, IsoA (F (Q.eval r X)) (Q.eval r Y))
    (h : ∀ b, F.map (Q.arrow b X) ≫ₐ (e both).hom = (e (side b)).hom ≫ₐ Q.arrow b Y)
include h

def iso : IsoA (Arrow.map F (tot C X)) (tot D Y) :=
  shape.iso (fun
    | false => F.bipFrame (e left) (e right)
    | true => e both)
    (fun _ => by
      symm
      have i b : F.atMor (e (side b)) (e both) (Q.arrow b X) = Q.arrow b Y :=
        (F.atMor_eq_iff _ _).mpr (h b)
      apply (F.atMor_eq_iff (F.bipFrame ..) (e both)).mp
      change F.atMor _ _ (bip.desc _ (-_)) = _
      erw [F.atMor_desc,F.atMor_neg]
      erw [i false,i true]
      rfl)

theorem via_iso :
    ((scope X).map F).Via (scope Y) (iso F X Y e h).hom (fun r => (e r).hom)
  | left => F.bipFrame_fst ..
  | right => F.bipFrame_snd ..
  | both => by
    change (e both).hom ≫ₐ aid _ = F.map (aid _) ≫ₐ _
    simp
end Fan
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
