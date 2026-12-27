module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark

/-!
# Lie quotient of a marked coefficient

The horizontal J is unchanged integrally upon adjoining marks,
by splitting of designated sequences.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Common

variable {C : Context} (P : Pool C)
    {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

private theorem designated :
    Coeff.Designated M.ι M.π :=
  ⟨⟨M.splitting⟩, .inl (Coeff.DRWeights.trivial _),
   .inl ⟨Y.cof_low, M.cof_low, Coeff.isLow_triv _⟩⟩

theorem isIso_jmap_ι :
    IsIso (P.jmap Y.primary M.primary M.ι.geo) :=
  isIso_mapJ (⟨M.ι⟩ : Y.primary ⟶ M.primary)
    (⟨M.π⟩ : M.primary ⟶ Primary.triv a) P
    (designated M) (Coeff.DRWeights.trivial _)

/-- Canonical iso onto the Lie quotient with marks. -/
def jι : P.J Y.primary ≅ P.J M.primary :=
  letI := P.isIso_jmap_ι M
  asIso (P.jmap Y.primary M.primary M.ι.geo)

theorem jι_hom : (P.jι M).hom = P.jmap Y.primary M.primary M.ι.geo := rfl

variable (C)

theorem shows_jι_hom :
    Shows C (fun P => (P.jι M).hom) :=
  shows_jmap ..

theorem shows_jι_inv :
    Shows C (fun P => (P.jι M).inv) := by
  let d := desplitFamily C (⟨M.ι⟩ : Y.primary ⟶ M.primary)
    (⟨M.π⟩ : M.primary ⟶ Primary.triv a) (designated M)
  refine d.shows_rJ.congr fun P => ?_
  rw [← cancel_epi (P.jι M).hom, Iso.hom_inv_id]
  exact (d.split P).splJ.i_r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
