module
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Defs
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Diagonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs

/-!
# Service: saturating comparison isomorphisms
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

/-- Iso saturation in unrestricted limits over good ultrafilters. -/
public class IsoSatService : Prop where
  sat {ι : Type u} [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    (L : Limit U W V) :
    IsGoodUl U → ∀ {α : Type} (vs : α → V.Place),
    (∀ k, ∃ v, L.Specializes v (vs k)) → V.IsoSat vs

end OAI.NumberTheory.BSD.RADCOM.Coh
