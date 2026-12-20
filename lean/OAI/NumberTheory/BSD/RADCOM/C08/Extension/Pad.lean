module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.PadSupply
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here]
variable {F : W.Strong V} {L : Joint U V D} {G : QGroup}

structure Pads (Φ : CoreAction W G) (P : Pack F L) : Prop where
  nl : P.NL
  term_rank : ∀ᶠ i in U, W.r (P.n i) = 1
  rank : D.r P.tgt = 1
  at_shift (c : ι → ℝ) (nn : ∀ i, 0 ≤ c i) :
    ∃ B p, Seed.Shows p Φ c P B ∧ ∀ z, D.Neutral (B z)

end

class PadTheory : Prop where
  exists_pads [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    (F : W.Strong V) (L : Joint U V D)
    {G : QGroup} (Φ : CoreAction W G) [Φ.Optimal] (supply : Φ.PadSupply) :
    ∃ P : Pack F L, Pads Φ P

end OAI.NumberTheory.BSD.RADCOM.Diag
