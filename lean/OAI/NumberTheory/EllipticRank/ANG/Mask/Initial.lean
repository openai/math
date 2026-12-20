module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Land
public import OAI.NumberTheory.EllipticRank.ANG.Mask.Pool
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Cell

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

theorem initial [WAPI] [PrismAPI] (h : t.House) (A : t.Item) : A.Initial := by
  apply pool h.estate.traffic
  intro p
  let T : Huge.Target t.toDial (site p) := Huge.targetCell _ (t.goodNode _ _)
  let F : Flight t := ⟨_, site p, ⟨_,_,T.eq⟩, t.site_lower _ _, T.good⟩
  exact F.land h A

end Mask
end OAI.NumberTheory.EllipticRank.ANG
