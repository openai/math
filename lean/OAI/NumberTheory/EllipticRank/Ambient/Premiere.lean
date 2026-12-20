module

public import OAI.NumberTheory.EllipticRank.Ambient.Souvenirs
public import OAI.NumberTheory.EllipticRank.Geo.Goal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq
set_option synthInstance.maxSize 4096

/-- Showpiece with masks and veto. See Delivered. -/
structure Showpiece.Premiere {z : Playhouse} (b : Showpiece z) : Prop
    extends b.Ready where
  souvenirs : ∃ t, b.Signed t
  veto : Geo.Veto (Ej 20) (z.showing .high).env (z.showing .high).stock

end OAI.NumberTheory.EllipticRank.Casting
