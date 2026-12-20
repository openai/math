module
public import OAI.NumberTheory.EllipticRank.Gate.Curtain

import OAI.NumberTheory.EllipticRank.Inv.Theorem

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum

public theorem fullAudience [WAPI] [PrismAPI] : Audience :=
  audience Inv.Palette.inventory
