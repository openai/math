module

public import OAI.NumberTheory.EllipticRank.Ambient.Scenery
public import OAI.NumberTheory.EllipticRank.Ambient.Budget

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA

@[implicit_reducible] def snapshot (s : Hy Scenery) : StageData where
  k := ★(s.toStationField)
  kit := ★(s.kit)
  K0 := ★(s.K0)
  n := ★(s.dial.n)
  bar := ★(s.bar)
  L := ★(s.L)
  primes := ★(s.primes)
  q := ★(s.q)
  fin := by standardize; exact s.finite
  nonempty := by standardize; exact s.nonempty

end OAI.NumberTheory.EllipticRank.Casting
