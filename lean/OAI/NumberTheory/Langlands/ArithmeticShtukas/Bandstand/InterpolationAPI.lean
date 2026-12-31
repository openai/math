module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Pulse Compression

class InterpolationAPI : Prop where
  interpolate
    [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
    {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]
    [HasPicard T.K] [LevelPolicy T.K] [Picard T.K] [Absorption T.K] [ScopeAPI T] [Hushing T]
    {F : Type} [Field F] [NumberField F]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {f : Festival B P R} (hf : f.Headliner)
    {g : Config F} [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {κ : Type} [Fintype κ] {D : BandData g.setup.Main κ J g.split}
    {M : Lab finiteKit} {z : Msg g.setup.Main Unit M} {w : PosReal}
    (u : Daybook T f g S D z w) :
    u.Interpolates

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
