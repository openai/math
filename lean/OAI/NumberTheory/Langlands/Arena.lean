module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Clearing
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Fold
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants

public section

noncomputable section
/-! Buyer API. Recovery is needed at cofinal levels, not necessarily
all levels. The level for the output may be arbitrary.
-/
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

@[expose] section
open ArithmeticShtukas.SSP

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}}
  {D : ChartBook Ω} {S : WireSys K} {k : PackOn D K}

@[instance_reducible] def position (d : RankDress S k) : Case K d.m.cat Ω :=
  ⟨d.m.wire,d.console.w⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open LatticeModifications.Couture ArithmeticIntersections FundamentalCurve

@[expose] section

section
variable [Reamp.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D B.R.N.op}
  {J : Type} [Finite J] {L : T.Lock}

def air (level : RankDress (L.prod J).op k)
    (spot : RankDress T.unary.op k) (fold : Hall.Fold T J)
    (z : J → T.Z) : level.position.sys.Spec spot.position.sys :=
  level.full.liftSpec spot.amp (fold.fly L z).op

end

class ArenaAPI : Prop where
  moves [Serre.Available.{0}] [Reamp.{0}] {B : Base} [B.R.NeutralTensor]
    [B.Valid] {T : Tower B} [T.Valid] [T.ProductLaws]
    {κ : Type} {D : ChartBook (Slots.store κ)} {k : PackOn D B.R.N.op}
    {J : Type} [Finite J] {L : T.Lock}
    (world : RankDress (T.prod J).op k) (spot : RankDress T.unary.op k)
    (level : RankDress (L.prod J).op k) (fold : Hall.Fold T J)
    {I : Type} (U : UFrame I) (z : I → J → T.Z) (esc : T.Escapes z U.f) :
    Chart.Moves U (fun i => air level spot fold (z i))
  offers [Serre.Available.{0}] [Reamp.{0}] {B : Base} [B.R.NeutralTensor]
    [B.Valid] {T : Tower B} [T.Valid] [T.ProductLaws]
    {κ : Type} {D : ChartBook (Slots.store κ)} {k : PackOn D B.R.N.op}
    {J : Type} [Finite J] {L : T.Lock}
    (world : RankDress (T.prod J).op k) (spot : RankDress T.unary.op k)
    (level : RankDress (L.prod J).op k) (fold : Hall.Fold T J)
    {E : RaceFrames} [E.fieldF.CI]
    (z : E.Field → J → T.Z)
    (esc : ∀ p, T.Escapes (fun i => z ⟨p,i⟩) E.cupF.f)
    {Λ : Type} [Finite Λ] {r : Race Λ E spot.console.w} (src : r.Source)
    (recov : ∀ l : LieQuotient T.K, ∃ (L : T.Lock) (d : RankDress (L.prod J).op k),
      L.H ≤ l.kernel ∧ r.Recovery (fun i => air d spot fold (z i)))
    {core} (bank : (Slots.store κ).Bank core) :
    r.Offers (fun i => air level spot fold (z i)) core

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
