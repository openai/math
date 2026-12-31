module

public import OAI.NumberTheory.Langlands.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Promenade

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open LatticeModifications.Couture ArithmeticIntersections FundamentalCurve
open scoped Ac

section
variable [Reamp.{0}] {K : Ac.{0}} [Tensor K] {Ω : Store.{0}}
  {D : ChartBook Ω} {k : PackOn D K} {S : WireSys K}
  (d : RankDress S k)

private def suit : Suit k S where
  m := d.m
  w := d.console.w
  scale := d.console.scales
  sound := d.console.sound
  power := {
    amp := d.console.amp
    core := d.console.amp.upstream
    close := d.console.amp.upstream_close
  }
  full := d.console.full
  dance := d.console.dances

private theorem release : Releases (suit d).w := by
  intro I _ X Y f
  obtain ⟨E,u,_,_,h⟩ := d.tight.spread f Ω.bank_top
    (fun i => d.console.w.stored.supports_top _)
  choose k hk using h
  refine ⟨_,d.console.w.A.addIso u,k, fun i => ?_⟩
  erw [hk,Active.openR]
  exact (IsoA.hom_inv_seq _ _).symm

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {L : T.Lock}
  {k' : PackOn D B.R.N.op}

private theorem chart_eq
    (l : RankDress (L.prod J).op k') (s : RankDress T.unary.op k')
    (fold : Hall.Fold T J)
    {I : Type} (z : I → J → T.Z) :
    (fun i => air l s fold (z i)) =
      flight (suit s) fold (suit l) z := rfl

end
open LatticeModifications.Pins Probability.Langlands.Amal

theorem arenaAPI [Retrolaw.LawAPI] [HasWireExtensions.{0}] [Stock.StepLaw]
    [BannerAPI] [GenerationAPI] [BidAPI] : ArenaAPI where
  moves world spot level fold _ U z esc := by
    rw [chart_eq]
    exact (flight_moves (suit world) (suit spot) fold (suit level) esc).1
  offers world spot level fold _ _ z esc _ _ _ src recov _ bank := by
    rw [chart_eq]
    refine promenade (suit world) (suit spot) fold (suit level) z _ esc src
      (fun l => ?_) (release world) (release spot) bank
    obtain ⟨L,d,h,a⟩ := recov l
    rw [chart_eq] at a
    exact ⟨L,suit d,h,a⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
