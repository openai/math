module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Bureau
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.SunPort
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Exhibit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Eardrum
import OAI.NumberTheory.Langlands.NavigationBridge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Concert
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.SocketBeat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Wide
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact

/-!
# URI display on a backed Gig booking

Extend it to an actual stage and entire Era journey for which
the gowns give the last input to the ReadyPress criterion.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor Oasis
open Choreo Gig

-- Varying-width counterpart of `Dial.Open.prices` in LatticeModifications.OasisDawn.
private lemma prices {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {L : Daylight S} {d : Dial l a} {t}
    (h : d.Open L t) : Continuous (d.price t) := by
  have hp : Continuous (fun q => (d.patch t q).polar) := by
    refine continuous_pi fun i => continuous_finsetSum _ fun c _ => ?_
    change Continuous (fun q : PIT.Qty => (q c : ℝ) * S.clock.len (t.colors c) i)
    exact (Rat.continuous_coe_real.comp (continuous_apply c)).mul continuous_const
  have hs := (LinearMap.continuous_of_finiteDimensional
    (S.clock.signed.comp S.clock.span)).comp hp
  exact continuous_iff_continuousAt.mpr fun _ =>
    S.clock.tendsto_contact tendsto_const_nhds hs.continuousAt tendsto_const_nhds
      (fun i => (h.pos.trans_le (h.speed i)).ne')

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {L : Daylight S}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {X : WireSys W.bg.N} {P : Seat W X U}
  {O : Office (fun _ => X) (W.o p e) l a U V}
  {u : Tune l a} {j : ℚ} {fee : PIT.Qty → ℝ} {ρ : ℝ}
  {w : J → ℝ}

namespace Bureau

variable (b : Bureau W L)
include b

section
variable (h : P.Hosts O w) (k : P.Patron O L u j fee)
include h k

open Seat

private lemma showpiece {n} (t : P.Admits O w n)
    (hr : 0 < ρ)
    (sync : TagSynch ρ (Cradle.residual _ _) (O.t.venue.tag u.pair.x)) :
    Showcase L ((P.ep O w).well (P.arrived O) n) (W := W) (e := e)
      (P.ep O w).width (u.dial j) ρ := by
  have on := h.onAir k.cred
  let := on.ci
  exact b.showcase k.strong (on.licensed (h.open_ticket k.cred t) k.pos)
    on.stage_unbounded hr sync

private lemma channel {n} (t : P.Admits O w n)
    (z : Showcase L ((P.ep O w).well (P.arrived O) n) (W := W) (e := e)
      (P.ep O w).width (u.dial j) ρ)
    {D : Face} (s : Oasis.Side (u.dial j) D) (ne : D.Nonempty) (le : D ⊆ u.pair.face) :
    Channel (P.series u.pair) (seller W e V w u.pair.face n)
      (P.journey O w).calendar (passive O) D := by
  have cover : P.deck.Covers D := fun a ha => le.trans (k.cred.covers a ha)
  have air := h.air t ne cover
  let := b.gala.stage
  let := b.gala.rank
  refine ⟨⟨_,_,_, h.seated.primed b.gala.ready ne cover, ?_, air_match air, air.ignited.replicate⟩,
    h.seated.runs b.gala.ready ne cover, z.runs s, h.step t ne cover⟩
  rcases s with rfl | rfl | rfl
  · exact z.ready.xy
  · exact z.ready.l
  · exact z.ready.r

omit b h k [VelocityKit] in
private lemma nav {n D}
    (c : Channel (P.series u.pair) (seller W e V w u.pair.face n)
      (P.journey O w).calendar (passive O) D) :
    Navigation c.plug := by
  obtain ⟨_,_,_,x,y,m,_⟩ := c.deep
  exact navigation x y m _

private lemma installed
    (dressed : Gowns (u.dial j) ρ O.run O.run (P.series u.pair))
    (hr : 0 < ρ)
    (sync : TagSynch ρ (Cradle.residual _ _) (O.t.venue.tag u.pair.x)) :
    Display L (W.act p e).ask (u.dial j) ρ (P.series u.pair) O.run O.t fee
      (P.claimHigh O u j fee) := by
  obtain ⟨n,t⟩ := b.gala.admits h
  have z := b.showpiece h k t hr sync
  have snd := k.cred.sky.sound_high k.pos
  have x : u.pair.fx.Nonempty := ⟨_, snd.left⟩
  have y : u.pair.fy.Nonempty := ⟨_, snd.right⟩
  have both := b.channel h k t z (.inl rfl) (x.mono Finset.subset_union_left) le_rfl
  have left := b.channel h k t z (.inr (.inl rfl)) x Finset.subset_union_left
  have right := b.channel h k t z (.inr (.inr rfl)) y Finset.subset_union_right
  obtain ⟨movies,stand⟩ := z.films
  have shelf : Exhibit O.run (P.series u.pair) (seller W e V w u.pair.face n)
      (P.journey O w).calendar (passive O) (P.ep O w).terrain
      L (W.act p e).ask (u.dial j) ρ O.t movies := {
    stand := stand
    left := ⟨left, nav left, left.listen (h.escrow _) h.opens.works,
      fun _ v => (dressed.left _ v).charged, ⟨snd.left, snd.good.left, snd.nonneg⟩⟩
    right := ⟨right, nav right, right.listen (h.escrow _) h.opens.works,
      fun _ v => (dressed.right _ v).charged, ⟨snd.right, snd.good.right, snd.nonneg⟩⟩
    channel := both
    nav := nav both
    escrow := h.escrow _
    src := rfl
    tgt := rfl
    cont := fun _ => (prices (k.cred.checkout k.pos).approval.toOpen).continuousOn.mul
      continuousOn_const
  }
  let := b.gala.solver
  exact shelf.display b.gala.movie.lamp b.gala.movie.beacon fun _ c =>
    ⟨c.good, c.active.live, _, c.resonates⟩

end

public theorem display (h : P.Backs O) (k : P.Patron O L u j fee)
    (dressed : Gowns (u.dial j) ρ O.run O.run (P.series u.pair))
    (hr : 0 < ρ)
    (sync : TagSynch ρ (Cradle.residual _ _) (O.t.venue.tag u.pair.x)) :
    Display L (W.act p e).ask (u.dial j) ρ (P.series u.pair) O.run O.t fee
      (P.claimHigh O u j fee) :=
  b.installed (O := O.extend (Gig.wide V)) (h.hosts (far V)) (k.extend _) dressed hr sync

end Bureau
end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
