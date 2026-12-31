module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Backing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Authority
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Florin.Lift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter

/-!
# Exchange

Both tiers run on essentially the same principle:

* The backing guarantees a calibrated vault on each side; compose
  `Well` (axis rights and issuable sparks) with `Paper` (printed marker
  and layout). Full pass on both sides, except for inclusion where we
  show right seeds fit anyway by left room comparison (requiring the
  seed map to be surjective).
* It remains to fit the inks together. On inclusion, even though the
  bills a priori differ, on a plain chip of the left layout the prices
  engage the same token address; use the compared price charts.
  On EP, the comparison comes from the backing axiom.
  Otherwise we manage to take the very same movers, in particular
  when narrowing: we re-authorize the original sparkler as is.

This also exposes some endpoint `Well`s individually, for recoring.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT Supply
open scoped Ac

private theorem kin_mirror {σ : Type} {B : Bench} {R : Graded B.N Grade}
    (x : Ink σ R) (A) : (mirror R).Kin A x (fun _ => x) where
  aux _ := rfl
  coin _ _ _ _ _ := ⟨rfl, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {hp : m.Polished} {n : x.Pages m}
  {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
  {Flt : Fleet B.rates p} {d : Deck U}

open _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

variable {u : I → Print} {μ : Mist l y t} {c : t.DayRights s l y Flt}

omit [VelocityKit] in
private lemma reach_follows {r' : x.Forms t}
    (k : Reach U r r') (pu : Paper (r.station U f) u) :
    (x.inclBridge s r r' U).Follows (r.station U f) (mark f u)
      (r'.station U f) (mark f u) :=
  Bridge.follows tendsto_id (fun _ h => h.mono fun _ hw => hw ())
    (k.le.mono fun _ hi _ => ⟨hi, rfl⟩) pu.pass

private lemma cast_ready (c : t.DayRights s l y Flt) (i) :
    (t.costume s (x.host i)).Ready :=
  ((t.charter _ c.mood.charter).key (t.issuer _)).shiny.toReady

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit]
  [QLinear B.N] in
open Mitten Custodian Lander in
private lemma cabinet_twin {T : Theme I} {σ : Type} {O : Pillar.Orchard σ}
    {u : Run g.costumer T} (cab : Cabinet u O) (r r' : T.Records) (i : I)
    (ready : (u.actor i).Ready) (a : (r i).Sound) (b : (r' i).Sound)
    (inc : (r' i).Enlarges (r i)) {A} (ok : A ⊆ (r.kit i).tokens) (pl : A.Plain)
    (f : O.Fee) :
    (twins ((u.actor i).gear (r i)) ((u.actor i).gear (r' i)) (r.kit i).tokens).MoverMate
      (A := A) (Cabinet.give cab r f i A) (fun _ => Cabinet.give cab r' f i A) :=
  Florin.twinned ready a b inc ok pl (fun w => (cab i f w).sp)

variable [JacketKit]

namespace Rise.Stay

lemma silver_well (h : x.Stay t f d r) {H}
    (b : (h.bare c H).SilverBacking) (u : I → Print) (w : x.Reads) :
    let +zeta a := h.bare c H
    (a.silver u).Well (a.platform w).full f.cone (f.window f) :=
  silverWell S _ _ ((h.bare c H).mintedD c)
    (b.d_ok w) (b.d_clutch w) rfl rfl rfl
    (fun _ => b.nickel.bright) (fun _ _ _ => b.nickel.accepts H _) u

private lemma silver_ep (h : x.Stay t f d r) {H}
    (b : (h.bare c H).SilverBacking) (k : (h.bare c H).Trail) :
    (k.silver (u ∘ Sigma.fst)).Well k.platform.full f.cone (f.window f) :=
  silverWell S _ _ (k.mintedEP c)
    (b.ep_ok k) (b.ep_clutch k) rfl rfl rfl
    (b.ages.trail k).sun (fun _ _ _ _ _ => trivial) _

end Rise.Stay

namespace Florin.Backer

variable (back : Backer μ c)
include back

private lemma silver_ready (h : x.Stay t f d r)
    (H) (run : Tale μ c (h.bare c H)) (agree : u =ᶠ[U.f] note r f) :
    Silver μ c h H u := by
  have b := back.silver h H run
  have pu := b.ages.paper agree
  have W := h.silver_well b u
  refine ⟨fun w => (W w).opened pu, ?_, ?_, ?_⟩
  · intro k w
    have ep := b.ages.paper_ep run.story.ground k agree
    exact (W w).wire (h.silver_ep b k) pu ep.toPaper (.inl ep.full) tendsto_id
      rfl (fun _ _ => rfl) (b.kin k _)
  · intro d' r' h' H' run' sub ag w w'
    have reach := h.toStatus.reach h'.toStatus sub ag
    refine (W w).wire (h'.silver_well (back.silver _ _ run') u w') pu
      (reach.paper pu.toPaper) (.inr ⟨trivial, reach_follows reach pu.toPaper⟩)
      tendsto_id rfl (fun _ _ => rfl) ?_
    refine reach.larger.mono fun i inc => ⟨fun _ => rfl, fun _ _ _ ok pl => ?_⟩
    exact Florin.twinned (cast_ready (x := x) c i)
      (h.sound i) (h'.sound i) inc ok pl
      (fun z => (g.src (g.lib.v z)).map _)
  · intro J V π d' h' H' run' w w'
    have b' := back.silver h' H' run'
    have pu' := b'.ages.paper (u := u ∘ π) (π.tendsto.eventually agree)
    exact (W w).wire (h'.silver_well b' _ w') pu pu'.toPaper (.inl pu'.full)
      π.tendsto rfl (fun _ _ => rfl) (Eventually.of_forall fun _ => kin_mirror _ _)

end Florin.Backer

namespace Florin

variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {M : Maze t c.mood z L Q}
variable {pay : M.Finance c.amber.valid} {k : Maze.Floor z U}
variable {r : k.x.Forms t} {h : k.Tower μ f r}

lemma GoldBacking.well (b : GoldBacking μ c pay k h)
    {sp : Sparkler (k.x.engine s r) Q.Yaw}
    (e : sp.Empowers ((pay.paid k h).edict (pay.paid k h).beta) (f.light (dims S)))
    (u : I → Print) (w : k.x.Reads) :
    let +zeta a := pay.paid k h
    (a.gold Q sp u).Well (a.platform w).full Q.footing.cone Q.footing.stencil :=
  goldWell S _ _ ((pay.paid k h).mintedD c) Q
    (b.d_ok w) (b.d_clutch w) rfl rfl rfl pay.healthy e u

private lemma GoldBacking.well_ep (b : GoldBacking μ c pay k h)
    (j : (pay.paid k h).Trail) :
    (j.gold Q (M.twinkle k j.n j.turns) (u ∘ Sigma.fst)).Well j.platform.full
      Q.footing.cone Q.footing.stencil :=
  goldWell S _ _ (j.mintedEP c) Q
    (b.ep_ok j) (b.ep_clutch j) rfl rfl rfl pay.healthy (b.powered.twinkle j) _

namespace Backer

variable (back : Backer μ c)
include back

private lemma gold_ready (agree : u =ᶠ[U.f] note r f) : Gold μ c pay k h u := by
  have b := back.gold pay k h
  have pu := b.ages.paper agree
  have W := b.well b.powered.sparkle u
  refine ⟨fun w => (W w).opened pu, ?_, ?_, ?_, ?_⟩
  · intro j w
    have ep := b.ages.paper_ep (Story.paid (c := c) _ pay k h).ground j agree
    exact (W w).wire (b.well_ep j) pu ep.toPaper (.inl ep.full) tendsto_id
      rfl (fun _ _ => rfl) (b.kin j _)
  · intro r' d' h' sub ag w w'
    have b' := back.gold pay _ h'
    have reach := h.toStatus.reach h'.toStatus sub ag
    refine (W w).wire (b'.well b'.powered.sparkle u w') pu
      (reach.paper pu.toPaper) (.inr ⟨trivial, reach_follows reach pu.toPaper⟩)
      tendsto_id rfl (fun _ _ => rfl) ?_
    refine reach.larger.mono fun i inc => ⟨fun _ => rfl, fun a n _ ok pl => ?_⟩
    exact cabinet_twin
      (u := k.run t s)
      (O := L.O)
      (M.chief.cabinet s k.c k.H (Maze.width z)) r r' i
      (cast_ready (x := k.x) c i)
      (h.sound i) (h'.sound i) inc ok pl
      (M.yawCost (mesh n • Colors.fee Q a))
  · intro J V π d' h' w w'
    have b' := back.gold pay _ h'
    have pu' := b'.ages.paper (u := u ∘ π) (π.tendsto.eventually agree)
    exact (W w).wire (b'.well b'.powered.sparkle _ w') pu pu'.toPaper (.inl pu'.full)
      π.tendsto rfl (fun _ _ => rfl) (Eventually.of_forall fun _ => kin_mirror _ _)
  · intro H h' le w w'
    have b' := back.gold pay _ h'
    have g : (M.sparkle k r).Empowers
        ((pay.paid _ h').edict (pay.paid _ h').beta) (f.light (dims S)) :=
      b'.powered.glint k.H le h.high
    -- Spell out some reflexivity witnesses at the underlying data,
    -- instead of inducing huge whole-arena defeq comparisons.
    exact (W w).wire (b'.well g u w') pu pu.toPaper (.inl pu.full) tendsto_id
      (Eq.refl Q.ledger.heading) (fun i _ => Eq.refl (u i))
      (Eventually.of_forall fun i =>
        kin_mirror
          (colored Q (M := k.x.engine s r)
            (fun i => (t.costume s (k.x.host i)).issuer (r i)) (M.sparkle k r) i)
          _)

theorem bank : Bank μ c where
  silver h H run := back.silver_ready h H run
  gold _ _ _ _ := back.gold_ready

end Backer

end Florin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
