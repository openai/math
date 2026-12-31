module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Trellis
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road

/-!
# Coastal operations through lanes

* Refill vertically against the diagonal.
* Tie in to a parent campaign at the *same* year and deck.
* Probe on any coast represented by a lane.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology WireSys Hall Supply Tender

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {S : Finset Nat.Primes} {s : Stage g.d.N}
  (W : Pallas g)
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable [VelocityKit.{0}] (trees : W.Forest)

def GiveTest : Prop :=
  ∀ {I : Type} {U : UFrame I} {S} {s} (τ : Fold W.T (Stage.Axis s)),
    g.S₀ ⊆ S →
    ∀ {T : WireSys W.bg.N} [T.Complete] [T.Independent] {μ : (W.gsys S s).Spec T}
      {e : Excursion g W.T.K s I} {hd hs x r},
    Lane W U e hd hs μ x r →
    Gives μ U x.shape ((trees S s τ).purse x) (hike r)

namespace LaneTest

variable {W trees} (h : W.LaneTest trees)
  (τ : Fold W.T s.Axis) (good : g.S₀ ⊆ S)
  {e : Excursion g W.T.K s I} {hd : e.d.p ∉ g.S₀} {hs : e.d.p ∉ S}
  {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {D : Deck U}

include h good

lemma diagonal
    [W.T.SecantLaws] [RankQuotients.{0}] [HasDonors g W.T.K]
    (b : U.Branch V) (q)
    (hx : g.Variegated s U x) (hD : D.Under x.shape) :
    (cable g.setup (Fuze.drop (fun _ _ => Spec.id (W.gsys S s)) b)).Passage b D
        (((trees S s τ).bureau q).patch (g.district s I) x)
        (((trees S s τ).bureau q).patch (g.district s J) (x.reindex b.base)) := by
  obtain ⟨r,he,_⟩ := Road.picked (K := W.T.K) (S := S) hx 1
  have l := W.lane_spin τ (fun e => he.ok.prime (good e)) he.ok.prime he
  refine passage_of_feeds
    (p := (trees S s τ).purse x) (q := (trees S s τ).purse (x.reindex b.base))
    rfl rfl hD fun E => ?_
  filter_upwards [l.epoch E] with i hi
  exact (Firm.diagonal (b := b.intoAfter _) (h.firm τ good hi (b.intoAfter _).reindex)).feeds

lemma coast (b : U.Branch V) (q) {T k}
    (l : Lane W U e hd hs (Emb.id (W.gsys S s)).spec x (descent b (fun _ => T) k))
    (hD : D.Under x.shape) {Q} (hq : Theme.Patch.agenda Q = agendas (actual _ T)) :
    (cable g.setup k).Passage b D
      (((trees S s τ).bureau q).patch (g.district s I) x) Q := by
  refine passage_of_feeds (p := (trees S s τ).purse x) rfl hq hD fun E => ?_
  filter_upwards [l.epoch E] with i hi
  exact (h.feeds τ good (b := b.intoAfter _) hi).feeds

lemma tie (gives : W.GiveTest trees) (hb : ∀ w, (W.bg.lib g.setup).Strong w)
    (q) {s'} (τ' : Fold W.T (Stage.Axis s'))
    [(W.gsys S s').Complete] [(W.gsys S s').Independent] [(W.gsys S s).Independent]
    {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {hs : d.p ∉ S}
    {μ : (W.gsys S s).Spec (W.gsys S s')} {r}
    (l : Lane W U (Excursion.straight g s I d) hd hs μ x r)
    (l' : Lane W U (Excursion.straight g s' I d) hd hs (Emb.id (W.gsys S s')).spec x r)
    (hD : D.Under x.shape)
    {m} (hm : (((trees S s τ).bureau q).patch (g.district s I) x).OK D m) :
    (((trees S s' τ').bureau q).patch (g.district s' I) x).OK D (promote μ m) := by
  refine promote_ok (p := (trees S s τ).purse x) (q := (trees S s' τ').purse x)
    hb rfl rfl rfl hD (fun E => ?_) hm
  filter_upwards [l.epoch E, l'.epoch E] with i a a' A z rate p w
  exact (h τ' good a' _ _ rate _).mpr (gives τ good a _ _ rate p w)

end LaneTest
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
