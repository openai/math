module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Trellis
public import OAI.NumberTheory.Langlands.LatticeModifications.Shake
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps

/-!
# Feeding exposures

Redo convergence on branch fibers allows probes to read the specified
terrain *without* changing the angle by a tiny continental drift. Freeze
colors on the lag face and shakematch. Note the zoom is pulled from the
annual base; Shake needn't work against arbitrary speeds chosen at lag.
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

variable [VelocityKit.{0}]

def Breeze : Prop :=
  ∀ d hd, (W.o d hd).Shakes (W.scope d hd)

namespace LaneTest

variable {W} {trees : W.Forest}
  (h : W.LaneTest trees) (sway : W.Breeze)
  (τ : Fold W.T s.Axis) (good : g.S₀ ⊆ S)
  {e : Excursion g W.T.K s I} {hd : e.d.p ∉ g.S₀} {hs : e.d.p ∉ S}
  {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {b : U.Branch V}

include h good sway

lemma feeds_shake {T T' k}
    (l : Lane W U e hd hs (Emb.id _).spec x (descent b (fun _ => T) k))
    (shake : ∀ ε : I → ℝ, (∀ i, 0 < ε i) →
      ∀ᶠ j in V.f, Terrain.Shake x.shape (T j) (T' j) (ε (b.base j))) :
    FeedsIff k b x.shape ((trees S s τ).purse x) (actual _ T') := by
  have c := l.climate
  have d : ∃ t, Terrain.Climate V x.shape T t := by
    refine ⟨_,c.toLegal,fun z hz i d => ?_,fun a ha => ?_,fun a ha _ ht => ?_⟩
    · exact b.assemble.mpr (U.eventually_bind.mp (c.venue z hz i d))
    · exact b.assemble.mpr (U.eventually_bind.mp (c.side a ha))
    · exact b.assemble.mpr (U.eventually_bind.mp (c.colors a ha ht))
  obtain ⟨_,d⟩ := d
  intro A z a p q pay
  refine (h.feeds τ good l _ _ a p q pay).trans ?_
  exact sway _ _ d (a.reindex b.reindex).toOn
    (fun ε he => shake (ε ∘ z) (fun i => he _)) q

variable [W.T.SecantLaws] [RankQuotients.{0}]
  {k : J → s.Packet → ℤ} {y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock J} (hd : e.d.p ∉ g.S₀)

lemma exposure_test (he : e.Exposure S b k x y) :
    FeedsIff ((W.probe S s τ e.d hd (e.drives b k)).drop b) b x.shape
      ((trees S s τ).purse x)
      (actual (W.o _ hd) (g.lagSites (W.scope _ hd) k y)) := by
  refine h.feeds_shake sway τ good (e := e) (hs := he.eligible.ok.prime)
    (T := g.lagSites (W.scope _ hd) k ((e.hues x).reindex b.base))
    (W.lane_drives τ hd _ he.eligible he.escapes) fun ε pos => ?_
  have c : ∀ᶠ j in V.f, ∀ a ∈ x.shape,
      dist ((e.hues x).col a (b.base j)) (y.col a j) < ε (b.base j) := by
    refine (eventually_all_finset _).mpr fun a ha =>
      (b.assemble (P := fun i j => dist ((e.hues x).col a i) (y.col a j) < ε i)).mpr
        ((he.redo.cols a ha).mono fun i hi => ?_)
    filter_upwards [Metric.tendsto_nhds.mp hi _ (pos i)] with j hj
    exact (dist_comm _ _).trans_lt hj
  exact c.mono fun _ cj => ⟨rfl, fun _ _ => rfl, cj⟩

lemma exposure (q) {D : Deck U} {Q}
    (he : e.Exposure S b k x y) (hD : D.Under x.shape)
    (hq : Theme.Patch.agenda Q = agendas (actual (W.o _ hd) (g.lagSites (W.scope _ hd) k y))) :
    (cable g.setup ((W.probe S s τ e.d hd (e.drives b k)).drop b)).Passage b D
      (((trees S s τ).bureau q).patch (g.district s I) x) Q := by
  refine passage_of_feeds (p := (trees S s τ).purse x) rfl hq hD fun E => ?_
  filter_upwards [he.cascade E.cascade] with i hi
  exact (h.exposure_test sway τ good hd hi).feeds

end LaneTest
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
