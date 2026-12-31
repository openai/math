module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Passport
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Lane.ClearLane
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Firm
public import OAI.NumberTheory.Langlands.PassDown
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road

/-!
# Use the lane test on excursions

Given the arithmetic lane test for generic:
* excursion cables from lanes;
* passage with expansion of allowed ramification, at the *same* lag;
* passage on diagonal.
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

def LaneTest : Prop :=
  ∀ {I : Type} {U : UFrame I} {S} {s} (τ : Fold W.T (Stage.Axis s)),
    g.S₀ ⊆ S →
    ∀ {e : Excursion g W.T.K s I} {hd hs x r},
    Lane W U (S := S) e hd hs (Emb.id (W.gsys S s)).spec x r →
    ∀ A z, Rate U x.shape A z → ∀ p,
      Pass ((trees S s τ).purse x) U A z p ↔ Pass (hike r) U A z p

omit [VelocityKit] in
lemma pspec_expand (τ : Fold W.T s.Axis) {d : Donor W.T.K} (hd : d.p ∉ g.S₀)
    {S'} (h : S ⊆ S') (k : s.Packet → W.T.Z) {X} (p : (W.gsys S s).pred X) :
    (W.pspec S' s τ d hd k).sp ((expand W.T s.Axis h).spec.sp p) =
      (W.pspec S s τ d hd k).sp p := by
  simp only [pspec, Fold.fspec, Fold.fly, Spec.comp_sp, Emb.spec_sp]
  rfl

namespace LaneTest

variable {W trees} (h : W.LaneTest trees)
  (τ : Fold W.T s.Axis) (good : g.S₀ ⊆ S)
  {e : Excursion g W.T.K s I} {hd : e.d.p ∉ g.S₀} {hs : e.d.p ∉ S}
  {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

include h good

lemma feeds {b : U.Branch V} {T k}
    (l : Lane W U e hd hs (Emb.id (W.gsys S s)).spec x (descent b (fun _ => T) k)) :
    FeedsIff k b x.shape ((trees S s τ).purse x) (actual _ T) := by
  intro A z a p q pays
  exact (h τ good l A z a p).trans (pays.pass_iff (l.works.live l.climate a.toOn))

lemma firm {r} (l : Lane W U e hd hs (Emb.id (W.gsys S s)).spec x r) (c : V.Reindex U) :
    Firm (fun j => (trees S s τ).purse x (c j)) V x.shape :=
  Firm.of_hike (l.map c).works (l.map c).climate (h τ good (l.map c))

lemma swap (b : U.Branch V) {S'} (good' : g.S₀ ⊆ S')
    (μ : (W.gsys S s).Spec (W.gsys S' s)) {L : Type} (u : UFrame L)
    (T) (k m) {hs' : e.d.p ∉ S'}
    (l : Lane W U e hd hs (Emb.id (W.gsys S s)).spec x (outing u T k))
    (l' : Lane W U e hd hs' (Emb.id (W.gsys S' s)).spec x (outing u T m))
    (p : ∀ i j {X} (v : (W.gsys S s).pred X), (m i j).sp (μ.sp v) = (k i j).sp v) :
    FeedsIff (Fuze.drop (fun _ _ => μ) b) b x.shape
      ((trees S s τ).purse x) (fun j => (trees S' s τ).purse x (b.base j)) := by
  refine (h.firm τ good' l' b.reindex).static _ fun A z a x => ?_
  refine (h τ good l _ _ a x).trans (Iff.trans ?_ (h τ good' l' _ _ a _).symm)
  have out := pass_swap u T k m (fun _ => μ) p (l.works.live l.climate a.toOn) l'.works x
  exact out

variable [W.T.SecantLaws] [RankQuotients.{0}]

/-- Upgrade test. Compare using the *same* arithmetic test for either lock.
The two pspecs agree after inclusion by construction. -/
lemma upgrade_test (b : U.Branch V) {S'} (s' : S ⊆ S')
    (eligible : e.Eligible S' U x) :
    FeedsIff (Fuze.drop (fun _ _ => (expand W.T s.Axis s').spec) b) b x.shape
      ((trees S s τ).purse x) (fun j => (trees S' s τ).purse x (b.base j)) := by
  have hs' := eligible.ok.prime
  have hs : e.d.p ∉ S := fun e => hs' (s' e)
  have hd : e.d.p ∉ g.S₀ := fun e => hs (good e)
  have good' := Finset.Subset.trans good s'
  have l' := W.lane_spin τ hd hs' eligible
  have el : e.Eligible S U x := ⟨eligible.1, { eligible.ok with prime := hs }⟩
  have l := W.lane_spin τ hd hs el
  exact h.swap τ good b good' _ (spinLags s.Packet).u
    (fun i j => g.plainLag (W.scope _ hd) (j ∘ s.pack) ((e.hues x).colors i))
    (fun i j => W.pspec S s τ e.d hd (e.roll i j))
    (fun i j => W.pspec S' s τ e.d hd (e.roll i j))
    l l' (fun _ _ => W.pspec_expand τ hd s' _)

variable [HasDonors g W.T.K]

lemma upgrade {S'} (b : U.Branch V) (q) (s' : S ⊆ S')
    (hx : g.Variegated s U x) {D : Deck U} (hD : D.Under x.shape) :
    (cable g.setup (Fuze.drop (fun _ _ => (expand W.T s.Axis s').spec) b)).Passage b D
        (((trees S s τ).bureau q).patch (g.district s I) x)
        (((trees S' s τ).bureau q).patch (g.district s J) (x.reindex b.base)) := by
  obtain ⟨r,he,_⟩ := Road.picked (K := W.T.K) (S := S') hx 1
  refine passage_of_feeds
    (p := (trees S s τ).purse x) (q := (trees S' s τ).purse (x.reindex b.base))
    rfl rfl hD fun E => ?_
  filter_upwards [he.cascade E.cascade] with i hi
  exact (h.upgrade_test τ good (b.intoAfter _) s' hi).feeds

end LaneTest
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
