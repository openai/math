module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ReadLag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Call
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Breezy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
# Making straight lanes

* In a pair the tags live on parent lags; child packet contact
  follows pointwise.
* The coast uses arbitrary deep disk points, not exact lags.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections
open Excursion Hall
open FundamentalCurve LatticeModifications Supply WireSys Filter Nub

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g)
variable {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
  {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
  {I : Type} {U : UFrame I}
  {s : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

omit [(W.T.levelLock S).CanFold] in
private theorem lagLane {T : WireSys W.B.R.N} {μ : (W.parquet S s).Spec T}
    (hx : (straight g s I d).Eligible S U x)
    {J : Type} {V : UFrame J} {c : T.Junction (fun _ : J => (W.o d hd).sys)}
    (k : J → s.Packet → ℤ) (hk : ∀ j, Tendsto (fun i => k i j) V.f atTop)
    (vc : c.Valid V)
    (p : (W.mic d hd S hs).r.Placed μ 1 V c (fun i j => Cyc.base d.p (k i j))) :
    Lane W U (straight g s I d) hd hs μ x
      (fun i => ⟨J, V, fun j => g.plainLag _ (k j ∘ s.pack) (x.colors i), c⟩) := by
  refine ⟨hx, .of_forall fun i => ⟨vc, fun j n => Cyc.base d.p (k j n),
    fun j => g.tags d.p (g.d.highFold (k j ∘ s.pack)).turn,
    ?place, g.tags_lids d.p (fun n => hk (s.pack n)), .of_forall fun j => ?_⟩⟩
  case place =>
    rw [show (straight g s I d).curr i = 1 by simp [curr,straight]]
    exact p
  refine ⟨?_,contact_high g s d _ _ i false (k j)⟩
  rw [show (straight g s I d).hues x = x from Config.relagRamp_one]
  rfl

variable [W.T.SecantLaws] [RankQuotients.{0}]

private theorem canoeLane
    {J : Type} {V : UFrame J} {b : U.Branch V}
    {y : s.Packet} {k : J → s.Packet → ℤ} {z : J → Cyc.Pt d.p}
    {X : J → Col → g.clock.Color}
    (h : SoundOver b y k z)
    (hx : (straight g s I d).Eligible S U x)
    (hX : ∀ᶠ j in V.f, X j = x.colors (b.base j)) :
    Lane W U (straight g s I d) hd hs (Emb.id _).spec x (W.canoe hd hs b y k z X) := by
  let r := (W.mic d hd S hs).r
  refine ⟨hx,?_⟩
  filter_upwards [h,b.eventually_iff.mp hX] with i hi hi'
  refine ⟨r.tide_valid hi,fun j => points y (k j) (z j),
    fun j => g.bay y (k j) (z j),?place,hi.high.bay_lids,?_⟩
  case place =>
    rw [show (straight g s I d).curr i = 1 by simp [curr,straight]]
    exact r.placed_tide hi
  filter_upwards [hi',b.back i] with j hj bj
  refine ⟨?_,contact_bay g s d _ _ i false y _ _⟩
  change g.coast (W.scope d hd) _ _ _ (X j) = _
  rw [show (straight g s I d).hues x = x from Config.relagRamp_one,hj,bj]
  rfl

variable [HaveDiagFlat] [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K]

public theorem inlet_of_api : W.Inlet where
  coast hd hs := W.canoeLane hd hs
  pair {S} _ {d} hd hs {_ _ s} h μ hμ {_} hx hx' := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty (Lags s.Packet))
    obtain ⟨c,vc,p,p'⟩ := (W.mic d hd S hs).r.tie_junction
      Fin.castSuccEmb (Fin.last s.size) s.merge
      (fun _ => Fin.exists_castSucc_eq) (s.merge_castSucc)
      μ hμ ℓ.escapes
    refine ⟨_, W.lagLane hd hs hx id ℓ.escapes.high vc p, ?_⟩
    have hmer : s.pack = s.merge ∘ (s.next h).pack :=
      funext fun j => (s.merge_pack h j).symm
    rw [hmer]
    exact W.lagLane hd hs hx' (fun k => k ∘ s.merge)
      (fun j => ℓ.escapes.high (s.merge j)) vc p'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
