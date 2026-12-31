module

public import OAI.NumberTheory.Langlands.BlochKato.HaveWorld.Factory
public import OAI.NumberTheory.Langlands.Port.PortObserve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WireAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WarmAtlas
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWirePair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Energized.EnergizationPrice
import OAI.NumberTheory.Langlands.BlochKato.Projector.Atlas
import OAI.NumberTheory.Langlands.BlochKato.Join
import OAI.NumberTheory.Langlands.BlochKato.World.Aligned.Transfer
import OAI.NumberTheory.Langlands.BlochKato.Square.TallyLimit

/-! # Building worlds -/

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet Arith FundamentalCurve GaloisReciprocity.Winding _root_.Filter

variable [HaveRestoration]

section

variable {B E : Base} [B.Valid] [E.Valid] {T : Tower B} [T.Valid]
    {r : Arith.Reversal B.R E.R} {s : Stock E.R}
    (A : T.Atlas) [A.Valid]
    {C : Reel T.K} {O : Origins T.K}
    (hC : C.Realizes O)
    (k : ℕ)

include hC in
theorem aligned_world [HaveCanSpec] [EvalSimplex] [HaveGroupingKit] [HaveHorizonFrob]
    [HaveTapeWire] [EpochAmplification] [MegaTheory] [E.R.Ambient]
    (hr : B.Dual E r)
    (hs : ∀ n, GoodWire E (C.F k) (s.ffWire (C.F k) n) (levelWidth n)) :
    ∃ W : World C k B E r s, W.Aligned ∧ W.P = Projector.ofAtlas A C k := by
  obtain ⟨m, hm, hh, warm⟩ := warm_lie A hr (C.artin_le k)
  have pos (n) : 0 < (levelWidth n : ℝ) := by exact_mod_cast levelWidth_pos n
  refine World.join (fun p => E.valid_P.spec (Set.mem_univ p))
    (Projector.valid_ofAtlas A C k hC) hm hh
    (fun n => (warm _ (pos n)).1.toGood) (fun n => ?_)
  exact (hs n).pair (warm _ (pos n)).2 (E.valid_artin _) (E.horizon_artin _)

omit [E.Valid] in
theorem tally_world [Energization] [Stabilization] [Port.Observe] [HaveTapeTransfer]
    [B.R.Ambient] [E.R.Ambient] [ModesTheory.{0}]
    (O : Origins T.K) {S : Roll T.K} (hS : S.Records)
    (W : World C k B E r s) (v : W.Aligned) (hp : W.P = Projector.ofAtlas A C k) :
    W.Valid S := by
  obtain ⟨h, _, e⟩ := Energization.exists_energized W.stage W.full.indisc
  have price := Stabilization.priced W.stage W.full.indisc
  let m := T.motion (C.q k)
  have phase : W.P.label.Phase m := by rw [hp]; exact A.phase _
  have z := phase.spectral_energy
  have aff : HasAffineHeight h (modeEnergy m.retainedᶜ m.law) := by
    intro f w fit
    have hz : W.P.label.energy f.signal = modeEnergy m.retainedᶜ m.law f.signal :=
      z.eq_spectralEnergy f.signal.isSignal f.signal.nonneg
    rw [v.affine e f w fit, energyHeight, energyHeight, hz]
  refine ⟨v, Square.tallies_of_energy price.seams.market aff
    (hS _ O z.spectrum ?_) (e.tendsto_price price)⟩
  exact Eventually.of_forall fun p hn =>
    T.motion_ae_isConj _ (not_not.mp hn) (O.rational p)

end

public theorem haveWorld_aux [HaveCanSpec] [EvalSimplex] [HaveGroupingKit] [HaveTiltTrick]
    [HaveHorizonFrob] [HaveTapeWire] [EpochAmplification] [MegaTheory] [Port.Observe]
    [Energization] [Stabilization] [HaveTapeTransfer] [ModesTheory.{0}] [HaveAtlas] :
    HaveWorld where
  valid _ {B E} _ _ {T} _ {r} hr {s} {S C O} hS hC k hs := by
    obtain ⟨A, _, _⟩ := HaveAtlas.valid T
    obtain ⟨W, v, hp⟩ := aligned_world (s := s) A hC k hr hs
    exact ⟨W, tally_world A k O hS W v hp⟩

end OAI.NumberTheory.Langlands.BlochKato
