module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Factory.PairingFactory
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelExtra
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.CleanBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules.GameSeedsBuild
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Merges.Reshuffle
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Valid.KitFresh

/-! # Supplying workshops -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Forms Shadow Pairing

class Pairing.HasCompat (k : Type) [Field k] [Points k] : Prop where
  compat {K : Kit k} {m : Metering K} {i} (h : m.ModelsStable i) (v : m.Valid)
    (f : K.R →ₐ[k] K.R)
    (hp : K.s.Pres K.s 1 f)
    (perp : ∀ x, K.s.rat x → m.perp (f x) = m.perp x)
    (col : ∃ p q, ∀ x, f (K.g.model.move p x) = K.g.model.move q x) :
    m.Compat m f (.id)

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace Tower.Level

variable (L : T.Level) [L.Table] [L.CoreScores] [L.Supply]

omit [L.CoreScores] in
theorem gameMerges (c) : (L.game.stage c).Merges L.frame.CleanFold :=
  L.merges _ (L.amplifies c)

theorem gameReshuffle : B.model.Reshuffle L.score :=
  (L.gameMerges (Context.free _ 1)).reshuffle 1 L.score fun _ hf =>
    (hf.clean 1).pres L.frame_good

theorem gameSeeds : L.game.Seeds L.score :=
  L.operators.seeds L.frame_good.completeWord L.sliceBound L.frame_good.hasCoin L.gameReshuffle

variable [Points B.k] [HasCompat B.k] {L}
  {H : Harmonic L.ground.K} {m : Metering (L.kit H)}

theorem StableKit.moves (h : L.StableKit m) : m.Moves := by
  obtain ⟨i,hi⟩ := h.stable
  constructor
  · intro p
    have hc := L.frame_good.toSound.clean_move p
    refine HasCompat.compat hi h.valid _ (hc.pres L.frame_good) (h.perp _ hc)
      ⟨1,p,fun x => ?_⟩
    rw [Model.move_one]
  · intro c _
    apply Metering.merges_of (L.gameMerges c)
    intro f hf
    refine ⟨fun p => hf.uniform p _,?_⟩
    have hc := hf.clean 1
    apply HasCompat.compat hi h.valid _ (hc.pres L.frame_good) (h.perp _ hc)
    obtain ⟨q,r,he⟩ := f.refine 1
    exact ⟨_,_,he 1⟩

end Tower.Level

theorem Pairing.factory [B.Valid] [T.Valid] [Points B.k] [HasCompat B.k]
    [HaveGame] [HaveLevelScores] [HaveSupply] [HaveExtraScores]
    [HaveUnaryGates] [HaveColumnTest] [HaveLoci] :
    Factory T where
  make {L} _ {H m} h := by
    have l : (L.kit H).unaryStage.Localizes 1 L.score := L.operators.single_localizes
    exact
      { localizes := l
        loci := HaveLoci.loci _ _ _ l <|
          @Wires.Frame.Good.hasDiffuse _ _ _ _ _ _ _ _ _ _ L.frame_good
            Tower.Level.CoreScores.play L.diffuse _ (L.hasClear Nat.one_pos) _
        seeds := L.gameSeeds
        settled := h.settled
        enabled :=
          { valid := h.valid
            moves := h.moves
            fresh := fun b => (L.kit_valid H).fresh b L.diffuse } }

end OAI.NumberTheory.Langlands.FundamentalCurve
