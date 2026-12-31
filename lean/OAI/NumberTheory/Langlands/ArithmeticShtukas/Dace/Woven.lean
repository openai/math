module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Twilled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Shines
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Triple
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause

/-!
# Dace Keeper assembled modulo external laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley


set_option backward.isDefEq.lazyProjDelta false

theorem medalLaw : MedalLaw where
  scale h f := ⟨_, Pair.scale_assembly h f⟩

theorem loomLaw [HallLaw] [PairMintLaw] [Forge.DialLaw] [DayLaw] [CastLaw] [Test.OperatorLaw] :
    LoomLaw where
  spins W b x y h := by
    rename_i u _ _ _ _ _
    obtain ⟨_,_,z⟩ := twill W b.joint x y h
    refine ⟨?_,_,_,_,_,_,_,z⟩
    exact ((b.joint.air.atLayout u.adjusts allow_joint).src_dense .direct).scene

theorem keeperPrinciple [HallLaw] [PairMintLaw] [Forge.DialLaw] [DayLaw] [CastLaw]
    [Test.OperatorLaw] [CanvasLaw] [ScannerLaw] [WakeLaw]
    [PrismLaw] [Probe.PricingAPI] [InkLaw] [Rollout.Tools] [Bear.PressLaw] :
    KeeperLaw := by
  have := medalLaw
  have := loomLaw
  have := glassLaw
  exact keeperLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
