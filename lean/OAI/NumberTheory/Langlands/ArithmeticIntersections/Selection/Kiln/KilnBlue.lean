module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln.KilnReady
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Blue.SkyBlue
public import OAI.NumberTheory.Langlands.EN.RepSwapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln.KilnGrouped
import OAI.NumberTheory.Langlands.EN.PixelMap.Pasting.PixelsPaste
import OAI.NumberTheory.Langlands.EN.PixelsSwap
import OAI.NumberTheory.Langlands.EN.World.EmbedLaw

/-!
# The kiln produces a blue sky

From readiness plus the finite-height density requirement
(to follow from minimization).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln

open EN

variable {K L : LabelKit} {R : Arith} (M : Kiln L R) [M.Ready] (g : Grid K L)
  {V : Type}

theorem law (f : V → R.Place)
    (hc : Pairwise (fun v w => (f v).Coprime (f w))) :
    WorldLaw ((M.sky g).world f) := by
  have : WorldLaw (M.ambient.world f) := Ready.world _ hc
  have : IsCone (M.worldPool g f).sub.world.gen := M.cone g
  exact (M.worldPool g f).sub.law

variable [ReplicationResults]

theorem goodWorld (f : V → R.Place)
    (hc : Pairwise (fun v w => (f v).Coprime (f w))) :
    GoodWorld ((M.sky g).world f) := by
  have := M.mirror g
  have := M.law g f hc
  exact ((M.sky g).replicates f).goodWorld (M.controlGen g) (fun _ => M.controlLoc g _)

variable [RepSwapResults]

theorem world_swap (f : V → R.Place) (p) :
    SwapBound (((M.sky g).world f).geo p) := by
  have := M.mirror g
  obtain ⟨_,h⟩ := (M.sky g).replicates f
  intro A B x
  exact RepSwapResults.swapBound_of_repApprox h.approx p (Set.mem_univ _) x

theorem swap : (M.sky g).Swap := by
  have hl (v) : SwapBound ((M.tile v).pool g).geo :=
    M.world_swap g (fun _ : Unit => v) (.loc ())
  refine ⟨M.world_swap g Empty.elim .gen, hl, ?_⟩
  intro v ω A B x
  have hp := (M.tile v).pixels_pasting g (Ready.paste v)
  exact ((M.tile v).pixels g).swap_fiber (PixelMap.Pasting.nearest hp)
    (PixelMap.Pasting.aeSwapBound hp (hl v)) ω x

theorem blue [M.Groups]
    (hd : ∀ A, Dense {x : State (M.sky g).gen A | (M.sky g).height x < ⊤}) :
    (M.sky g).Blue where
  good_world := M.goodWorld g
  evalGood := M.evalGood g
  reg_sun v _ x := (M.lamp v).solar_reg g x
  eval_sun _ _ _ := rfl
  dense_finite := hd
  detect v _ _ _ := M.detect g v
  toSwap := M.swap g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln
