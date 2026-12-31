module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.StageFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary
public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Bath interface

A family of Gaussian flags on binary wires with a common spectator.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {I : Type} {c : Clock I}

open Arith Elim ProbabilityTheory
open scoped Ac NNRat

variable {O : Arith}

structure Bath (F : Frame c O.B) (s : Screen O) where
  z (t : ℚ≥0) : s.W.Silk (F (c.binary t))
  law t : (z t).law = gaussianReal 0 (c.binary t).duration.toNNReal
  add {a b t : ℚ≥0} : a + b = t →
    ∀ i : F.Iso ((c.binary a).tensor (c.binary b)) (c.binary t),
      s.W.slide i.toIsoA
        (F.near s.W _ _ (z a) + F.far s.W _ _ (z b)) = z t
  independent a b u v : s.W.discrepancy ((z a).ge u) ((z b).ge v) = 0
  lit t u : s.Lit ((z t).ge u)

/-- The induction property. -/
def Proceeds (Z : Zone O) (F : Frame c O.B) (m : ℕ) : Prop :=
  ∃ k : Hub O, Shown Z k ∧ HasRecovery (F.stage k) m

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
  [LengthComplete K] {F : Frame c K} (h : F.Law)

theorem motion_scale {C X : PureWire c} (g : Control C X) (x : F.Flag X)
    {r : ℝ} (hr : 0 ≤ r) :
    motion h g (x.scale r) = r^2 * motion h g x := by
  have scale {X Y : PureWire c} (f : RankHom (Sb (F X)) (Sb (F Y))) (z : F.Flag X) :
      f.mapScore2 (z.scale r) = (f.mapScore2 z).scale r :=
    Score2.toScore_injective (f.mapScore_scale ..)
  have lc : (x.scale r).lcyl (F C) = (x.lcyl (F C)).scale r :=
    Score2.toScore_injective ((Sb.pair (F C) (F X)).rightHom.mapScore_scale ..)
  have right : F.right C X (x.scale r) = (F.right C X x).scale r := by
    rw [Frame.right, Frame.right, lc]
    exact Score2.toScore_injective ((carryRank (F.mul C X)).mapScore_scale ..)
  unfold motion
  rw [right]
  dsimp only [carry]
  rw [scale]
  generalize F.right C X x = y
  generalize (carryRank (h.control g).toIsoA).mapScore2 y = z
  rw [Score2.dist_eq, Score.d2_sq (Score2.l2 _) (Score2.l2 _),
    Score2.dist_eq, Score.d2_sq (Score2.l2 _) (Score2.l2 _)]
  simp only [Score2.toScore_scale, Score.scale_pair _ _ hr, Score.pair_scale _ _ hr]
  ring

theorem motion_one (x : Fin 1 → F.Flag c.bit) : MotionLaw h x := by
  intro s
  cases s with
  | skip s => cases s
  | one a => exact motion_scale h _ (x 0) a.coe_nonneg
  | cons _ s => cases s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
