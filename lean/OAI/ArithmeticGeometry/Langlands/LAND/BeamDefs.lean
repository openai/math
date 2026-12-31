module
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Crest
public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.WireSys.Spectate
public import OAI.NumberTheory.Langlands.AF.Scales

/-! Data of isometric slot-flats with Gaussian swap law. -/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands

open ArithmeticIntersections.Measurements ProbabilityTheory
open scoped NNRat

variable {I : Type} {c : Clock I} {C : Ac.{0}} [Tensor C]

/-- Unit matrix family (pointwise). -/
@[expose] public def Live {W : PureWire c} (m : W.Mat W) : Prop :=
  ∃ n : W.Mat W, m.seq n = W.idMat ∧ n.seq m = W.idMat

public structure Beam (F : Frame c C) (E : Type) [NormedAddCommGroup E]
    (S : WireSys C) [S.Complete] where
  x : (t : ℚ≥0) → E → Score2 (S.pred (F (c.binary t)))
  zero t : x t 0 = 0
  dist_sq t y z : dist (x t y) (x t z) ^ 2 = (c.binary t).duration * dist y z ^ 2
  orth s t y z :
    dist ((S.rankCyl _).mapScore2 (x s y)) ((S.rankLCyl _).mapScore2 (x t z)) ^ 2 =
      (c.binary s).duration * ‖y‖^2 + (c.binary t).duration * ‖z‖^2
  swap t y :
    (((S.rankCyl _).mapScore2 (x t y)).pairLaw
      ((S.rankLCyl _).mapScore2 (x t y)).toScore).map (fun p => p.1 - p.2) =
        gaussianReal 0 (2 * ((c.binary t).duration * ‖y‖^2)).toNNReal
  combine s t :
    ∃ e : F.Iso ((c.binary s).tensor (c.binary t)) (c.binary (s+t)),
      ∀ y, (S.rankIso ((F.mul _ _).trans e.toIsoA)).mapScore2
        ((S.rankCyl _).mapScore2 (x s y) + (S.rankLCyl _).mapScore2 (x t y)) = x (s+t) y
  invariant t y a (m : (c.binary t).Mat (c.binary t)) :
    Live m → S.map (F.map _ _ m) ((x t y).ge a) ≤ (x t y).ge a

/-- Existence of a beam in a spectator wire system in a complete extension. -/
@[expose] public def Luminous [Abel C] [Measured C]
    (F : Frame c C) (E : Type) [NormedAddCommGroup E] : Prop :=
  ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D)
    (_ : LengthComplete D) (_ : TensorMeasured D)
    (G : TFun C D), G.Scales 1 ∧ ∃ (H : D), ∃ h,
      Nonempty (Beam F E (((WireSys.ofCategory D).spectate H h).pull G))

end OAI.ArithmeticGeometry.Langlands.LAND
