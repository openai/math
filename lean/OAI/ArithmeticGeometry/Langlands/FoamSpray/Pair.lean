module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
public import OAI.NumberTheory.Langlands.GaussianDefs
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ChainSubgaussian
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score2.Gaussian

/-!
# Joint Gaussian law for two Foam flags

Immediate from the dyadic witness and the Gaussian square-chain lemma.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.FoamSpray

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory ProbabilityTheory

variable {Γ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  {F : FoamSpray Γ C} {S : WireSys C} [S.Complete] [S.Independent] {A : Γ}

theorem Square.squareChain_pairLaw {x y} (hx : F.Square S (A := A) x)
    (hy : F.Square S (A := A) y) :
    SquareChain (fun n => (x n).pairLaw (y n)) := by
  intro n
  dsimp only
  rw [convOrZero_eq_conv, ← hx n, ← hy n, RankHom.toScore_mapScore2, RankHom.toScore_mapScore2,
    RankHom.pairLaw_mapScore, S.rankIso_scale, ENNReal.ofReal_one, one_smul,
    IndepPair.toScore_tensor2, IndepPair.toScore_tensor2, IndepPair.pairLaw_tensor]
  rfl

variable {x y : Score2 (S.pred (F.rep 0 A))}

theorem Foam.mean (hx : F.Foam S x) : x.mean = 0 := by
  simp [Score.mean, hx.gauss]

theorem Foam.mass (hx : F.Foam S x) (n : ℕ) : S.mass (F.rep n A) = 1 := by
  induction n with
  | zero =>
    rw [← S.rk_top, ← x.toScore.law_real_univ, hx.gauss, probReal_univ]
  | succ n ih =>
    have h := (S.rankIso ((F.square n).app A)).rk_apply ⊤
    rw [map_top, S.rankIso_scale, one_mul, S.rk_top, S.rk_top, ih] at h
    have e := h.trans (S.mass_tensor (F.rep (n+1) A) (F.rep (n+1) A))
    nlinarith [S.mass_nonneg (F.rep (n+1) A)]

theorem Foam.pairLaw (hx : F.Foam S x) (hy : F.Foam S y) :
    GaussianPair (x.pairLaw y) (dist x 0 ^ 2) (dist y 0 ^ 2) (pairing x y) := by
  refine Score2.gaussianPair ?_ hx.mean hy.mean
  obtain ⟨f, rfl, hf⟩ := hx.roots
  obtain ⟨g, rfl, hg⟩ := hy.roots
  have h := hx.gauss
  have k := hy.gauss
  rw [((f 0).realizes_fst (g 0)).law, Score.law_pairGrid] at h
  rw [((f 0).realizes_snd (g 0)).law, Score.law_pairGrid] at k
  refine (hf.squareChain_pairLaw hg).isGaussian_pair ?_ h k 0
  intro n
  constructor
  rw [← ofReal_measureReal, Score.pairLaw_real_univ, S.rk_top, hx.mass,
    ENNReal.ofReal_one]

end OAI.ArithmeticGeometry.Langlands.FoamSpray
