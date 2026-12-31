module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Pair
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Split
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.Score.ConstLaw
import OAI.NumberTheory.Langlands.Score2.Gaussian
import OAI.NumberTheory.Langlands.MeterBiscore

/-! # Foam cones -/

public section

open ProbabilityTheory

namespace OAI.ArithmeticGeometry.Langlands.FoamSpray

open NumberTheory.Langlands

variable {Γ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  (F : FoamSpray Γ C) (S : WireSys C) [S.Complete] [S.Independent] {A : Γ}

theorem square_zero : F.Square S (A := A) (fun _ => 0) := by
  intro n
  apply Score2.toScore_injective
  simp

theorem foam_zero (hS : S.mass = len C) (A : Γ) : F.Foam S (A := A) 0 where
  roots := ⟨_, rfl, F.square_zero S⟩
  gauss := by simp [Score.law_zero, S.rk_top, hS, F.dim]
  split := by
    rw [F.split_iff S hS]
    simp_rw [← Meter.biscore_splits]
    exact Biscore.respects_zero _

variable {F S}

theorem Square.add {x y} (hx : F.Square S (A := A) x) (hy : F.Square S y) :
    F.Square S (fun n => x n + y n) := by
  intro n
  beta_reduce
  rw [IndepPair.tensor2_add, ← hx n, ← hy n]
  apply Score2.toScore_injective
  exact RankHom.mapScore_add _ _ _

theorem Square.scale {x} (hx : F.Square S (A := A) x) (t : ℝ) :
    F.Square S (fun n => (x n).scale t) := by
  intro n
  beta_reduce
  rw [IndepPair.tensor2_scale, ← hx n]
  apply Score2.toScore_injective
  exact RankHom.mapScore_scale _ _ _

variable (hS : S.mass = len C)
include hS

theorem Foam.add {x y} (hx : F.Foam S (A := A) x) (hy : F.Foam S y) :
    F.Foam S (x + y) where
  roots := by
    obtain ⟨_, rfl, hx'⟩ := hx.roots
    obtain ⟨_, rfl, hy'⟩ := hy.roots
    exact ⟨_, rfl, hx'.add hy'⟩
  gauss := by
    have law := ((x.realizes_fst y).add (x.realizes_snd y)).law
    have lp := (hx.pairLaw hy).map_linear 1 1
    simp only [one_mul] at lp
    rw [Score.law_pairGrid, lp] at law
    exact Score2.law_eq_gaussian
      (by rw [Score2.toScore_add, law]; infer_instance)
      (by rw [Score.mean, Score2.toScore_add, law]; simp)
  split := by
    have a := hx.split
    have b := hy.split
    rw [F.split_iff S hS] at a b ⊢
    simp_rw [← Meter.biscore_splits] at a b ⊢
    exact Biscore.Respects.add a b

theorem Foam.scale {x} (hx : F.Foam S (A := A) x) (t : ℝ) :
    F.Foam S (x.scale t) where
  roots := by
    obtain ⟨_, rfl, hx'⟩ := hx.roots
    exact ⟨_, rfl, hx'.scale t⟩
  gauss := by
    have law := (x.realizes.scale_max t).law
    rw [Score.law_grid, hx.gauss, gaussianReal_map_const_mul, mul_zero] at law
    exact Score2.law_eq_gaussian
      (by rw [Score2.toScore_scale, law]; infer_instance)
      (by rw [Score.mean, Score2.toScore_scale, law]; simp)
  split := by
    have a := hx.split
    rw [F.split_iff S hS] at a ⊢
    simp_rw [← Meter.biscore_splits] at a ⊢
    exact Biscore.Respects.scale a t

end OAI.ArithmeticGeometry.Langlands.FoamSpray
