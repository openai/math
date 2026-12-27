module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.PairPath
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextMorphisms
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Integral lift of Weil on periods

Specialize the [pairing of paths](Biext/PairPath.lean) to two loops at the origin.
This gives the characteristic number by frames on the period square;
it's characterized here by all the induced Weil pairings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

variable {K : Type} [Field K] [Algebra K ℂ] {G H : GS K}
open scoped Analytic unitInterval

/-- Endpoint on complex points. -/
def GS.bettiEnd (G : GS K) (n : ℕ) : G.betti →+ G.pts ℂ where
  toFun x := G.expOver ℂ ((n : ℂ)⁻¹ • (x : G.LieOver ℂ))
  map_zero' := by simp
  map_add' := by simp

lemma GS.n_bettiEnd (G : GS K) (n : ℕ) (x : G.betti) :
    n • G.bettiEnd n x = 0 :=
  ((G.bc (algebraMap K ℂ)).latticeToNTors n x).property

namespace Biext
open EdgePaths

private def loop (x : G.betti) (t : I) : G.pts ℂ :=
  G.expOver ℂ (((t : ℝ) : ℂ) • (x : G.LieOver ℂ))

@[simp] private lemma loop_zero (x : G.betti) : loop x 0 = 0 := by simp [loop]
@[simp] private lemma loop_one (x : G.betti) : loop x 1 = 0 := by
  simp [loop]; exact x.property

private lemma loop_div (x : G.betti) (n : ℕ) [NeZero n] (t : I) :
    (n : ℤ) • loop x (shrink n t) = loop x t := by
  rw [natCast_zsmul, loop, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul]
  have e : (n : ℂ) * ((t : ℝ) / n : ℂ) = (t : ℝ) := by field_simp [NeZero.ne (n : ℂ)]
  simp [shrink, loop, e]

private lemma loop_end (x : G.betti) (n : ℕ) [NeZero n] :
    loop x (shrink n 1) = G.bettiEnd n x := by
  simp [loop, shrink]; rfl

variable [G.IsSmooth] [H.IsSmooth]

private lemma loop_cont (x : G.betti) : Continuous (loop x) :=
  (G.continuous_expOver (K := ℂ)).comp (by fun_prop)

variable (P : Biext G H)
local notation "f" => algebraMap K ℂ

private def periods (x : G.betti) (y : H.betti) : P.EdgePaths f where
  x t := (P.obj f).v.zero (loop x t)
  y t := (P.obj f).h.zero (loop y t)
  continuous_x := (P.vzero.continuous_app f).comp (loop_cont x)
  continuous_y := (P.hzero.continuous_app f).comp (loop_cont y)
  snd := by simp
  fst := by simp
  corner := by simp [(P.obj f).zero_eq]
  x_zero := by simp [(P.obj f).zero_eq]
  y_zero := by simp [(P.obj f).zero_eq]
  x_div n _ t := by rw [FrameGrid.hmul_vzero, loop_div]
  y_div n _ t := by rw [FrameGrid.vmul_hzero, loop_div]

lemma exists_betti (x : G.betti) (y : H.betti) :
    ∃ z : ℤ, ∀ (n : ℕ) [NeZero n],
      Complex.exp (2 * Real.pi * Complex.I / n) ^ z =
        (P.weil f n (G.bettiEnd n x) (H.bettiEnd n y)).val := by
  obtain ⟨z, hz⟩ := (P.periods x y).integral
  refine ⟨z, fun n _ => ?_⟩
  rw [hz]
  simp only [periods, loop_end]
  rw [(P.isCross_weil (G.n_bettiEnd n x) (H.n_bettiEnd n y)).cross]

local notation "root("n")" => Complex.exp (2 * Real.pi * Complex.I / (n : ℕ))

private lemma see_eq {z z' : ℤ}
    (h : ∀ (n : ℕ) [NeZero n], root(n)^z = root(n)^z') : z = z' := by
  let n := (z-z').natAbs + 1
  rw [← sub_eq_zero]
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := n) ?_ (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  apply ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).zpow_eq_one_iff_dvd _).mp
  rw [zpow_sub₀ (Complex.exp_ne_zero _), h, div_self]
  exact zpow_ne_zero _ (Complex.exp_ne_zero _)

private def valB (x : G.betti) (y : H.betti) : ℤ :=
  (P.exists_betti x y).choose

private lemma evalB (x : G.betti) (y : H.betti) (n : ℕ) [NeZero n] :
    root(n) ^ P.valB x y = (P.weil f n (G.bettiEnd n x) (H.bettiEnd n y)).val :=
  (P.exists_betti x y).choose_spec _

private lemma valB_left (x x' : G.betti) (y : H.betti) :
    P.valB (x+x') y = P.valB x y + P.valB x' y := by
  refine see_eq fun n _ => ?_
  rw [zpow_add₀ (Complex.exp_ne_zero _), evalB, evalB, evalB, map_add,
    weil_add_left _ (G.n_bettiEnd ..) (G.n_bettiEnd ..) (H.n_bettiEnd ..)]
  rfl

private lemma valB_right (x : G.betti) (y y' : H.betti) :
    P.valB x (y+y') = P.valB x y + P.valB x y' := by
  refine see_eq fun n _ => ?_
  rw [zpow_add₀ (Complex.exp_ne_zero _), evalB, evalB, evalB, map_add,
    weil_add_right _ (G.n_bettiEnd ..) (H.n_bettiEnd ..) (H.n_bettiEnd ..)]
  rfl

/-- Betti pairing, in Weil order and sign. -/
@[no_expose] def betti : G.betti →ₗ[ℤ] H.betti →ₗ[ℤ] ℤ :=
  (AddMonoidHom.mk'
    (fun x => (AddMonoidHom.mk' (P.valB x) (P.valB_right x)).toIntLinearMap)
    (fun _ _ => LinearMap.ext fun _ => P.valB_left ..)).toIntLinearMap

lemma exp_betti (x : G.betti) (y : H.betti) (n : ℕ) [NeZero n] :
    root(n) ^ P.betti x y = (P.weil f n (G.bettiEnd n x) (H.bettiEnd n y)).val :=
  P.evalB x y n

end Biext

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
