module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.Formulation
public import OAI.MathematicalPhysics.NavierStokes.Kato.Persistence
import OAI.MathematicalPhysics.NavierStokes.WholeSpace.KernelEquation

/-!
# The L⁶ kernel characterization and critical lifespan

Positive-lag spatial convolutions are independent of representatives.
Consequently the two L⁶-valued terms in the intrinsic equation are
determined almost everywhere in time, which suffices for the Volterra
integral. This identifies the equations on closed terminal intervals
and hence identifies their maximal lifespans.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Analysis.VectorCalculus Analysis.HeatKernel BoundedMild
open Set _root_.MeasureTheory

variable {τ ν b : ℝ}

theorem heatLp_three_six_agreement (ht : 0 < τ) (a : CriticalVelocity) :
    heatLp 3 6 τ a =ᵐ[volume] fun x => ∫ y, gaussian τ y • a (x - y) := by
  have h := heatLp_ae (p := 3) (q := 6) (z := τ) (by norm_num) ht a
  rw [heat, ite_eq_right ht.ne'] at h
  rw [gaussian_eq_kernel]
  exact h

theorem quadraticConvolution_agreement (ht : 0 < τ) (v : RegularizedVelocity) :
    stokesLp 3 6 τ (outerLp
      6 6 3 ℝ v v) =ᵐ[volume] quadraticConvolution τ v := by
  have h := stokesLp_ae (p := 3) (q := 6) (z := τ)
    (by norm_num) ht (outerLp 6 6 3 ℝ v v)
  rw [stokes_congr (z := τ) ht
    (outerLp_ae (p := 6)
    (q := 6) (r := 3) Kato.triple_six.square v v)] at h
  refine h.trans (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  exact (oseen_quadratic τ y (v (x - y))).symm

theorem critical_mild_iff (hν : 0 < ν) (a : CriticalVelocity) (v : ℝ → RegularizedVelocity) :
    IsCriticalMildSolution ν a b v ↔ Kato.Solves ν a b v := by
  let R := fun t s => stokesLp 3 6 (ν * (t - s))
    (outerProductLp volume 3 3 6 6 3 ℝ (v s) (v s))
  have hs (t s : ℝ) (hst : s < t) :
      R t s =ᵐ[volume] quadraticConvolution (ν * (t - s)) (v s) :=
    quadraticConvolution_agreement (mul_pos hν (sub_pos.mpr hst)) _
  constructor
  · intro h
    refine ⟨h.continuous, h.initial, fun t ht => ?_⟩
    obtain ⟨free, source, hf, hg, _, eq⟩ := h.duhamel t ht
    have hfree : free = heatLp 3 6 (ν * t) a :=
      Lp.ext (hf.trans (heatLp_three_six_agreement (mul_pos hν ht.1) a).symm)
    have hin : (∫ s in 0..t, source s) = ∫ s in 0..t, R t s := by
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_le ht.1.le]
      exact fun s hst => Lp.ext ((hg s hst).trans (hs _ _ hst.2).symm)
    rw [eq, hin, hfree, intervalIntegral.integral_neg, sub_eq_add_neg]
  · intro h
    refine ⟨h.cont, h.vanishes, fun t ht => ⟨_, R t,
      heatLp_three_six_agreement (mul_pos hν ht.1) a, fun s hst => hs t s hst.2, ?_, ?_⟩⟩
    · have hi : IntervalIntegrable (fun s => -R t s) volume 0 t :=
        (h.valid hν).integ ⟨ht.1.le, ht.2⟩
      have hh : IntervalIntegrable (fun s => - -R t s) volume 0 t := hi.neg
      simpa only [neg_neg] using hh
    · rw [h.eqn t ht, intervalIntegral.integral_neg, sub_eq_add_neg]

theorem maximal_critical_evolution (hν : 0 < ν) {a : CriticalVelocity}
    (ha : DivergenceFree a) :
    IsMaximalCriticalEvolution ν a (Kato.life ν a) (Kato.sol ν a) (Kato.vel ν a) where
  positive := Kato.life_pos hν a
  solves _ hb := (critical_mild_iff hν _ _).mpr (Kato.solves hν hb)
  maximal _ _ hw := by
    have h := (critical_mild_iff hν _ _).mp hw
    exact ⟨h.lt_life hν, h.unique hν (Kato.solves hν (h.lt_life hν))⟩
  represents _ := Kato.vel_ae hν
  classical := ⟨_, fun _ ht hl => solvesClassicallyAt
    (Kato.smoothFlowAt hν ((divergenceFree_iff _).mp ha) ht hl)⟩
  trajectory := ⟨Kato.toThree ν a (Kato.sol ν a), Kato.three_zero ..,
    fun _ hb => (Kato.solves hν hb).three_cont hν,
    fun _ ht hl => (Kato.solves hν hl).three_ae hν ⟨ht, le_rfl⟩⟩

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
