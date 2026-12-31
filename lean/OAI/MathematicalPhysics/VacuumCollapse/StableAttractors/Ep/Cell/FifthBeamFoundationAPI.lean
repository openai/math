module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamAcc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PDEKit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

-- internal

/-!
# Foundation coefficients

Cap bounds for the frozen wave coefficients, and identification
of the undisturbed complexified linearization with the
corresponding wave operator `L0`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
public section

open Fifth ER

variable [Epoch]

@[expose] section
variable [Cur]

abbrev bgWave := frozenStar.eWave g0

/-- Foundation linearized operator on displacement, Eulerian. -/
def L0 : CTenF → CTenF := fun h x =>
  pds [0, 0] h x - (bgWave x).acc h x

def bgInv (x : X 4) : Ten ℂ := fun i => invTen (g0 x) i
def bgNorm (x : X 4) : ℂ := normalizer (g0 x)

end

variable [BeamOK]

theorem principal_band (c : ℋ Cell) :
    (view c).Band 0 z 0 (fun x => (wp (g0 x)).ell) := /-impl-/ by
  have : PDEKit := BeamOK.conditions.pde
  have h := PDEKit.wp.restrict (view_sub c)
  refine .pi (fun i => .pi fun j => ?_)
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Wave.WP.ell, Fin.cons_zero, Fin.cons_succ, X.cons_zero, X.cons_succ]
  · exact (View.Band.const (K.const_bd _)).restrict (fun _ _ => ⟨trivial, .refl⟩)
  · exact (h.snd.eval _).neg
  · exact (h.snd.eval _).neg
  · exact ((h.fst.eval _).eval _).neg

theorem wave_band (c : ℋ Cell) :
    (view c).Band 0 z (4*z) (frozenStar.eWave g0) := /-impl-/ by
  have : PDEKit := BeamOK.conditions.pde
  exact PDEKit.nominal.restrict (view_sub c)

theorem bgInverse (x : ℋ (X 4)) :
    Ev (Raw.IsInv (baseInp x).g (bgInv x)) ∧ Ev (unpack (bgInv x) 0 0 * bgNorm x = 1) := /-impl-/ by
  have := BeamOK.book
  have ht : Ev (Temporal (unpack (g0 x))) := LowBook.temporal.mono fun h => h x
  constructor
  · evt [ht]; intro i j
    have h := congrArg Complex.ofReal (invTen_isInv_temporal ht i j)
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero] using! h
  · evt [ht]
    simpa only [Complex.ofReal_mul, Complex.ofReal_one] using!
      congrArg Complex.ofReal (mul_normalizer ht)

-- begin internal

section
open scoped ER.PolyRel.Tactic
omit [BeamOK]
variable [Cur] {x : X 4}

/-- Linearity of the wave output as we project to a real component. -/
private theorem linear_project (ht : Temporal (unpack (g0 x)))
    {h : CTenF} (hh : CAt 2 h x) (R : ℂ →L[ℝ] ℝ) (k : IdS) :
    (frozenStar.input g0 x).linF (invTen (g0 x)) (normalizer (g0 x))
      (fun i => R (jetC h x i)) k = R (L0 h x k) := by
  let L : Ten ℂ →L[ℝ] Ten ℝ := .pi (fun i => R.comp (.proj i))
  let f := fun y => L (h y)
  have he : (0 : Frozen).input f x = (fun i => R (jetC h x i)) := by
    funext i
    cases i with
    | g => rfl
    | p i j => exact congrFun (pds_clm L [i] (hh.lower (by simp))) j
    | q i j k => exact congrFun (pds_clm L [i, j] hh) k
    | data d =>
      change (0 : Frozen).data x d = R 0
      rw [map_zero]
      exact congrFun (congrFun Frozen.data_zero x) d
  rw [← he]
  change frozenStar.linF g0 f x k = L (L0 h x) k
  rw [Frozen.linF_eq_acc _ ht (hh.clm L), L0, map_sub]
  exact congrFun (congrArg₂ (· - ·) (pds_clm L [0, 0] hh) ((bgWave x).acc_clm R hh)) k

private theorem linear_coe (u : Inp ℝ) (k : IdS) :
    (baseInp x).linF (bgInv x) (bgNorm x) (fun i => (u i : ℂ)) k =
      ↑((frozenStar.input g0 x).linF (invTen (g0 x)) (normalizer (g0 x)) u k) := by
  symm
  polygraph Complex.ofRealHom

end

-- end internal

/-- The principal jet linearization is the complexified linear wave residual. -/
theorem linear_jet {x : ℋ (X 4)} {h : ℋ CTenF} (hh : Ev (CAt 2 h x)) :
    Ev ((baseInp x).linF (bgInv x) (bgNorm x) (jetC h x) = L0 h x) := /-impl-/ by
  have := BeamOK.book
  evt [LowBook.temporal, hh] with hT hh
  funext k
  have ht : Temporal (unpack (g0 x)) := hT x
  let p (R : ℂ →L[ℝ] ℝ) (i) := R (jetC h x i)
  have e : jetC h x =
      (fun i => (p Complex.reCLM i : ℂ)) + Complex.I • (fun i => (p Complex.imCLM i : ℂ)) := by
    funext i
    change _ = ↑(jetC h x i).re + Complex.I * ↑(jetC h x i).im
    rw [mul_comm, Complex.re_add_im]
  have hl := (baseInp x).linF_linear (bgInv x) (bgNorm x)
  rw [e, hl.map_add, hl.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    linear_coe, linear_coe]
  simp only [p, linear_project ht hh]
  rw [mul_comm]
  exact Complex.re_add_im _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
