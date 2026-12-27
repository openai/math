module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Projected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI

/-!
# The four derivatives

What it means to have our formula; base-change consequence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common

def scale (v h : ℝ) := 8 * v^4 * h / 121

lemma scale_pos {v h} (hv : 0 < v) (hh : 0 < h) : 0 < scale v h := by unfold scale; positivity

def product (F : Five → ℂ → ℂ) (j : Five) (s : ℂ) :=
  ∏ i ∈ Finset.univ.erase j, F i s

theorem jets {F : Five → ℂ → ℂ} {v h : ℝ}
    (entire : ∀ i, Differentiable ℂ (F i))
    (ctr : F 0 1 = 0)
    (der : deriv (F 0) 1 = (v:ℂ) * h)
    (non : ∀ i, i ≠ 0 → F i 1 = c i * v)
    (nz : ∀ i, i ≠ 0 → F i 1 ≠ 0)
    {j} (hj : j ≠ 0) :
    product F j 1 = 0 ∧ deriv (product F j) 1 = scale v h * d j := by
  have factor : (fun s => product F j s * F j s) = fun s => product F 0 s * F 0 s := by
    funext s
    simp [product,Finset.prod_erase_mul]
  have e (i) : Differentiable ℂ (product F i) :=
    Differentiable.fun_finsetProd fun _ _ => entire _
  have pc : product F j 1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) ctr
  have p0 : product F 0 1 = 80/121 * (v:ℂ)^4 := by
    rw [product]
    refine (Finset.prod_congr rfl (fun i hi => non i (Finset.mem_erase.mp hi).1)).trans ?_
    rw [Finset.prod_mul_distrib,prod_c,Finset.prod_const]
    rfl
  have t := congrArg (fun f : ℂ → ℂ => deriv f 1) factor
  rw [deriv_fun_mul (e _ _) (entire _ _),deriv_fun_mul (e _ _) (entire _ _),
    pc,ctr,der,p0,zero_mul,add_zero,mul_zero,zero_add] at t
  refine ⟨pc,mul_right_cancel₀ (nz j hj) ?_⟩
  rw [t,non _ hj,scale]
  push_cast
  linear_combination -(8 * (v:ℂ)^5 * h / 121) * c_times hj

attribute [local instance] qAlg

lemma embedding : Nonempty (H →ₐ[ℚ] AlgebraicClosure ℚ) :=
  ⟨IsAlgClosed.lift⟩

variable (ι : H →ₐ[ℚ] AlgebraicClosure ℚ)

abbrev rep (j : Five) : Representation ℂ (GalAbs ℚ) ℂ :=
  (Representation.line (omega ^ j.val)).pull (GalAbs.quotient ι).toMonoidHom

/-- Entire continuation of the Euler product. Here f is uncentered:
the derivative point of interest is s=1. -/
def Continues (f L : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 3/2 < s.re → f s = L (s-1)

/-- Formula and conclusions on the derivatives. -/
def Four (A : AV ℚ) (v h : ℝ) : Prop :=
  ∃ F : Five → ℂ → ℂ,
    (∀ j, Continues (F j) (A.twistEuler 1 (rep ι j)).L) ∧
    (∀ j, j ≠ 0 → F j 1 = 0 ∧ deriv (F j) 1 = scale v h * d j) ∧
    F 0 1 = 80/121 * (v:ℂ)^4 ∧
    Phase (fun j => deriv (F j) 1)

variable {ι} {E : AV ℚ}

open Filter

theorem Continues.hasLead {f : ℂ → ℂ}
    (c0 : Continues f E.euler.L) (h : f 1 ≠ 0) :
    HasLead E.euler.L 0 (f 1) := by
  let u := fun z => f (z+1)
  have eu (z : ℂ) (hz : 1/2 < z.re) : u z = E.euler.L z := by
    simpa using c0.2 (z+1) (by simp; linarith)
  have au (z : ℂ) : AnalyticAt ℂ u z :=
    (c0.1.analyticAt _).comp (analyticAt_id.fun_add analyticAt_const)
  refine ⟨u, fun z hz => ⟨au z,?_⟩, fun z hz => by rw [eu z hz,zpow_zero,one_mul], by simp [u]⟩
  rcases hz with hz|rfl
  · obtain ⟨g,hg⟩ := P7.av_log E
    suffices u z = Complex.exp (g z) by rw [this]; exact Complex.exp_ne_zero _
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (g := fun z => Complex.exp (g z))
      (fun z _ => au z) (fun z hz => (hg.analytic z hz).cexp)
      (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
      (z₀ := 1) (by simp) ?_ hz
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1/2 < (1:ℂ).re))] with z hz
    exact (eu z hz).trans (hg.exp_eq hz).symm
  · simpa [u]

theorem Four.hasLead {v h : ℝ} (p : Four ι E v h) (hv : 0 < v) :
    HasLead E.euler.L 0 (80/121 * (v:ℂ)^4) := by
  obtain ⟨F,con,-,zero,-⟩ := p
  have e : rep ι 0 = Representation.trivial ℂ _ ℂ := by
    ext g
    simp [rep]
  specialize con 0
  rw [e, AV.twistEuler_one_trivial] at con
  rw [← zero]
  refine con.hasLead ?_
  rw [zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast hv.ne'))

private lemma over_L [NumberField H] [Places H] (s : ℂ) (hs : 1/2 < s.re) :
    ((E.bc (algebraMap ℚ H)).euler.L s) =
      (E.traceKernel H).euler.L s * E.euler.L s := by
  have hz : -1/2+1 < s.re := by linarith
  have h := (E.traceKernel_isogenous H).euler_eq.symm
  have e := ((E.bc (algebraMap ℚ H)).res_L ℚ (s := s+1) (by simp; linarith)).symm
  unfold AV.L at e
  rw [add_sub_cancel_right, h] at e
  rw [e]
  change (((E.traceKernel H).toGS.prod E.toGS).euler.L s) = _
  rw [GS.euler_prod]
  exact (E.traceKernel H).eulerCompatible.good.L_mul E.eulerCompatible.good hz

theorem Four.over_lead [NumberField H] [Places H] {v h : ℝ}
    (p : Four ι (E.traceKernel H) v h) (hv : 0 < v)
    (l : HasLead E.euler.L 1 ((v:ℂ) * h)) :
    HasLead (E.bc (algebraMap ℚ H)).euler.L 1 (80/121 * (v:ℂ)^5 * h) := by
  rw [show 80/121 * (v:ℂ)^5 * h = (80/121 * (v:ℂ)^4) * (v * h) by ring]
  exact ((p.hasLead hv).mul l).congr fun s hs => (over_L s hs).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
