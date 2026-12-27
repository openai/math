module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponentials and logarithms for smooth functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Stage

open Filter
open scoped Topology ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Stage X} {N : Stage Y} {x : X}
  {f g : X → ℂ}
variable {r : X → ℝ}


theorem SmoothAt.conj (hf : M.SmoothAt (Room ℂ) f x) :
    M.SmoothAt (Room ℂ) (fun x => conj (f x)) x :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

theorem Smooth.conj (hf : M.Smooth (Room ℂ) f) :
    M.Smooth (Room ℂ) (fun x => conj (f x)) :=
  fun x => (hf x).conj

theorem SmoothAt.dv_conj (hf : M.SmoothAt (Room ℂ) f x) (v : M.Tx x) :
    M.dv (fun x => conj (f x)) x v = conj (M.dv f x v) :=
  LinearMap.congr_fun (hf.dv_clm Complex.conjCLE.toContinuousLinearMap) v

theorem SmoothAt.ofReal (hr : M.SmoothAt (Room ℝ) r x) :
    M.SmoothAt (Room ℂ) (fun x => (r x : ℂ)) x :=
  hr.clm Complex.ofRealCLM

theorem Smooth.ofReal (hr : M.Smooth (Room ℝ) r) :
    M.Smooth (Room ℂ) (fun x => (r x : ℂ)) :=
  fun x => (hr x).ofReal

theorem SmoothAt.dv_ofReal (hr : M.SmoothAt (Room ℝ) r x) (v : M.Tx x) :
    M.dv (fun x => (r x : ℂ)) x v = (M.dv r x v : ℂ) :=
  LinearMap.congr_fun (hr.dv_clm Complex.ofRealCLM) v

theorem SmoothAt.re (hf : M.SmoothAt (Room ℂ) f x) :
    M.SmoothAt (Room ℝ) (fun x => (f x).re) x :=
  hf.clm Complex.reCLM

theorem Smooth.re (hf : M.Smooth (Room ℂ) f) :
    M.Smooth (Room ℝ) (fun x => (f x).re) :=
  fun x => (hf x).re

theorem SmoothAt.dv_re (hf : M.SmoothAt (Room ℂ) f x) (v : M.Tx x) :
    M.dv (fun x => (f x).re) x v = (M.dv f x v).re :=
  LinearMap.congr_fun (hf.dv_clm Complex.reCLM) v

theorem SmoothAt.im (hf : M.SmoothAt (Room ℂ) f x) :
    M.SmoothAt (Room ℝ) (fun x => (f x).im) x :=
  hf.clm Complex.imCLM

theorem Smooth.im (hf : M.Smooth (Room ℂ) f) :
    M.Smooth (Room ℝ) (fun x => (f x).im) :=
  fun x => (hf x).im

theorem SmoothAt.dv_im (hf : M.SmoothAt (Room ℂ) f x) (v : M.Tx x) :
    M.dv (fun x => (f x).im) x v = (M.dv f x v).im :=
  LinearMap.congr_fun (hf.dv_clm Complex.imCLM) v

theorem smooth_cexp : (Room ℂ).Smooth (Room ℂ) Complex.exp :=
  smooth_room_iff.mpr Complex.contDiff_exp

theorem SmoothAt.cexp (hf : M.SmoothAt (Room ℂ) f x) :
    M.SmoothAt (Room ℂ) (fun x => (f x).exp) x :=
  hf.trans smooth_cexp.smoothAt

theorem Smooth.cexp (hf : M.Smooth (Room ℂ) f) :
    M.Smooth (Room ℂ) (fun x => (f x).exp) :=
  fun x => (hf x).cexp

theorem SmoothAt.dv_cexp (hf : M.SmoothAt (Room ℂ) f x) :
    M.dv (fun x => (f x).exp) x = (f x).exp • M.dv f x := by
  rw [hf.dv_chain smooth_cexp.smoothAt, (Complex.hasDerivAt_exp _).complexToReal_fderiv.fderiv]
  rfl

theorem smoothAt_clog {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (Room ℂ).SmoothAt (Room ℂ) Complex.log z := by
  apply smoothAt_room_iff.mpr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with y hy
  exact (Complex.contDiffAt_log hy).restrict_scalars ℝ

theorem SmoothAt.clog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ∈ Complex.slitPlane) :
    M.SmoothAt (Room ℂ) (fun x => (f x).log) x :=
  hf.trans (smoothAt_clog h)

theorem Smooth.clog (hf : M.Smooth (Room ℂ) f) (h : ∀ x, f x ∈ Complex.slitPlane) :
    M.Smooth (Room ℂ) (fun x => (f x).log) :=
  fun x => (hf x).clog (h x)

theorem SmoothAt.dv_clog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ∈ Complex.slitPlane) :
    M.dv (fun x => (f x).log) x = (f x)⁻¹ • M.dv f x := by
  rw [hf.dv_chain (smoothAt_clog h), (Complex.hasDerivAt_log h).complexToReal_fderiv.fderiv]
  rfl

/-- A continuous logarithm of a smooth function is smooth. -/
theorem SmoothAt.of_cexp {g : X → ℂ} (hf : M.SmoothAt (Room ℂ) f x)
    (hc : ContinuousAt g x) (he : ∀ᶠ y in 𝓝 x, (g y).exp = f y) :
    M.SmoothAt (Room ℂ) g x := by
  have h0 := he.self_of_nhds
  have hn : f x ≠ 0 := h0 ▸ Complex.exp_ne_zero _
  have hs := (hf.div (M.smoothAt_const _) hn).clog (by rw [div_self hn]; exact Complex.one_mem_slitPlane)
  refine (hs.add (M.smoothAt_const _ (c := g x))).congr ?_
  have hh : ContinuousAt (fun y => (g y - g x).im) x :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  filter_upwards [he, hh.eventually (Ioo_mem_nhds
    (a := -Real.pi) (b := Real.pi) (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))]
    with y hy h
  rw [← hy, ← h0, ← Complex.exp_sub, Complex.log_exp h.1 h.2.le, sub_add_cancel]

theorem SmoothAt.exists_clog (hf : M.SmoothAt (Room ℂ) f x) (h : f x ≠ 0) :
    ∃ g, M.SmoothAt (Room ℂ) g x ∧ ∀ᶠ y in 𝓝 x, Complex.exp (g y) = f y := by
  have hs := (hf.div (M.smoothAt_const _) h).clog
    (by rw [div_self h]; exact Complex.one_mem_slitPlane)
  refine ⟨_, hs.add (M.smoothAt_const _ (c := Complex.log (f x))), ?_⟩
  filter_upwards [hf.continuousAt.eventually (eventually_ne_nhds h)] with y hy
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hy h), Complex.exp_log h, div_mul_cancel₀ _ h]

theorem smooth_exp : (Room ℝ).Smooth (Room ℝ) Real.exp :=
  smooth_room_iff.mpr Real.contDiff_exp

theorem SmoothAt.exp (hr : M.SmoothAt (Room ℝ) r x) :
    M.SmoothAt (Room ℝ) (fun x => Real.exp (r x)) x :=
  hr.trans smooth_exp.smoothAt

theorem Smooth.exp (hr : M.Smooth (Room ℝ) r) :
    M.Smooth (Room ℝ) (fun x => Real.exp (r x)) :=
  fun x => (hr x).exp

theorem SmoothAt.dv_exp (hr : M.SmoothAt (Room ℝ) r x) :
    M.dv (fun x => Real.exp (r x)) x = Real.exp (r x) • M.dv r x := by
  rw [hr.dv_chain smooth_exp.smoothAt, (Real.hasDerivAt_exp _).hasFDerivAt.fderiv]
  ext v; exact mul_comm _ _

theorem smoothAt_log {z : ℝ} (hz : z ≠ 0) :
    (Room ℝ).SmoothAt (Room ℝ) Real.log z :=
  smoothAt_room_iff.mpr ((eventually_ne_nhds hz).mono fun _ => Real.contDiffAt_log.mpr)

theorem SmoothAt.log (hr : M.SmoothAt (Room ℝ) r x) (h : r x ≠ 0) :
    M.SmoothAt (Room ℝ) (fun x => Real.log (r x)) x :=
  hr.trans (smoothAt_log h)

theorem Smooth.log (hr : M.Smooth (Room ℝ) r) (h : ∀ x, r x ≠ 0) :
    M.Smooth (Room ℝ) (fun x => Real.log (r x)) :=
  fun x => (hr x).log (h x)

theorem SmoothAt.dv_log (hr : M.SmoothAt (Room ℝ) r x) (h : r x ≠ 0) :
    M.dv (fun x => Real.log (r x)) x = (r x)⁻¹ • M.dv r x := by
  rw [hr.dv_chain (smoothAt_log h), (Real.hasDerivAt_log h).hasFDerivAt.fderiv]
  ext v; exact mul_comm _ _

theorem SmoothAt.normSq (hf : M.SmoothAt (Room ℂ) f x) :
    M.SmoothAt (Room ℝ) (fun x => Complex.normSq (f x)) x := by
  refine (hf.mul hf.conj).re.congr (.of_forall fun y => ?_)
  simp only [Complex.mul_conj, Complex.ofReal_re]

theorem Smooth.normSq (hf : M.Smooth (Room ℂ) f) :
    M.Smooth (Room ℝ) (fun x => Complex.normSq (f x)) :=
  fun x => (hf x).normSq

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
