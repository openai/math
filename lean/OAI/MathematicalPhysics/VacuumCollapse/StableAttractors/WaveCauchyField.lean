module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore

-- internal

/-!
# Finite products and complex fields on the torus

Sobolev bounds (elementary constants, not intended sharp).
For complex scalar fields, the norm on the torus can also be
compared to the scale norm directly on complex Fourier coefficients
(up to a factor 2 either way): see `Torus.Bd.fc`,
`HScale.Bd.torus_complex`. Used in `Cauchy.Bridge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

namespace Torus

variable {d : ℕ} {s r q : ℝ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : X d → E} {g : X d → F}

theorem Bd.clm_le (h : Bd s f r) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ q) :
    Bd s (fun x => L (f x)) (q * r) :=
  (h.clm L).mono (mul_le_mul_of_nonneg_right hL h.nonneg)

theorem Bd.clm_unit (h : Bd s f r) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Bd s (fun x => L (f x)) r := by simpa only [one_mul] using h.clm_le L hL

section

theorem Bd.prod (h : Bd s f r) (k : Bd s g q) : Bd s (fun x => (f x, g x)) (r + q) := by
  have h₁ := h.clm_unit _ (ContinuousLinearMap.norm_inl_le_one ℝ E F)
  have h₂ := k.clm_unit _ (ContinuousLinearMap.norm_inr_le_one ℝ E F)
  simpa [Pi.add_def] using h₁.add h₂

variable {u : X d → E × F}

theorem Bd.fst (h : Bd s u r) : Bd s (fun x => (u x).1) r :=
  h.clm_unit _ (ContinuousLinearMap.norm_fst_le ℝ E F)

theorem Bd.snd (h : Bd s u r) : Bd s (fun x => (u x).2) r :=
  h.clm_unit _ (ContinuousLinearMap.norm_snd_le ℝ E F)

theorem Has.prod (h : Has s f) (k : Has s g) : Has s (fun x => (f x, g x)) :=
  (h.bd.prod k.bd).has

theorem Has.fst (h : Has s u) : Has s (fun x => (u x).1) := h.bd.fst.has

theorem Has.snd (h : Has s u) : Has s (fun x => (u x).2) := h.bd.snd.has

end

section
variable {ι : Type} [Fintype ι] {G : ι → Type}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] {u : X d → ∀ i, G i}

theorem Bd.apply (h : Bd s u r) (i : ι) : Bd s (fun x => u x i) r :=
  h.clm_unit (.proj i) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => (norm_le_pi_norm x i).trans (one_mul ‖x‖).ge)

theorem Has.apply (h : Has s u) (i : ι) : Has s (fun x => u x i) := (h.bd.apply i).has

theorem bd_pi {b : ι → ℝ} (h : ∀ i, Bd s (fun x => u x i) (b i)) :
    Bd s u (∑ i, b i) := by
  classical
  let L (i) : G i →L[ℝ] (∀ i, G i) := ContinuousLinearMap.single ℝ G i
  have hL (i) : ‖L i‖ ≤ 1 := ContinuousLinearMap.norm_single_le_one ..
  have he : ∑ i, (fun x => L i (u x i)) = u := by
    funext x
    rw [Finset.sum_apply]
    exact Finset.univ_sum_single _
  exact he ▸ bd_sum (fun i _ => (h i).clm_unit (L i) (hL i))

theorem bd_pi' (h : ∀ i, Bd s (fun x => u x i) r) :
    Bd s u (Fintype.card ι * r) := by simpa using bd_pi h

theorem has_pi (h : ∀ i, Has s (fun x => u x i)) : Has s u :=
  (bd_pi (fun i => (h i).bd)).has

end

/-! ## Complex scalar fields -/

variable {u : X d → ℂ}

theorem Bd.re (h : Bd s u r) : Bd s (fun x => (u x).re) r :=
  h.clm_unit _ Complex.reCLM_norm.le

theorem Bd.im (h : Bd s u r) : Bd s (fun x => (u x).im) r :=
  h.clm_unit _ Complex.imCLM_norm.le

theorem Bd.ofReal {v : X d → ℝ} (h : Bd s v r) : Bd s (fun x => (v x : ℂ)) r :=
  h.clm_unit _ Complex.ofRealCLM_norm.le

theorem bd_complex (hr : Bd s (fun x => (u x).re) r) (hi : Bd s (fun x => (u x).im) q) :
    Bd s u (r + q) := by
  let L : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by
    change ‖Complex.I * z‖ ≤ _
    simp)
  have he : (fun x => ((u x).re : ℂ)) + (fun x => L ↑(u x).im) = u := by
    funext x
    change _ + Complex.I * _ = _
    rw [mul_comm]
    exact Complex.re_add_im _
  exact he ▸ hr.ofReal.add (hi.ofReal.clm_unit L hL)

/-! ## Comparison with Fourier norms -/

theorem fc_re_im (hc : Continuous u) :
    fc u = fcr (fun x => (u x).re) + Complex.I • fcr (fun x => (u x).im) := /-impl-/ by
  have cr : Continuous (fun x => ((u x).re : ℂ)) := by fun_prop
  have ci : Continuous (fun x => Complex.I * (u x).im) := by fun_prop
  rw [fcr, fcr, ← fc_const_mul, ← fc_add (integrable_μ cr) (integrable_μ ci)]
  congr 1
  funext x
  rw [mul_comm, Complex.re_add_im]

theorem Bd.fc (h : Bd s u r) : (tor d).Bd s (fc u) (2*r) := /-impl-/ by
  rw [fc_re_im h.has.cont, two_mul]
  exact h.re.fcr.add (by simpa using h.im.fcr.smul Complex.I)

theorem Has.fc (h : Has s u) : (tor d).Has s (fc u) := /-impl-/
  h.bd.fc.has

open scoped ComplexConjugate

theorem fcr_re (hc : Continuous u) :
    fcr (fun x => (u x).re) = (2 : ℂ)⁻¹ • (fc u + conjD (fc u)) := /-impl-/ by
  have hc' : Continuous (fun x => conj (u x)) := by fun_prop
  rw [← fc_conj, ← fc_add (integrable_μ hc) (integrable_μ hc'), ← fc_const_mul, fcr]
  congr 1
  funext x
  rw [mul_comm, ← div_eq_mul_inv, ← Complex.re_eq_add_conj]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.torus_re (h : (tor d).Bd s (fc u) r)
    (hp : Per u) (hc : Continuous u) : Torus.Bd s (fun x => (u x).re) r := /-impl-/ by
  have h' : (tor d).Bd s (conjD (fc u)) r := h.bar
  have hb : (tor d).Bd s (fcr (fun x => (u x).re)) r := by
    rw [fcr_re hc]
    refine ((h.add h').smul _).mono ?_
    rw [norm_inv, Complex.norm_ofNat]
    exact le_of_eq (by ring)
  exact hb.torus_real (fun x k => congrArg _ (hp x k)) (by fun_prop)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.torus_im (h : (tor d).Bd s (fc u) r)
    (hp : Per u) (hc : Continuous u) : Torus.Bd s (fun x => (u x).im) r := /-impl-/ by
  have hb : (tor d).Bd s (fc (fun x => -Complex.I * u x)) r := by
    rw [fc_const_mul]
    simpa using h.smul (-Complex.I)
  simpa using hb.torus_re (fun x k => by simp only [hp x k]) (by fun_prop)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.torus_complex (h : (tor d).Bd s (fc u) r)
    (hp : Per u) (hc : Continuous u) : Torus.Bd s u (2*r) := /-impl-/ by
  rw [two_mul]
  exact bd_complex (h.torus_re hp hc) (h.torus_im hp hc)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Has.torus_complex (h : (tor d).Has s (fc u))
    (hp : Per u) (hc : Continuous u) : Torus.Has s u := /-impl-/
  (h.bd.torus_complex hp hc).has

end Torus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
