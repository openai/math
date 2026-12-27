module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Bochner
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
Subharmonic volume: restrict a harmonic metric to fixed columns;
formula for Laplacian of log determinant and the equality condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ
variable {z v : ℂ}

lemma an_det (A : M) : AnalyticAt ℂ det A := by
  rw [funext (fun x : M => x.det_apply')]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ =>
      (entryLinearMap ℂ ℂ (σ i) i).toContinuousLinearMap.analyticAt _)

private lemma det_deriv (A : M) :
    HasDerivAt (fun t : ℂ => (1 + t • A).det) A.trace 0 := by
  rw [funext (fun t : ℂ => det_one_add_smul t A)]
  generalize Polynomial.divX (Polynomial.divX (_ : Polynomial ℂ)) = p
  have t := hasDerivAt_id' (0:ℂ)
  simpa using! (((t.const_mul A.trace).const_add 1).add
    ((p.hasDerivAt 0).mul (t.pow 2)))

private lemma jet_log_one {f : ℂ → M} {d : M} (j : Jet z v f d) (e : f z = 1) :
    Jet z v (fun t => Real.log ‖(f t).det‖) d.trace.re := by
  let L := fun A : M => Complex.log A.det
  have a : AnalyticAt ℂ L 1 :=
    (analyticAt_clog (by simp : (1:M).det ∈ Complex.slitPlane)).comp (an_det _)
  have line : HasDerivAt (fun t : ℂ => 1 + t • d) d 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const d).const_add 1
  have hd := a.differentiableAt.hasFDerivAt
  have hdline : HasDerivAt (fun t : ℂ => L (1 + t • d)) d.trace 0 := by
    have h := (Complex.hasDerivAt_log
      (show ((fun t : ℂ => (1 + t • d).det) 0) ∈ Complex.slitPlane by simp)).comp 0 (det_deriv d)
    simpa [Function.comp_def,L] using h
  have hd' : HasFDerivAt L (fderiv ℂ L 1) ( (fun t : ℂ => 1 + t • d) 0) := by simpa using! hd
  have h := hd'.comp_hasDerivAt 0 line
  have tr := h.unique hdline
  have comp : HasFDerivAt L ((fderiv ℂ L 1).restrictScalars ℝ) (f z) :=
    by rw [e]; exact hd.restrictScalars ℝ
  have jf : Jet z v (fun t => L (f t)) d.trace := by
    rw [← tr,← j.der]
    exact jet_of_hasFDerivAt (a.restrictScalars.comp_of_eq j.an e)
      (comp.comp z j.an.differentiableAt.hasFDerivAt)
  exact jf.re.congr (Eventually.of_forall fun _ => Complex.log_re _)

lemma Jet.logdet {f : ℂ → M} {d : M} (j : Jet z v f d) (u : IsUnit (f z)) :
    Jet z v (fun t => Real.log ‖(f t).det‖) ((f z)⁻¹ * d).trace.re := by
  have q := jet_log_one (j.left (f z)⁻¹) (mat_inv_mul u)
  refine ((q.sub (jet_const (Real.log ‖((f z)⁻¹).det‖))).adjust (sub_zero _)).congr ?_
  have o : ∀ᶠ t in 𝓝 z, IsUnit (f t) :=
    j.an.continuousAt.eventually (Units.isOpen.mem_nhds u)
  filter_upwards [o] with t ht
  rw [det_mul,norm_mul,Real.log_mul
    (norm_ne_zero_iff.mpr (mat_det_unit (mat_inv_unit u)).ne_zero)
    (norm_ne_zero_iff.mpr (mat_det_unit ht).ne_zero),add_sub_cancel_left]

namespace Volume

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L : Matrix ι κ ℂ} {h g : Matrix ι ι ℂ}

def gram (L : Matrix ι κ ℂ) (h : M) := Lᴴ * h * L

def logVol (L : Matrix ι κ ℂ) (h : M) := Real.log ‖(gram L h).det‖

def proj (L : Matrix ι κ ℂ) (h : M) :=
  L * (gram L h)⁻¹ * Lᴴ * h

def Full (L : Matrix ι κ ℂ) : Prop := ∃ J, J * L = (1 : Matrix κ κ ℂ)

omit [DecidableEq ι] in
lemma pair_proj (hh : hᴴ = h) :
    Pair h (proj L h) (proj L h) := by
  have e : (gram L h)ᴴ = gram L h := by simp [gram,hh,Matrix.mul_assoc]
  simp [Pair,proj,conjTranspose_nonsing_inv,e,hh,Matrix.mul_assoc]

open scoped ComplexOrder in
lemma Full.unit (full : Full L) (hg : White h g) : IsUnit (gram L h) := by
  obtain ⟨J,e⟩ := full
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro ne
  obtain ⟨x,hx,z⟩ := exists_mulVec_eq_zero_iff.mpr ne
  have eq : gram L h = (g⁻¹ * L)ᴴ * (g⁻¹ * L) := by
    simp [gram,hg.met,Matrix.mul_assoc]
  rw [eq,conjTranspose_mul_self_mulVec_eq_zero, ← mulVec_mulVec] at z
  have k : L *ᵥ x = 0 := by rw [← mat_mulVec_inv hg.unit (L *ᵥ x),z,mulVec_zero]
  apply hx
  rw [← one_mulVec x,← e,← mulVec_mulVec,k,mulVec_zero]

omit [DecidableEq ι] in
lemma proj_span (u : IsUnit (gram L h)) : proj L h * L = L := by
  calc
    _ = L * ((gram L h)⁻¹ * gram L h) := by simp [gram,proj,Matrix.mul_assoc]
    _ = _ := by rw [mat_inv_mul u,Matrix.mul_one]

omit [DecidableEq ι] in
lemma proj_sq (u : IsUnit (gram L h)) : proj L h * proj L h = proj L h := by
  conv_lhs => rhs; rw [proj]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,proj_span u,proj]

variable {f : ℂ → Matrix ι ι ℂ}

namespace Full
variable (full : Full L) (r : Regular f z)
include full r

lemma reg_unit : IsUnit (gram L (f z)) :=
  full.unit r.pos.self_of_nhds.choose_spec

lemma jet_vol (v : ℂ) : Jet z v (logVol L ∘ f) (proj L (f z) * alpha f v z).trace.re := by
  have j : Jet z v (gram L ∘ f) (Lᴴ * (f z * alpha f v z) * L) :=
    ((r.jet_alpha v).left Lᴴ).right L
  refine (j.logdet (full.reg_unit r)).adjust ?_
  rw [← Matrix.mul_assoc,trace_mul_comm]
  simp [proj,Matrix.mul_assoc]

lemma jet_proj (v : ℂ) :
    Jet z v (proj L ∘ f) (proj L (f z) * alpha f v z * (1 - proj L (f z))) := by
  have a := r.jet_alpha v
  have j : Jet z v (gram L ∘ f) (Lᴴ * (f z * alpha f v z) * L) :=
    (a.left Lᴴ).right L
  refine ((((j.inv (full.reg_unit r)).left L).right Lᴴ).mmul a).adjust ?_
  rw [mul_sub,mul_one,add_comm,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,
      ← sub_eq_add_neg]
  simp [proj,Matrix.mul_assoc]

lemma dd_vol {g : M} (hg : White (f z) g) (v : ℂ) :
    dd v (dd v (logVol L ∘ f)) z =
      mass (observe g (dd v (proj L ∘ f) z)) +
        (proj L (f z) * dd v (alpha f v) z).trace.re := by
  let P := proj L (f z)
  let Q := 1 - P
  let a := alpha f v z
  have pp : P * P = P := proj_sq (full.reg_unit r)
  have qq : Q * Q = Q := by simp [Q,mul_sub,sub_mul,pp]
  have pa : Pair (f z) (P*a*Q) (Q*a*P) := by
    have p : Pair (f z) P P := pair_proj r.herm
    rw [mul_assoc Q]
    exact (p.mul (r.alpha_pair v)).mul ((pair_one _).sub p)
  have j := full.jet_proj r v
  have vj := (j.mul (jet v (r.an_alpha v))).trace.re.congr
    (r.eventually.mono fun t s => (full.jet_vol s v).der.symm)
  rw [vj.der,j.der,← hg.trace_pair pa,trace_add,Complex.add_re]
  congr 2
  change (P*a*Q*a).trace = (P*a*Q*(Q*a*P)).trace
  rw [← mul_assoc _ _ P,trace_mul_comm _ P,← mul_assoc _ Q a,mul_assoc _ Q Q,qq]
  simp [← mul_assoc,pp]

lemma lap_vol {g : M} (hg : White (f z) g) (hh : Harm f z) :
    lap (logVol L ∘ f) z = mass (observe g (dd 1 (proj L ∘ f) z)) +
      mass (observe g (dd Complex.I (proj L ∘ f) z)) := by
  rw [lap,full.dd_vol r hg,full.dd_vol r hg,add_add_add_comm,
      ← Complex.add_re,← trace_add,← mul_add,hh]
  simp

lemma lap_nonneg (hh : Harm f z) : 0 ≤ lap (logVol L ∘ f) z := by
  rw [full.lap_vol r r.pos.self_of_nhds.choose_spec hh]
  exact add_nonneg (mass_nonneg _) (mass_nonneg _)

lemma dd_proj (hh : Harm f z) (e : lap (logVol L ∘ f) z = 0)
    (v : ℂ) : dd v (proj L ∘ f) z = 0 := by
  obtain ⟨g,hg⟩ := r.pos.self_of_nhds
  rw [full.lap_vol r hg hh,
      add_eq_zero_iff_of_nonneg (mass_nonneg _) (mass_nonneg _)] at e
  have k (A : M) (h : mass (observe g A) = 0) : A = 0 := by
    apply observe_inj hg.unit
    rw [map_zero]
    by_contra n
    exact (mass_pos n).ne' h
  have vx := k _ e.1
  have vy := k _ e.2
  unfold dd at vx vy ⊢
  rw [show v = v.re • (1:ℂ) + v.im • Complex.I by simp, map_add,
      map_smul,map_smul,vx,vy,smul_zero,smul_zero,add_zero]

lemma comm (hh : Harm f z) (e : lap (logVol L ∘ f) z = 0) (v : ℂ) :
    proj L (f z) * alpha f v z = alpha f v z * proj L (f z) := by
  let P := proj L (f z)
  let Q := 1 - P
  let a := alpha f v z
  have x : P*a*Q = 0 := (full.jet_proj r v).der.symm.trans (full.dd_proj r hh e v)
  have adj : Pair (f z) (Q*a*P) (P*a*Q) := by
    have p : Pair (f z) P P := pair_proj r.herm
    rw [mul_assoc P]
    exact (((pair_one _).sub p).mul (r.alpha_pair v)).mul p
  have y : Q*a*P = 0 := r.unit.mul_left_cancel (by rw [adj,x]; simp)
  dsimp only [Q] at x y
  rw [mul_sub,mul_one,sub_eq_zero] at x
  rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at y
  exact x.trans y.symm

end Full

omit [DecidableEq ι] in
lemma invariant {A h' : M} {R : Matrix κ κ ℂ} (a : Aᴴ * h' * A = h)
    (b : A * L = L * R) (det : ‖R.det‖ = 1) :
    logVol L h' = logVol L h := by
  have eq : gram L h = Rᴴ * gram L h' * R := calc
    _ = (A * L)ᴴ * h' * (A * L) := by rw [← a]; simp [gram,Matrix.mul_assoc]
    _ = _ := by rw [b]; simp [gram,Matrix.mul_assoc]
  rw [logVol,logVol,eq,det_mul,det_mul,det_conjTranspose,
      norm_mul,norm_mul,norm_star,det,one_mul,mul_one]

lemma Full.bound (full : Full L) : ∃ C : ℝ, ∀ {h g : M}, White h g →
    ∀ {r : ℝ}, 0 < r → ‖g⁻¹‖ ≤ r →
      logVol L h ≤ C + (2 * Fintype.card κ : ℝ) * Real.log r := by
  have c : Continuous (fun A : M => (gram L (Aᴴ * A)).det) := by
    unfold gram
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall 0 1).exists_bound_of_continuousOn c.continuousOn
  refine ⟨Real.log (max C 1),?_⟩
  intro h g hg r hr b
  let A := (r : ℂ)⁻¹ • g⁻¹
  have p : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have u : (r:ℂ) • A = g⁻¹ := smul_inv_smul₀ p _
  have mem : ‖A‖ ≤ 1 := by
    dsimp only [A]
    rwa [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
         inv_mul_le_iff₀ hr,mul_one]
  have e : gram L h = (r:ℂ)^2 • gram L (Aᴴ * A) := by
    rw [hg.met,← u]
    simp [gram,pow_two,smul_smul]
    rw [← Complex.ofReal_mul,Complex.coe_smul]
  have bd : ‖(gram L h).det‖ ≤ (r^2)^(Fintype.card κ) * max C 1 := by
    rw [e,det_smul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hr]
    gcongr
    exact (hC A (by simpa)).trans (le_max_left ..)
  have pos := norm_pos_iff.mpr (mat_det_unit (full.unit hg)).ne_zero
  refine (Real.log_le_log pos bd).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  exact le_of_eq (by push_cast; ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Volume
