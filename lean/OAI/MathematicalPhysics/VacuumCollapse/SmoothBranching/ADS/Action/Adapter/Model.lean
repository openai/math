module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Change
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Point-frame kinematics on the cylinder

A rational local parametrization (Cayley), the corresponding displacement
on the projectivized light cone and the connection transformation.

Everything is in fixed frame components. Displacements are applied on the
left; this is equivariant for right translations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Model

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

section
open CEFE Cartan _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Cayley parametrization -/

def plus (s : TAlg) := (1 : Mat 6 6) + (2⁻¹ : ℝ) • s.mat
def minus (s : TAlg) := (1 : Mat 6 6) - (2⁻¹ : ℝ) • s.mat

/-- Cayley matrix, near zero. -/
def cay (s : TAlg) := (2:ℝ) • (minus s)⁻¹ - 1

structure Safe (s : TAlg) : Prop where
  plus_ne : (plus s).det ≠ 0
  minus_ne : (minus s).det ≠ 0

lemma plus_zero : plus 0 = 1 := by simp [plus, TAlg.mat_zero]
lemma minus_zero : minus 0 = 1 := by simp [minus, TAlg.mat_zero]

lemma cay_zero : cay 0 = 1 := by simp [cay, minus_zero, two_smul ℝ]

lemma safe_zero : Safe 0 := ⟨by simp [plus_zero], by simp [minus_zero]⟩

lemma smooth_plus : ContDiff ℝ ∞ plus :=
  contDiff_const.add (TAlg.matCL.contDiff.const_smul _)

lemma smooth_minus : ContDiff ℝ ∞ minus :=
  contDiff_const.sub (TAlg.matCL.contDiff.const_smul _)

variable {s : TAlg}

lemma Safe.eventually (hs : Safe s) : ∀ᶠ z in 𝓝 s, Safe z := by
  filter_upwards [smooth_plus.continuous.matrix_det.continuousAt.eventually_ne hs.plus_ne,
    smooth_minus.continuous.matrix_det.continuousAt.eventually_ne hs.minus_ne]
    with z hz hz' using ⟨hz, hz'⟩

lemma Safe.cd_cay (hs : Safe s) : ContDiffAt ℝ ∞ cay s :=
  ((smooth_minus.contDiffAt.matrix_inv hs.minus_ne).const_smul (2:ℝ)).sub contDiffAt_const

lemma adj_minus (s : TAlg) : Cartan.adj (minus s) = plus s := by
  rw [minus, adj_sub, adj_one, adj_smul, s.skew_mat.adj_eq,
      smul_neg, sub_neg_eq_add, plus]

lemma adj_plus (s : TAlg) : Cartan.adj (plus s) = minus s := by
  rw [← adj_minus, adj_adj]

namespace Safe
variable (hs : Safe s)
include hs

lemma cay_mul : cay s * minus s = plus s := by
  rw [cay, sub_mul, smul_mul_assoc, mat_inv_mul hs.minus_ne, one_mul,
      two_smul ℝ, minus, plus]
  abel

lemma mul_cay : minus s * cay s = plus s := by
  rw [cay, mul_sub, mul_smul_comm, mat_mul_inv hs.minus_ne, mul_one,
      two_smul ℝ, minus, plus]
  abel

lemma cay_ortho : IsOrtho (cay s) := by
  have h := congrArg Cartan.adj hs.mul_cay
  rw [adj_mul, adj_minus, adj_plus, ← hs.cay_mul, ← mul_assoc] at h
  have h' := congrArg (· * (minus s)⁻¹) h
  rw [mul_assoc, mat_mul_inv hs.minus_ne, mul_one] at h'
  exact isOrtho_iff_adj.mpr h'

lemma adj_inv_minus : Cartan.adj (minus s)⁻¹ = (plus s)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [← adj_minus, ← adj_mul, mat_mul_inv hs.minus_ne, adj_one]

lemma cay_fix {v : V 6} (h : s.mat *ᵥ v = 0) : cay s *ᵥ v = v := by
  have hm : minus s *ᵥ v = v := by
    rw [minus, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      h, smul_zero, sub_zero]
  conv_lhs => rw [← hm]
  rw [Matrix.mulVec_mulVec, hs.cay_mul, plus, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, h, smul_zero, add_zero]

end Safe

/-! ### Maurer-Cartan coefficient -/

def wrap (m : Mat 6 6) (x : TAlg) : TAlg := TAlg.ofMat (Cartan.adj m * x.mat * m)

lemma wrap_mat (m : Mat 6 6) (x : TAlg) :
    (wrap m x).mat = Cartan.adj m * x.mat * m := by
  apply TAlg.mat_ofMat
  rw [skew_iff_adj, adj_mul, adj_mul, adj_adj, x.skew_mat.adj_eq, ← mul_assoc,
    mul_neg, neg_mul]

lemma wrap_wrap (m n : Mat 6 6) (x : TAlg) :
    wrap m (wrap n x) = wrap (n*m) x := by
  apply TAlg.mat_injective
  simp only [wrap_mat, adj_mul, mul_assoc]

lemma wrap_one (x : TAlg) : wrap 1 x = x := by
  apply TAlg.mat_injective
  rw [wrap_mat, adj_one, one_mul, mul_one]

lemma wrap_fix {m : Mat 6 6} {x : TAlg} {v : V 6}
    (hm : m *ᵥ v = v) (hx : x.mat *ᵥ v = 0) :
    (wrap m x).mat *ᵥ v = 0 := by
  rw [wrap_mat, ← Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

lemma smooth_wrap : ContDiff ℝ ∞ (fun x : Mat 6 6 × TAlg => wrap x.1 x.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (TAlg.ofMatCL.contDiff.contDiffAt.comp x
    (((cd_adj contDiffAt_fst).matrix_mul
      (TAlg.matCL.contDiff.contDiffAt.comp x contDiffAt_snd)).matrix_mul contDiffAt_fst))

def Safe.coeff (hs : Safe s) : TAlg ≃ₗ[ℝ] TAlg where
  toFun := wrap (minus s)⁻¹
  invFun := wrap (minus s)
  left_inv x := by rw [wrap_wrap, mat_inv_mul hs.minus_ne, wrap_one]
  right_inv x := by rw [wrap_wrap, mat_mul_inv hs.minus_ne, wrap_one]
  map_add' x y := by
    apply TAlg.mat_injective
    simp only [wrap_mat, TAlg.mat_add, mul_add, add_mul]
  map_smul' r x := by
    apply TAlg.mat_injective
    rw [wrap_mat, RingHom.id_apply, TAlg.mat_smul, TAlg.mat_smul, wrap_mat, mul_smul_comm,
      smul_mul_assoc]

namespace Safe
variable (hs : Safe s)
include hs

lemma coeff_mat (b : TAlg) :
    (hs.coeff b).mat = (plus s)⁻¹ * b.mat * (minus s)⁻¹ := by
  rw [← hs.adj_inv_minus]
  exact wrap_mat ..

lemma cay_coeff_mat (b : TAlg) :
    cay s * (hs.coeff b).mat = (minus s)⁻¹ * b.mat * (minus s)⁻¹ := by
  have e : cay s * (plus s)⁻¹ = (minus s)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc, hs.mul_cay, mat_mul_inv hs.plus_ne]
  rw [hs.coeff_mat, ← mul_assoc, ← mul_assoc, e]

lemma coeff_comm (a : TAlg) :
    a.mat * cay s - cay s * a.mat = cay s * (hs.coeff (a.br s)).mat := by
  have e : (a.br s).mat = (2:ℝ) • (minus s * a.mat - a.mat * minus s) := by
    rw [a.mat_br, minus, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [hs.cay_coeff_mat, e, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc,
    mat_inv_mul hs.minus_ne, one_mul, mul_assoc, mul_assoc, mat_mul_inv hs.minus_ne, mul_one,
    cay, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  module

end Safe

lemma Safe.pd_cay {σ : V 4 → TAlg} {x : V 4} (hs : Safe (σ x))
    (h : DifferentiableAt ℝ σ x) (i : Fin 4) :
    pd i (fun y => cay (σ y)) x = cay (σ x) * (hs.coeff (pd i σ x)).mat := by
  have dm : DifferentiableAt ℝ (fun y => (σ y).mat) x := TAlg.matCL.differentiableAt.comp x h
  have dm' : DifferentiableAt ℝ (fun y => minus (σ y)) x :=
    (differentiableAt_const _).sub (dm.fun_const_smul (2⁻¹:ℝ))
  have dh : pd i (fun y => minus (σ y)) x = -((2⁻¹:ℝ) • (pd i σ x).mat) := by
    have de : pd i (fun y => (σ y).mat) x = (pd i σ x).mat := pd_clm_comp TAlg.matCL h
    unfold minus
    rw [pd_fun_sub (differentiableAt_const _) (dm.fun_const_smul (2⁻¹:ℝ)), pd_fun_const_smul, pd_const,
      zero_sub, de]
  rw [hs.cay_coeff_mat]
  unfold cay
  rw [pd_fun_sub ((dm'.matrix_inv hs.minus_ne).fun_const_smul (2:ℝ)) (differentiableAt_const _),
    pd_fun_const_smul, pd_matrix_inv dm' hs.minus_ne, pd_const, sub_zero, dh,
    mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ (by norm_num), one_smul]

/-- Differentiating the point-frame decomposition. Here `P,Q` are the parallel
trivialization at original and displaced points; `a,b` are background connection
rows (second pulled back); `H` the induced gauge. We don't need any nondegeneracy
of the displacement. -/
lemma Safe.gauge_background {σ : V 4 → TAlg} {P Q H : V 4 → Mat 6 6}
    {x : V 4} (hs : Safe (σ x)) (h : DifferentiableAt ℝ σ x)
    (hp : DifferentiableAt ℝ P x) (hh : DifferentiableAt ℝ H x)
    (hrel : Q =ᶠ[𝓝 x] fun y => P y * cay (σ y) * H y)
    (hpd : (P x).det ≠ 0) (hhd : (H x).det ≠ 0)
    (i : Fin 4) (a b : TAlg)
    (dP : pd i P x = P x * a.mat) (dQ : pd i Q x = Q x * b.mat) :
    gaugeA (H x) (pd i H x) b = a + hs.coeff (pd i σ x + a.br (σ x)) := by
  let U y := P y * cay (σ y)
  let t := a + hs.coeff (pd i σ x + a.br (σ x))
  have ud : (U x).det ≠ 0 := by
    unfold U
    rw [Matrix.det_mul]
    exact mul_ne_zero hpd hs.cay_ortho.det_ne
  have dc : DifferentiableAt ℝ (fun y => cay (σ y)) x :=
    (hs.cd_cay.differentiableAt (by decide)).comp x h
  have du : DifferentiableAt ℝ U x := hp.matrix_mul dc
  have dt : pd i U x = U x * t.mat := by
    unfold U t
    rw [pd_matrix_mul hp dc, dP, hs.pd_cay h, map_add,
      TAlg.mat_add, TAlg.mat_add, mul_assoc, mul_assoc, ← mul_add, mul_add (cay _),
      mul_add (cay _), ← hs.coeff_comm]
    congr 1
    abel
  change Q =ᶠ[𝓝 x] fun y => U y * H y at hrel
  have eb := hrel.pd_eq (i := i)
  rw [dQ, hrel.eq_of_nhds, pd_matrix_mul du hh, dt, mul_assoc,
    mul_assoc _ t.mat, ← mul_add] at eb
  have e : H x * b.mat = t.mat * H x + pd i H x := by
    apply_fun ((U x)⁻¹ * ·) at eb
    rwa [← mul_assoc _ (U x), ← mul_assoc _ (U x), mat_inv_mul ud, one_mul, one_mul] at eb
  rw [gaugeA, e, add_sub_cancel_right, mul_assoc, mat_mul_inv hhd, mul_one, TAlg.ofMat_mat]

/-! ## Parallel trivialization -/

open ESU

section
variable [GeoCart]

def link (p : ESU) : Mat 6 6 :=
  LinearMap.toMatrix'
    (Tcr.vecCL.toLinearMap.comp ((parT p).toLinearMap.comp Tcr.ofVecCL.toLinearMap))

lemma link_mul (p : ESU) (v : V 6) : link p *ᵥ v = (parT p (Tcr.ofVec v)).vec :=
  LinearMap.toMatrix'_mulVec _ _

lemma link_tcr (p : ESU) (v : Tcr) : link p *ᵥ v.vec = (parT p v).vec := by
  rw [link_mul, Tcr.ofVec_vec]

lemma link_base : link basePt = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [link_mul, parT_basePt, Tcr.vec_ofVec, Matrix.one_mulVec]

lemma link_ortho (p : ESU) : IsOrtho (link p) := by
  rw [isOrtho_iff_pair]
  intro v w
  rw [link_mul, link_mul, Tcr.pair_vec, parT_dot, ← Tcr.pair_vec, Tcr.vec_ofVec, Tcr.vec_ofVec]

lemma cm_link : Cm ESU ∞ link := by
  unfold link
  refine cm_pi.mpr fun i => cm_pi.mpr fun j => ?_
  simp_rw [LinearMap.toMatrix'_apply]
  exact cm_pi.mp ((cm_const (y := Tcr.vecCL)).clm_apply (cm_parT _)) i

lemma Ed_link [GeoExterior] (p : ESU) (i) :
    Ed link p i = link p * (A₀ i).mat := by
  have h (v : Tcr) : Ed link p i *ᵥ v.vec = (link p * (A₀ i).mat) *ᵥ v.vec := by
    have hm : IsLinearMap ℝ (fun m : Mat 6 6 => m *ᵥ v.vec) :=
      ⟨fun _ _ => Matrix.add_mulVec .., fun _ _ => Matrix.smul_mulVec ..⟩
    have hv : IsLinearMap ℝ Tcr.vec := ⟨Tcr.vec_add, fun _ _ => Tcr.vec_smul ..⟩
    have z : Ed (fun _ => v) p i = 0 := by
      simp [Ed, Ederiv, frD, mderiv, Function.comp_def]
    have t := congrFun (Ed_linear hm ((cm_link p).of_le (by decide))) i
    simp_rw [link_tcr] at t
    rw [Ed_linear hv ((cm_parT v p).of_le (by decide))] at t
    dsimp only at t
    rw [Ed_parT cmAt_const, z, zero_add] at t
    rw [← Matrix.mulVec_mulVec, TAlg.mulVec_vec, link_tcr]
    exact t.symm
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← Tcr.vec_ofVec (Pi.single j 1)]
  exact h _

lemma pd_link [GeoExterior] {f : V 4 → ESU} {x} (h : CdAt (flat 4) ESU 1 f x) (i) :
    pd i (link ∘ f) x = link (f x) * (pull₁ (frameJac f x) A₀ i).mat := by
  change parts (fun y => link (f y)) _ _ = _
  rw [parts_comp_frameJac ((cm_link _).of_le (by decide)) h]
  simp only [pull₁, push, sum4, Ed_link, TAlg.mat_add, TAlg.mat_smul, mul_add, mul_smul_comm]

end

/-! ### Translation identity -/

lemma mulQ_comb (r : ℝ) (v w u : V 4) :
    mulQ (r • v + w) u = r • mulQ v u + mulQ w u := by
  apply Qext
  · change _ = r • imQ (mulQ v u) + imQ (mulQ w u)
    rw [mulQ_im, mulQ_im, mulQ_im]
    apply ext3 <;>
      simp only [imQ, reQ, cross3, arr3_0, arr3_1, arr3_2, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;> rarith
  · change _ = r * reQ (mulQ v u) + reQ (mulQ w u)
    rw [mulQ_re, mulQ_re, mulQ_re]
    simp only [dotProduct, Fin.sum_univ_three, imQ, reQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rarith

lemma embed_right (d : ESU) (q : S3) (v : Tcr) :
    embed (d.1, d.2 * q) v = ((embed d v).1, mulQ (embed d v).2 q.1) := by
  dsimp only [embed, S3.basisAt]
  rw [S3.val_mul, mulQ_comb, mulQ_assoc]

section
variable [GeoCart]

lemma parT_right (d : ESU) (q : S3) (v : Tcr) :
    parT (d.1, d.2 * q) v = parT (0,q) (parT d v) := by
  apply (embed_bijective basePt).1
  rw [embed_parT, embed_parT, embed_right,
    show (0,q) = (basePt.1, basePt.2 * q) by simp [basePt], embed_right, embed_parT]

lemma link_right (d p : ESU) :
    link (d.1 + p.1, d.2 * p.2) = link p * link d := by
  have e : ESU.shift p.1 (0, p.2) = p := by simp [ESU.shift]
  change link (ESU.shift p.1 (d.1, d.2 * p.2)) = _
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [link_mul, ← Matrix.mulVec_mulVec, link_mul d, link_tcr, parT_shift, parT_right,
    ← parT_shift, e]

end

abbrev algM := line ×ᵐ flat 4 ×ᵐ flat 4 ×ᵐ flat 3 ×ᵐ flat 3

lemma cd_alg_pair {d : TAlg → ESU}
    (ht : ContDiff ℝ ∞ (fun s => (d s).1))
    (hq : ContDiff ℝ ∞ (fun s => (d s).2.val)) :
    Cd algM ESU ∞ d :=
  Cd.prodMk ((cd_iff_contDiff algM line).mpr ht)
    (sph.cd_iff_incl.mpr ((cd_iff_contDiff algM (flat _)).mpr hq))

lemma smooth_link [GeoCart] {d : TAlg → ESU} (hd : Cd algM ESU ∞ d) :
    ContDiff ℝ ∞ (fun s => link (d s)) :=
  (cm_iff_contDiff algM).mp (cm_link.comp hd)

/-! ## Local section on the projective null cone -/

def ang (v : V 2) := Real.arctan (v 1 / v 0)
def scale (v : V 2) := v 0 / Real.cos (ang v)

lemma scale_pos {v : V 2} (h : 0 < v 0) : 0 < scale v :=
  div_pos h (Real.cos_arctan_pos _)

lemma dial_ang {v : V 2} (h : 0 < v 0) :
    scale v • dial (ang v) = v := by
  funext i
  fin_cases i
  · exact div_mul_cancel₀ _ (Real.cos_arctan_pos _).ne'
  · change v 0 / Real.cos _ * Real.sin _ = v 1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.tan_eq_sin_div_cos, ang, Real.tan_arctan,
      mul_div_cancel₀ _ h.ne']

lemma scale_sq {v : V 2} (h : 0 < v 0) : v ⬝ᵥ v = scale v * scale v := by
  have d : dial (ang v) ⬝ᵥ dial (ang v) = 1 := by
    rw [dial, dotProduct, Fin.sum_univ_two, arr2_0, arr2_1]
    rarith [Real.sin_sq_add_cos_sq (ang v)]
  conv_lhs => rw [← dial_ang h]
  rw [smul_dotProduct, dotProduct_smul, d, smul_eq_mul, smul_eq_mul, mul_one]

lemma cd_ang {v : V 2} (h : 0 < v 0) : ContDiffAt ℝ ∞ ang v :=
  ((contDiff_apply ℝ ℝ _).contDiffAt.div (contDiff_apply ℝ ℝ _).contDiffAt h.ne').arctan

lemma cd_scale {v : V 2} (h : 0 < v 0) : ContDiffAt ℝ ∞ scale v :=
  (contDiff_apply ℝ ℝ _).contDiffAt.div (cd_ang h).cos (Real.cos_arctan_pos _).ne'

structure Lit (v : Ambient) : Prop where
  pos : 0 < v.1 0
  null : ambientDot v v = 0

lemma Lit.unit {v} (h : Lit v) :
    ((scale v.1)⁻¹ • v.2) ⬝ᵥ ((scale v.1)⁻¹ • v.2) = 1 := by
  have n := h.null
  rw [ambientDot, neg_add_eq_zero] at n
  rw [smul_dotProduct, dotProduct_smul, ← n, scale_sq h.pos, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ (scale_pos h.pos).ne', inv_mul_cancel₀ (scale_pos h.pos).ne']

def Lit.pt {v} (h : Lit v) : ESU :=
  (ang v.1, ⟨(scale v.1)⁻¹ • v.2, h.unit⟩)

lemma Lit.pt_position {v} (h : Lit v) :
    scale v.1 • position h.pt = v :=
  Prod.ext (dial_ang h.pos) (smul_inv_smul₀ (scale_pos h.pos).ne' _)

/-- Position vector to be lifted. -/
def ray (s : TAlg) := embed basePt (Tcr.ofVec (cay s *ᵥ X))

lemma canonical_vec : canonical.vec = X := by
  funext i
  fin_cases i <;> rfl

structure Valid (s : TAlg) : Prop where
  safe : Safe s
  lit : Lit (ray s)

section
variable [GeoCart]

lemma Safe.cd_ray (hs : Safe s) : ContDiffAt ℝ ∞ ray s :=
  ((embed_linear basePt).mk' _).toContinuousLinearMap.contDiff.contDiffAt.comp s
    (Tcr.cd_ofVec (hs.cd_cay.matrix_mulVec contDiffAt_const))

lemma ray_zero : ray 0 = position basePt := by
  rw [ray, cay_zero, Matrix.one_mulVec, ← canonical_vec, Tcr.ofVec_vec, embed_canonical]

lemma Safe.valid (hs : Safe s) (hp : 0 < (ray s).1 0) : Valid s := by
  refine ⟨hs, hp, ?_⟩
  rw [ray, embed_dot, ← Tcr.pair_vec, Tcr.vec_ofVec, hs.cay_ortho.pair_map,
    pair_X_left, X_zero]

lemma valid_zero : Valid 0 :=
  safe_zero.valid (by rw [ray_zero]; exact show 0 < Real.cos 0 by simp)

lemma valid_nhds : ∀ᶠ s in 𝓝 0, Valid s := by
  have e : ContinuousAt (fun s => (ray s).1 0) 0 :=
    continuousAt_pi.mp safe_zero.cd_ray.continuousAt.fst _
  filter_upwards [safe_zero.eventually, e.eventually (lt_mem_nhds valid_zero.lit.pos)]
    with s hs h using hs.valid h

lemma Valid.link_map_X (hs : Valid s) :
    scale (ray s).1 • (link hs.lit.pt *ᵥ X) = cay s *ᵥ X := by
  have h : scale (ray s).1 • parT hs.lit.pt canonical = Tcr.ofVec (cay s *ᵥ X) := by
    apply (embed_bijective basePt).1
    rw [(embed_linear basePt).map_smul, embed_parT, embed_canonical, hs.lit.pt_position]
    rfl
  conv_lhs => rw [← canonical_vec, link_tcr]
  rw [← Tcr.vec_smul, h, Tcr.vec_ofVec]

end

/-! ## Global cutoff -/

structure Cut where
  rad : ℝ
  pos : 0 < rad
  weight : TAlg → ℝ
  smooth : ContDiff ℝ ∞ weight
  valid (s : TAlg) : Valid (weight s • s)
  one {s : TAlg} : ‖s‖ < rad → weight s = 1

lemma exists_cut [GeoCart] : Nonempty Cut := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp valid_nhds
  let b : ContDiffBump (0 : TAlg) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.rIn, b.rIn_pos, b, b.contDiff, ?_, ?_⟩
  · intro s
    rcases le_or_gt b.rOut (dist s 0) with hs|hs
    · rw [b.zero_of_le_dist hs, zero_smul]
      exact valid_zero
    apply h
    rw [dist_zero_right] at hs ⊢
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) hs
  · intro s hs
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hs.le

variable [GeoCart]

def outerCut : Cut := Classical.choice exists_cut
def localize (s : TAlg) := outerCut.weight s • s
lemma smooth_localize : ContDiff ℝ ∞ localize := outerCut.smooth.smul contDiff_id
lemma localized (s : TAlg) : Valid (localize s) := outerCut.valid s
lemma localize_zero : localize 0 = 0 := smul_zero _

lemma localize_eq (h : ‖s‖ < outerCut.rad) : localize s = s := by
  rw [localize, outerCut.one h, one_smul]

/-! ## Point-frame choice -/

@[instance_reducible] def model : Kinematics where
  radius := outerCut.rad
  step s := (localized s).lit.pt
  rotor s := (cay (localize s))⁻¹ * link (localized s).lit.pt
  tilt s := (localized s).safe.coeff

section
attribute [local instance] model

lemma radius_pos : 0 < radius := outerCut.pos

lemma step_time (s) : (step s).1 = ang (ray (localize s)).1 := rfl

lemma step_space (s) : (step s).2.val =
    (scale (ray (localize s)).1)⁻¹ • (ray (localize s)).2 := rfl

lemma rotor_def (s) : rotor s = (cay (localize s))⁻¹ * link (step s) := rfl

lemma tilt_def (s b) : tilt s b = wrap (minus (localize s))⁻¹ b := rfl

lemma tilt_symm_def (s b) : (tilt s).symm b = wrap (minus (localize s)) b := rfl

lemma step_zero : step 0 = basePt := by
  have e : ang (ray (localize 0)).1 = 0 := by
    simp [localize_zero, ray_zero, position, dial, basePt, ang]
  refine Prod.ext ((step_time 0).trans e) (Subtype.ext ?_)
  rw [step_space, scale, e]
  simp [localize_zero, ray_zero, position, dial, basePt]

lemma via_zero (p) : via 0 p = p := by simp [via, step_zero, basePt]

lemma rotor_zero : rotor 0 = 1 := by
  rw [rotor_def, localize_zero, cay_zero, step_zero, link_base, mul_one, inv_one]

lemma tilt_zero (b) : tilt 0 b = b := by
  rw [tilt_def, localize_zero, minus_zero, inv_one, wrap_one]

lemma cay_rotor (s) : cay (localize s) * rotor s = link (step s) := by
  rw [rotor_def, ← mul_assoc, mat_mul_inv (localized s).safe.cay_ortho.det_ne, one_mul]

lemma link_via (s p) :
    link (via s p) = link p * cay (localize s) * rotor s := by
  rw [via, link_right, mul_assoc, cay_rotor]

lemma rotor_X (s) :
    rotor s *ᵥ X = (scale (ray (localize s)).1)⁻¹ • X := by
  apply mulVec_injective_iff_det_ne.mpr (localized s).safe.cay_ortho.det_ne
  rw [Matrix.mulVec_mulVec, cay_rotor, Matrix.mulVec_smul, ← (localized s).link_map_X,
    inv_smul_smul₀ (scale_pos (localized s).lit.pos).ne']
  rfl

lemma rotor_gauge (s) : IsGauge (rotor s) := by
  refine ⟨?_, _, rotor_X s⟩
  exact (localized s).safe.cay_ortho.inv.mul (link_ortho _)

lemma factor_pos (s) : 0 < Cartan.factor (rotor s) := by
  rw [factor_eq (rotor_X s), inv_inv]
  exact scale_pos (localized s).lit.pos

/-! ### Smoothness -/

lemma cd_ray_localize (s) : ContDiffAt ℝ ∞ (ray ∘ localize) s :=
  (localized s).safe.cd_ray.comp s smooth_localize.contDiffAt

lemma smooth_step_time : ContDiff ℝ ∞ (fun s => (step s).1) := by
  simp_rw [step_time]
  exact contDiff_iff_contDiffAt.mpr fun s =>
    (cd_ang (localized s).lit.pos).comp s (f := fun s => (ray (localize s)).1)
      (g := ang) (cd_ray_localize s).fst

lemma smooth_step_space : ContDiff ℝ ∞ (fun s => (step s).2.val) := by
  simp_rw [step_space]
  exact contDiff_iff_contDiffAt.mpr fun s =>
    (((cd_scale (localized s).lit.pos).comp s
        (f := fun s => (ray (localize s)).1) (g := scale) (cd_ray_localize s).fst).inv
      (scale_pos (localized s).lit.pos).ne').smul (cd_ray_localize s).snd

lemma cd_step : Cd algM ESU ∞ step := cd_alg_pair smooth_step_time smooth_step_space

lemma smooth_rotor : ContDiff ℝ ∞ rotor :=
  contDiff_iff_contDiffAt.mpr fun s =>
    (((localized s).safe.cd_cay.comp s smooth_localize.contDiffAt).matrix_inv
      (localized s).safe.cay_ortho.det_ne).matrix_mul (smooth_link cd_step).contDiffAt

omit [GeoCart] in
lemma smooth_wrap_comp {f : TAlg → Mat 6 6} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : TAlg × TAlg => wrap (f x.1) x.2) := by
  have p : ContDiff ℝ ∞ (fun x : TAlg × TAlg => (f x.1, x.2)) :=
    (h.comp contDiff_fst).prodMk contDiff_snd
  have j := smooth_wrap.comp p
  exact j

lemma smooth_tilt : ContDiff ℝ ∞ (fun x : TAlg × TAlg => tilt x.1 x.2) := by
  simp_rw [tilt_def]
  apply smooth_wrap_comp (f := fun s => (minus (localize s))⁻¹)
  exact contDiff_iff_contDiffAt.mpr fun s =>
    (smooth_minus.comp smooth_localize).contDiffAt.matrix_inv (localized s).safe.minus_ne

lemma smooth_tilt_symm : ContDiff ℝ ∞ (fun x : TAlg × TAlg => (tilt x.1).symm x.2) := by
  simp_rw [tilt_symm_def]
  exact smooth_wrap_comp (f := minus ∘ localize) (smooth_minus.comp smooth_localize)

/-! ### Infinity tractor stabilizer -/

omit [GeoCart] in
lemma fixes_iff (p) (s : TAlg) :
    Fixes p s ↔ s.mat *ᵥ (I₀ p).vec = 0 := by
  rw [TAlg.mulVec_vec]
  exact ((map_eq_zero_iff Tcr.vecCL Tcr.vec_injective)).symm

lemma localize_fixes {p} (hs : Fixes p s) :
    (localize s).mat *ᵥ (I₀ p).vec = 0 := by
  rw [localize, TAlg.mat_smul, Matrix.smul_mulVec, (fixes_iff ..).mp hs, smul_zero]

lemma minus_fixes {p} (hs : Fixes p s) :
    minus (localize s) *ᵥ (I₀ p).vec = (I₀ p).vec := by
  rw [minus, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    localize_fixes hs, smul_zero, sub_zero]

lemma tilt_symm_fixes {p b} (hs : Fixes p s) (hb : Fixes p b) :
    Fixes p ((tilt s).symm b) := by
  rw [tilt_symm_def, fixes_iff]
  exact wrap_fix (minus_fixes hs) ((fixes_iff ..).mp hb)

lemma tilt_fixes {p b} (hs : Fixes p s) (hb : Fixes p b) :
    Fixes p (tilt s b) := by
  rw [tilt_def, fixes_iff]
  apply wrap_fix _ ((fixes_iff ..).mp hb)
  conv_lhs => rw [← minus_fixes hs]
  rw [Matrix.mulVec_mulVec, mat_inv_mul (localized s).safe.minus_ne, Matrix.one_mulVec]

lemma I_via {p} (hs : Fixes p s) :
    gaugeI (rotor s) (I₀ (via s p)) = I₀ p := by
  apply Tcr.vec_injective
  rw [gaugeI, Tcr.vec_ofVec]
  apply mulVec_injective_iff_det_ne.mpr (localized s).safe.cay_ortho.det_ne
  rw [(localized s).safe.cay_fix (localize_fixes hs)]
  apply mulVec_injective_iff_det_ne.mpr (link_ortho p).det_ne
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← link_via,
    link_tcr, link_tcr, parT_I₀, parT_I₀]

/-- Transformation of background connection between two maps into the
cylinder related by a displacement. No Jacobian assumptions. -/
lemma background [GeoExterior] {σ : V 4 → TAlg} {f g : V 4 → ESU} {x}
    (hf : CdAt (flat 4) ESU 1 f x) (hg : CdAt (flat 4) ESU 1 g x)
    (h : DifferentiableAt ℝ σ x) (hs : ‖σ x‖ < radius)
    (he : g =ᶠ[𝓝 x] fun y => via (σ y) (f y))
    (i) :
    gaugeA (rotor (σ x)) (pd i (rotor ∘ σ) x) (pull₁ (frameJac g x) A₀ i) =
      pull₁ (frameJac f x) A₀ i +
      tilt (σ x) (pd i σ x + (pull₁ (frameJac f x) A₀ i).br (σ x)) := by
  have safe : Safe (σ x) := by
    simpa only [localize_eq hs] using (localized (σ x)).safe
  have hd := ((cm_link _).of_le (by decide)).comp x hf
  have hrel : link ∘ g =ᶠ[𝓝 x] fun y => link (f y) * cay (σ y) * rotor (σ y) := by
    filter_upwards [he, h.continuousAt.norm.eventually (gt_mem_nhds hs)] with y ey hy
    rw [Function.comp_apply, ey, link_via, localize_eq hy]
  rw [tilt_def, localize_eq hs]
  exact safe.gauge_background h ((cmAt_flat_iff.mp hd).differentiableAt (by decide))
    ((smooth_rotor.differentiable (by decide) _).comp x h) hrel
    (link_ortho _).det_ne (rotor_gauge _).det_ne i _ _ (pd_link hf i) (pd_link hg i)

end

/-- Basic identities used to verify the change API. -/
structure Laws [Kinematics] : Prop where
  radius_pos : 0 < radius
  rotor_gauge (s : TAlg) : IsGauge (rotor s)
  factor_pos (s : TAlg) : 0 < Cartan.factor (rotor s)
  step_zero : step 0 = basePt
  via_zero (p) : via 0 p = p
  rotor_zero : rotor 0 = 1
  tilt_zero (b) : tilt 0 b = b
  smooth_step_time : ContDiff ℝ ∞ (fun s => (step s).1)
  smooth_step_space : ContDiff ℝ ∞ (fun s => (step s).2.val)
  smooth_rotor : ContDiff ℝ ∞ rotor
  smooth_tilt : ContDiff ℝ ∞ (fun x : TAlg × TAlg => tilt x.1 x.2)
  smooth_tilt_symm : ContDiff ℝ ∞ (fun x : TAlg × TAlg => (tilt x.1).symm x.2)
  I_via {s : TAlg} {p} (hs : Fixes p s) :
      gaugeI (rotor s) (I₀ (via s p)) = I₀ p
  tilt_fixes {s : TAlg} {p b} (hs : Fixes p s) (hb : Fixes p b) :
      Fixes p (tilt s b)
  tilt_symm_fixes {s : TAlg} {p b} (hs : Fixes p s) (hb : Fixes p b) :
      Fixes p ((tilt s).symm b)
  background [GeoExterior] {σ : V 4 → TAlg} {f g : V 4 → ESU} {x}
      (hf : CdAt (flat 4) ESU 1 f x) (hg : CdAt (flat 4) ESU 1 g x)
      (h : DifferentiableAt ℝ σ x) (hs : ‖σ x‖ < radius)
      (he : g =ᶠ[𝓝 x] fun y => via (σ y) (f y))
      (i) :
      gaugeA (rotor (σ x)) (pd i (rotor ∘ σ) x) (pull₁ (frameJac g x) A₀ i) =
        pull₁ (frameJac f x) A₀ i +
        tilt (σ x) (pd i σ x + (pull₁ (frameJac f x) A₀ i).br (σ x))

section
attribute [local instance] model

theorem laws : @Laws model where
  radius_pos := radius_pos
  rotor_gauge := rotor_gauge
  factor_pos := factor_pos
  step_zero := step_zero
  via_zero := via_zero
  rotor_zero := rotor_zero
  tilt_zero := tilt_zero
  smooth_step_time := smooth_step_time
  smooth_step_space := smooth_step_space
  smooth_rotor := smooth_rotor
  smooth_tilt := smooth_tilt
  smooth_tilt_symm := smooth_tilt_symm
  I_via := I_via
  tilt_fixes := tilt_fixes
  tilt_symm_fixes := tilt_symm_fixes
  background := background

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Adapter.Model.model

namespace Laws
open CEFE Cartan _root_.Set _root_.Filter ESU
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Pointwise algebra -/

lemma add_e (a b : TAlg) : (a+b).e = a.e + b.e := rfl
lemma sub_e (a b : TAlg) : (a-b).e = a.e - b.e := rfl

lemma col_mul (A B : Mat 4 4) (i : Fin 4) : (A * B).col i = A *ᵥ B.col i := rfl

lemma col_one (i : Fin 4) : (1 : Mat 4 4).col i = leg i := by
  funext j
  rw [Matrix.col_apply, Matrix.one_apply, leg, Pi.single_apply]

lemma col_cofr (a : Frm TAlg) (i : Fin 4) : (cofr a).col i = (a i).e + leg i := by
  rw [add_comm, ← col_one]
  rfl

lemma cofr_diff (u) : cofr (diff u) = u.cof := by
  refine Matrix.ext_col fun i => ?_
  rw [col_cofr]
  exact sub_add_cancel (u.A i).e (leg i)

lemma col_mix (w : V 4) (a : Frm TAlg) :
    (sum4 fun i => w i • a i).e = legsMat (legs a) *ᵥ w := by
  rw [legsMat_mulVec]
  rfl

lemma gaugeA.e [TransformAPI] {h : Mat 6 6} (hg : IsGauge h) (a : TAlg) :
    (gaugeA h 0 a).e = gaugeM h *ᵥ a.e := by
  simpa only [pd_const] using (gaugeA_slots (x := (0 : V 1)) (differentiableAt_const h)
    (Eventually.of_forall fun _ => hg) a 0).2.1

lemma gaugeI_one (x) : gaugeI 1 x = x := by
  rw [gaugeI, Matrix.one_mulVec, Tcr.ofVec_vec]

lemma gaugeA_one (x) : gaugeA 1 0 x = x := by
  rw [gaugeA, sub_zero, one_mul, inv_one, mul_one, TAlg.ofMat_mat]

lemma gaugeR_one (x) : gaugeR 1 x = x := by
  rw [gaugeR, factor_one, quotientMap_one, lorAd, inv_one, one_smul, inv_one,
    one_mul, mul_one, LorAlg.ofMat_mat]

lemma gaugeG_one (x y) : gaugeG 1 x y = x := by
  have k : Cartan.shift 1 = 0 := by
    rw [Cartan.shift, quotientMap_one, inv_one, Matrix.one_mulVec, Matrix.one_mulVec]
    funext i; fin_cases i <;> rfl
  have s (v) : CEFE.skew 0 v = 0 := by
    have : CEFE.tail (0 : V 4) = 0 := by funext i; fin_cases i <;> rfl
    simp [CEFE.skew, this, CEFE.cross]
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have d : LorAlg.dual 0 = 0 := Prod.ext (neg_zero) rfl
  rw [gaugeG, k, s, s, d, add_zero, sub_zero, gaugeR_one]

lemma gaugeH_one (x) : gaugeH 1 x = x := by
  simp [gaugeH, quotientMap_one]

lemma gaugeRes_one (x) : gaugeRes 1 x = x := by
  simp only [gaugeRes, CEFE.map₂, gaugeI_one, gaugeA_one, gaugeG_one, gaugeH_one]
  rfl

lemma pullRes_one (x) : pullRes 1 x = x := by
  rw [pullRes, pull₁_one, pull₂_one, pull₃_one, pull₃_one]
  rfl

variable [Kinematics]

lemma diff_warp (s v u) : diff (warp s v u) = diffWarp s v (diff u) :=
  add_sub_cancel_left _ _

lemma jac_col (s v i) :
    (jacWarp s v).col i = (multiplier s)⁻¹ *ᵥ ((tilt s (v i)).e + leg i) := by
  change (_ * cofr _).col i = _
  rw [col_mul, col_cofr]

variable (L : Laws)
include L

lemma multiplier_zero : multiplier 0 = 1 := by
  rw [multiplier, L.rotor_zero, gaugeM_one]

lemma multiplier_det (s) : (multiplier s).det ≠ 0 :=
  gaugeM_det (L.rotor_gauge s)

lemma jacWarp_zero_left (v) : jacWarp 0 v = cofr v := by
  simp only [jacWarp, L.multiplier_zero, L.tilt_zero, inv_one, one_mul]; rfl

lemma jacWarp_zero : jacWarp 0 0 = 1 := by
  rw [L.jacWarp_zero_left]
  exact add_zero _

lemma diffWarp_left (v a) :
    diffWarp 0 v a = v + pull₁ (jacWarp 0 v) a := by
  funext i
  simp only [diffWarp, L.tilt_zero, L.rotor_zero, gaugeA_one]; rfl

lemma diffWarp_zero (v) : diffWarp 0 v 0 = v := by
  have e (P) : pull₁ P (0 : Frm TAlg) = 0 := by funext i; simp [pull₁, push, sum4_eq]
  rw [L.diffWarp_left, e, add_zero]

lemma diffWarp_base (a) : diffWarp 0 0 a = a := by
  rw [L.diffWarp_left, L.jacWarp_zero, pull₁_one, zero_add]

set_option backward.isDefEq.respectTransparency.types false in
lemma warp_left (v u) :
    warp 0 v u = (u.I, A₀ + (v + pull₁ (jacWarp 0 v) (diff u)),
      pull₂ (jacWarp 0 v) u.r) := by
  simp only [warp, L.diffWarp_left, L.rotor_zero, gaugeI_one, CEFE.map₂, gaugeR_one]

lemma warp_zero (u) : warp 0 0 u = u := by
  rw [L.warp_left, L.jacWarp_zero, pull₁_one, pull₂_one, zero_add, diff, add_sub_cancel]
  rfl

lemma errorWarp_zero (r) : errorWarp 0 0 r = r := by
  rw [errorWarp, L.rotor_zero, L.jacWarp_zero, pullRes_one, gaugeRes_one]

lemma warp_trace {p v} (hv : pull₁ (tangent p) v = 0) (u) :
    pull₁ (tangent p) (warp 0 v u).A = pull₁ (tangent p) u.A ∧
    pull₂ (tangent p) (warp 0 v u).r = pull₂ (tangent p) u.r := by
  have e : jacWarp 0 v * tangent p = tangent p := by
    rw [L.jacWarp_zero_left, cofr, add_mul, one_mul, ← legsMat_pull]
    change _ + legsMat (legs (pull₁ _ v)) = _
    rw [hv]
    exact add_zero _
  rw [L.warp_left]
  dsimp only [Raw.A, Raw.r]
  have plus (a b : Frm TAlg) : pull₁ (tangent p) (a+b) = pull₁ (tangent p) a +
      pull₁ (tangent p) b := by
    funext; simp [pull₁, push, sum4_eq, Finset.sum_add_distrib]
  rw [plus, plus, hv, zero_add, ← pull₁_mul, ← pull₂_mul, e, ← plus, diff, add_sub_cancel]
  exact ⟨rfl,rfl⟩

lemma z_via {p s} (hs : Fixes p s) :
    Cartan.factor (rotor s) * ESU.z (via s p) = ESU.z p := by
  have h := gaugeI_Ω (L.rotor_gauge s) (i := I₀ (via s p))
  rw [L.I_via hs] at h
  exact h.symm

/-! ### Solder relation and vertical solve -/

section
variable [TransformAPI]

/-- Algebraic elimination with one candidate Jacobian column. -/
lemma via_column (s) (i) (a) (w : V 4) (t : TAlg) :
    (multiplier s *ᵥ cofr a *ᵥ w =
       (tilt s t + gaugeA (rotor s) 0 (sum4 fun j => w j • a j)).e + leg i) ↔
      w = (multiplier s)⁻¹ *ᵥ ((tilt s t).e + leg i) := by
  rw [add_e, gaugeA.e (L.rotor_gauge _), col_mix]
  change (_ = _ + multiplier s *ᵥ _ + _) ↔ _
  rw [cofr, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    add_right_comm (tilt s t).e, add_left_inj]
  constructor
  · intro e
    rw [← e, inv_mulVec_mulVec₀ (L.multiplier_det s)]
  · intro e
    rw [e, mulVec_inv_mulVec₀ (L.multiplier_det s)]

lemma cofr_diffWarp (s v a) :
    cofr (diffWarp s v a) = multiplier s * cofr a * jacWarp s v := by
  refine Matrix.ext_col fun i => ?_
  rw [col_cofr, mul_assoc, col_mul, col_mul]
  exact ((L.via_column s i a _ (v i)).mpr (jac_col ..)).symm

lemma cof_warp (s v u) :
    (warp s v u).cof = multiplier s * u.cof * jacWarp s v := by
  rw [← cofr_diff, diff_warp, L.cofr_diffWarp, cofr_diff]

lemma metric_warp (s v u) :
    (warp s v u).metric =
      Cartan.factor (rotor s) ^ 2 • SmoothBranching.pull u.metric (jacWarp s v) := by
  rw [Raw.metric, L.cof_warp, pull_mul, pull_mul, multiplier,
    gaugeM_pull (L.rotor_gauge _), smul_pull, smul_pull]
  rfl

lemma driveRow_iff {a} (h : (cofr a).det ≠ 0) (s v i b) :
    diffWarp s v a i = b ↔ v i = driveRow s a i b := by
  let w := (cofr a)⁻¹ *ᵥ (multiplier s)⁻¹ *ᵥ (b.e + leg i)
  have hw : multiplier s *ᵥ cofr a *ᵥ w = b.e + leg i := by
    rw [mulVec_inv_mulVec₀ h, mulVec_inv_mulVec₀ (L.multiplier_det s)]
  simp only [driveRow, ← sum4_eq, LinearEquiv.eq_symm_apply, eq_sub_iff_add_eq]
  change _ ↔ tilt s (v i) + gaugeA _ _ (sum4 fun j => w j • a j) = b
  constructor
  · intro hb
    have hj : (jacWarp s v).col i = w := by
      apply mulVec_injective_iff_det_ne.mpr h
      apply mulVec_injective_iff_det_ne.mpr (L.multiplier_det s)
      rw [hw, ← hb, ← col_cofr, L.cofr_diffWarp, mul_assoc, col_mul, col_mul]
    rw [← hj]
    exact hb
  · intro hb
    have hw' := (L.via_column s i a w (v i)).mp (by rw [hw,hb])
    rw [← jac_col] at hw'
    rw [hw'] at hb
    exact hb

lemma drive_zero {a} (h : (cofr a).det ≠ 0) : drive 0 a (a 0) = 0 := by
  have j := (L.driveRow_iff h 0 0 0 (a 0)).mp (by rw [L.diffWarp_base])
  rw [drive, ← j, Pi.zero_apply, zero_sub, neg_eq_zero]
  apply TAlg.mat_injective
  rw [TAlg.mat_br, TAlg.mat_zero, mul_zero, zero_mul, sub_self]

lemma drive_iff {σ} {u : ESU → Raw} {p} (h : (u (moved σ p)).cof.det ≠ 0) (b) :
    diff (changeRaw σ u p) 0 = b ↔
    Ederiv 0 σ p = drive (σ p) (diff (u (moved σ p))) b := by
  rw [← cofr_diff] at h
  rw [changeRaw, diff_warp, L.driveRow_iff h, drive, eq_sub_iff_add_eq]
  rfl

end

/-! ### Stabilizer -/

section
omit [Kinematics] L

lemma time_fixes (p) : Fixes p (A₀ 0) := by
  let n := (I₀ p).n
  let k := -(2⁻¹ : ℝ)
  have hp : (A₀ 0).p = k • leg 0 := by
    funext i
    fin_cases i <;> simp [TAlg.p, A₀, vecT, k, leg, space]
  have hn : n 0 = 0 := rfl
  have md (r : ℝ) : mdot (r • leg 0) n = 0 := by
    simp [mdot, dot, tail, leg, hn, sum3_eq]
  have md' : mdot (leg 0) n = 0 := by simpa using md 1
  have hg : (A₀ 0).γ.act n = 0 := by
    have s : space (leg 0) = 0 := by funext i; fin_cases i <;> rfl
    simp [TAlg.γ, A₀, lc, s, LorAlg.act, dot, CEFE.join, CEFE.cross, sum3_eq]
    funext i; fin_cases i <;> rfl
  rw [Fixes, TAlg.act, hp]
  change (0 * z p - mdot (leg 0) n,
    z p • k • leg 0 + (A₀ 0).γ.act n + (z p / 2) • leg 0,
    -mdot (k • leg 0) n - 0 * _) = _
  rw [zero_mul, md', sub_self, md, neg_zero, zero_mul, sub_self, hg, add_zero,
    smul_smul, show z p * k = -(z p / 2) by unfold k; rarith, neg_smul, neg_add_cancel]
  rfl

variable {p : ESU} {s b : TAlg}

lemma fixes_add (hs : Fixes p s) (hb : Fixes p b) : Fixes p (s+b) := by
  rw [fixes_iff] at *
  rw [TAlg.mat_add, Matrix.add_mulVec, hs, hb, add_zero]

lemma fixes_sub (hs : Fixes p s) (hb : Fixes p b) : Fixes p (s-b) := by
  rw [fixes_iff] at *
  rw [TAlg.mat_sub, Matrix.sub_mulVec, hs, hb, sub_zero]

lemma fixes_smul (r : ℝ) (hs : Fixes p s) : Fixes p (r • s) := by
  rw [fixes_iff] at *
  rw [TAlg.mat_smul, Matrix.smul_mulVec, hs, smul_zero]

lemma fixes_br (hs : Fixes p s) (hb : Fixes p b) : Fixes p (s.br b) := by
  rw [fixes_iff] at *
  rw [TAlg.mat_br, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hs, hb, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]

lemma fixes_mix (w : V 4) {a : Frm TAlg} (ha : ∀ i, Fixes p (a i)) :
    Fixes p (sum4 fun i => w i • a i) := by
  unfold sum4
  repeat' first | apply fixes_add | exact fixes_smul _ (ha _)

end

section
variable [TransformAPI] {p : ESU} {s b : TAlg} {v a : Frm TAlg}

lemma fixes_gauge (hs : Fixes p s) (hb : Fixes (via s p) b) :
    Fixes p (gaugeA (rotor s) 0 b) := by
  have e := (gaugeA_slots (x := (0 : V 1)) (differentiableAt_const (rotor s))
    (.of_forall fun _ => L.rotor_gauge s) b 0).1
  rw [pd_const, sub_zero] at e
  rw [fixes_iff] at hb ⊢
  rw [← L.I_via hs, gaugeI_vec, Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec,
    hb, Matrix.mulVec_zero]

lemma fixes_diffWarp (hs : Fixes p s)
    (hv : ∀ i, Fixes p (v i)) (ha : ∀ i, Fixes (via s p) (a i)) (i) :
    Fixes p (diffWarp s v a i) :=
  fixes_add (L.tilt_fixes hs (hv i)) (L.fixes_gauge hs
    (fixes_mix ((jacWarp s v).col i) ha))

lemma good_warp {u} (hs : Fixes p s)
    (hv : ∀ i, Fixes p (v i)) (hu : RawGood (via s p) u) :
    RawGood p (warp s v u) := by
  constructor
  · change gaugeI _ u.I = _
    rw [hu.infEq, L.I_via hs]
  · rw [diff_warp]
    exact L.fixes_diffWarp hs hv hu.fixes

lemma fixes_drive (hs : Fixes p s)
    (ha : ∀ i, Fixes (via s p) (a i)) (hb : Fixes p b) :
    Fixes p (drive s a b) := by
  apply fixes_sub _ (fixes_br (time_fixes p) hs)
  simp only [driveRow, ← sum4_eq]
  exact L.tilt_symm_fixes hs (fixes_sub hb (L.fixes_gauge hs (fixes_mix _ ha)))

end

/-! ### Coefficient regularity -/

lemma smooth_factor : ContDiff ℝ ∞ (fun s => Cartan.factor (rotor s)) :=
  contDiff_iff_contDiffAt.mpr fun s =>
    cd_factor L.smooth_rotor.contDiffAt (L.rotor_gauge s).factor_ne

lemma smooth_multiplier : ContDiff ℝ ∞ multiplier :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    L.smooth_factor.contDiffAt.smul (cd_quotientMap L.smooth_rotor.contDiffAt)

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}
  {s b : D → TAlg} {a v : D → Frm TAlg}

omit [Kinematics] L in
lemma cd_cofr (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => cofr (a y)) x := by
  have he : ContDiffAt ℝ ∞ (fun y => legsMat (legs (a y))) x :=
    contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp (contDiffAt_pi.mp ha j).snd.fst i
  exact contDiffAt_const.add he

omit [Kinematics] L in
lemma cd_br (hs : ContDiffAt ℝ ∞ s x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => (s y).br (b y)) x := by
  simp_rw [show ∀ a b : TAlg, a.br b = TAlg.ofMat (a.mat*b.mat - b.mat*a.mat) from
    fun a b => by rw [← TAlg.mat_br, TAlg.ofMat_mat]]
  have h := TAlg.cd_mat hs
  have h' := TAlg.cd_mat hb
  exact TAlg.cd_ofMat ((h.matrix_mul h').sub (h'.matrix_mul h))

lemma cd_multiplier_inv (hs : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => (multiplier (s y))⁻¹) x :=
  (L.smooth_multiplier.comp_contDiffAt x hs).matrix_inv (L.multiplier_det _)

lemma cd_tilt (hs : ContDiffAt ℝ ∞ s x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => tilt (s y) (b y)) x := by
  have j := L.smooth_tilt.comp_contDiffAt x (hs.prodMk hb)
  exact j

lemma cd_jacWarp (hs : ContDiffAt ℝ ∞ s x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => jacWarp (s y) (v y)) x := by
  have h : ContDiffAt ℝ ∞ (fun y i => tilt (s y) (v y i)) x :=
    contDiffAt_pi.mpr fun i => L.cd_tilt hs (contDiffAt_pi.mp hv i)
  exact (L.cd_multiplier_inv hs).matrix_mul (cd_cofr h)

lemma cd_diffWarp (hs : ContDiffAt ℝ ∞ s x) (hv : ContDiffAt ℝ ∞ v x)
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => diffWarp (s y) (v y) (a y)) x := by
  have hr := L.smooth_rotor.comp_contDiffAt x hs
  have h := slotCd_push (L.cd_jacWarp hs hv).matrix_transpose ha
  exact contDiffAt_pi.mpr fun i => (L.cd_tilt hs (contDiffAt_pi.mp hv i)).add
    (cd_gaugeA hr (L.rotor_gauge _).det_ne contDiffAt_const (contDiffAt_pi.mp h i))

lemma cd_warp (hs : ContDiffAt ℝ ∞ s x) (hv : ContDiffAt ℝ ∞ v x)
    {u : D → Raw} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => warp (s y) (v y) (u y)) x := by
  have h := cd_gaugeRawAt (L.smooth_rotor.comp_contDiffAt x hs) (L.rotor_gauge _)
    (contDiffAt_const (c := 0)) (cd_pullRawAt (L.cd_jacWarp hs hv) hu)
  have ha : ContDiffAt ℝ ∞ (fun y => diff (u y)) x := hu.snd.fst.sub contDiffAt_const
  exact h.fst.prodMk ((contDiffAt_const.add (L.cd_diffWarp hs hv ha)).prodMk h.snd.snd)

lemma cd_errorWarp [TransformAPI] (hs : ContDiffAt ℝ ∞ s x) (hv : ContDiffAt ℝ ∞ v x)
    {r : D → Res} (hr : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun y => errorWarp (s y) (v y) (r y)) x :=
  cd_gaugeRes (L.smooth_rotor.comp_contDiffAt x hs) (L.rotor_gauge _)
    (cd_pullRes (L.cd_jacWarp hs hv) hr)

lemma cd_currentWarp (hs : ContDiffAt ℝ ∞ s x) (hv : ContDiffAt ℝ ∞ v x)
    {r : D → Current} (hr : ContDiffAt ℝ ∞ r x) :
    ContDiffAt ℝ ∞ (fun y => currentWarp (s y) (v y) (r y)) x := by
  have h := slotCd_push (contDiff_adjugate.comp_contDiffAt x (L.cd_jacWarp hs hv)) hr
  exact contDiffAt_pi.mpr fun i => cd_gaugeY (L.smooth_rotor.comp_contDiffAt x hs)
    (L.rotor_gauge _) (contDiffAt_pi.mp h i)

lemma cd_driveRow (hs : ContDiffAt ℝ ∞ s x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (i : Fin 4) (h : (cofr (a x)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => driveRow (s y) (a y) i (b y)) x := by
  let w y := (cofr (a y))⁻¹ *ᵥ (multiplier (s y))⁻¹ *ᵥ ((b y).e + leg i)
  have hw : ContDiffAt ℝ ∞ w x :=
    ((cd_cofr ha).matrix_inv h).matrix_mulVec ((L.cd_multiplier_inv hs).matrix_mulVec
      (hb.snd.fst.add contDiffAt_const))
  have hj : ContDiffAt ℝ ∞ (fun y => ∑ j, w y j • a y j) x :=
    ContDiffAt.sum fun j _ => (contDiffAt_pi.mp hw j).smul (contDiffAt_pi.mp ha j)
  have hsub := hb.sub (cd_gaugeA (L.smooth_rotor.comp_contDiffAt x hs)
    (L.rotor_gauge _).det_ne (contDiffAt_const (c := 0)) hj)
  have ht := L.smooth_tilt_symm.comp_contDiffAt x (hs.prodMk hsub)
  exact ht

end

omit L in
lemma linear_errorWarp [TransformAPI] (s v) : IsLinearMap ℝ (errorWarp s v) where
  map_add := by
    intro a b
    rw [errorWarp, (linear_pullRes _).map_add, (linear_gaugeRes _).map_add]
    rfl
  map_smul := by
    intro c a
    rw [errorWarp, (linear_pullRes _).map_smul, (linear_gaugeRes _).map_smul]
    rfl

omit L in
lemma currentWarp_of_zero (s v) : currentWarp s v 0 = 0 := by
  rw [currentWarp, pull₃_zero_current, gaugeCurrent_zero]

lemma smooth_jacWarp : ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg => jacWarp x.1 x.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    L.cd_jacWarp contDiffAt_fst contDiffAt_snd

lemma smooth_diffWarp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Frm TAlg => diffWarp x.1 x.2.1 x.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    L.cd_diffWarp contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

lemma smooth_warp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Raw => warp x.1 x.2.1 x.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    L.cd_warp contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

lemma smooth_errorWarp [TransformAPI] :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Res => errorWarp x.1 x.2.1 x.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    L.cd_errorWarp contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

lemma smooth_currentWarp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Current => currentWarp x.1 x.2.1 x.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    L.cd_currentWarp contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

lemma smooth_driveRow (i) {x : TAlg × Frm TAlg × TAlg} (h : (cofr x.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : TAlg × Frm TAlg × TAlg => driveRow y.1 y.2.1 i y.2.2) x :=
  L.cd_driveRow contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd i h

lemma smooth_drive {x : TAlg × Frm TAlg × TAlg} (h : (cofr x.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : TAlg × Frm TAlg × TAlg => drive y.1 y.2.1 y.2.2) x :=
  (L.smooth_driveRow _ h).sub (cd_br contDiffAt_const contDiffAt_fst)

end Laws

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Model
