module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Radial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Curvature of the static metric; static API instance

We check the vacuum equations in isotropic coordinates. To shorten the
calculation we do it up to a conformal factor, working with a static
lapse over Euclidean space.

For Weyl vanishing at Scri we give a direct comparison: in the Bondi
form of the physical metric, removing the mass term gives Minkowski.
In the unphysical metric this changes nothing through second order at
Scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

section
open SmoothBranching.Extensions
open scoped RealArith
open _root_.Filter _root_.Set Topology Raw Coord
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {p : V 4}

lemma t3_pd {w : V 4 → T3 4} (dw : DifferentiableAt ℝ w p) (a b c d : Fin 4) :
    pd d (fun q => w q a b c) p = pd d w p a b c := by
  have da := differentiableAt_pi.mp dw a
  rw [pd_apply (differentiableAt_pi.mp da b), pd_apply da, pd_apply dw]

namespace Warped

/-! ### Minus lapse squared plus flat 3-space -/

/-- Negative lapse squared, and unit spatial entries. -/
def entries (l : ℝ) (a : Fin 4) := if a = 0 then -(l^2) else 1

def g (n : V 4 → ℝ) (p : V 4) : Mat 4 4 :=
  Matrix.diagonal (entries (n p))

structure Good (n : V 4 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 n p
  ne : n p ≠ 0

/-- Template for connection coefficients. -/
def template (U V : Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  if a = 0 then
    if b = 0 then U c else if c = 0 then U b else 0
  else
    if b = 0 ∧ c = 0 then V a else 0

variable {n : V 4 → ℝ}

namespace Good
variable (hn : Good n p)
include hn

lemma diff : DifferentiableAt ℝ n p :=
  hn.cd.differentiableAt (by decide)

lemma eventually : ∀ᶠ q in 𝓝 p, Good n q := by
  filter_upwards [hn.cd.eventually (by decide), hn.cd.continuousAt.eventually_ne hn.ne]
    with q hc he using ⟨hc, he⟩

lemma metric : IsMetricAt 2 (g n) p where
  contDiffAt := by
    refine contDiffAt_matrix.mpr fun i j => ?_
    simp only [g, Matrix.diagonal_apply, entries]
    split_ifs
    · exact (hn.cd.pow _).neg
    all_goals exact contDiffAt_const
  eventually_isSymm := Eventually.of_forall fun _ => Matrix.isSymm_diagonal _
  det_ne := by
    rw [g, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [entries, hn.ne]

lemma inv : (g n p)⁻¹ = Matrix.diagonal (entries (n p)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [g, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  by_cases hi : i = 0 <;> simp [entries, hn.ne, hi]

lemma sum_inv (a : Fin 4) (f : Fin 4 → ℝ) :
    ∑ b, (g n p)⁻¹ a b * f b = entries (n p)⁻¹ a * f a := by
  simp [hn.inv, Matrix.diagonal_apply]

lemma d_g (d a b : Fin 4) :
    pd d (g n) p a b =
      if a = 0 ∧ b = 0 then -2 * n p * pd d n p else 0 := by
  rw [← pd_matrix_elem (hn.metric.contDiffAt.differentiableAt (by decide))]
  simp only [g, Matrix.diagonal_apply, entries, sq]
  by_cases e : a = b
  · subst b
    by_cases e : a = 0
    · simp only [e, and_self, ite_true, pd_fun_neg, pd_fun_mul hn.diff hn.diff]
      rarith
    simp [e, pd_const]
  · rw [ite_eq_right (mt (fun h => h.left.trans h.right.symm) e)]
    simp [e, pd_const]

lemma Γ (a b c : Fin 4) :
    christ (g n) p a b c =
      template (fun i => pd i n p / n p) (fun i => n p * pd i n p) a b c := by
  rw [christ, hn.sum_inv]
  simp only [hn.d_g, entries, template]
  cases a using Fin.cases <;> cases b using Fin.cases <;> cases c using Fin.cases <;>
    simp <;> field_simp [hn.ne]

lemma dΓ (d a b c : Fin 4) :
    pd d (christ (g n)) p a b c =
      template
        (fun i => (pd d (pd i n) p * n p - pd i n p * pd d n p) / n p ^ 2)
        (fun i => pd d n p * pd i n p + n p * pd d (pd i n) p) a b c := by
  rw [← t3_pd ((hn.metric.christ_contDiffAt (s := 1) le_rfl).differentiableAt (by decide))]
  have he : (fun q => christ (g n) q a b c) =ᶠ[𝓝 p]
      fun q => template (fun i => pd i n q / n q) (fun i => n q * pd i n q) a b c :=
    hn.eventually.mono fun _ h => h.Γ ..
  rw [he.pd_eq]
  have hd (i) := (hn.cd.pd (m := 1) i le_rfl).differentiableAt (by decide)
  have hr (i) := ((DA.ofDiff (hd i) (Pi.single d 1)).div (DA.ofDiff hn.diff _) hn.ne).eq
  unfold template
  split_ifs
  · exact hr _
  · exact hr _
  · exact pd_const _
  · exact pd_fun_mul hn.diff (hd _)
  · exact pd_const _

omit hn in
lemma sum4 (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + ∑ i : Fin 3, f i.succ := Fin.sum_univ_succ f

lemma Ric_space (i j : Fin 3) :
    ricci (g n) p i.succ j.succ = -pd j.succ (pd i.succ n) p / n p := by
  simp [ricci, riemannUp, hn.dΓ, hn.Γ, template, ↓sum4]
  field_simp [hn.ne]
  rarith

lemma Ric_mixed (i : Fin 3) : ricci (g n) p i.succ 0 = 0 := by
  simp [ricci, riemannUp, hn.dΓ, hn.Γ, template, ↓sum4]

end Good

/-- Spatial Laplacian. -/
def laplacian (n : V 4 → ℝ) (p : V 4) : ℝ :=
  ∑ i : Fin 3, pd i.succ (pd i.succ n) p

/-- Spatial gradient dot product. -/
def dot (n u : V 4 → ℝ) (p : V 4) : ℝ :=
  ∑ i : Fin 3, pd i.succ n p * pd i.succ u p

namespace Good
variable (hn : Good n p)
include hn

lemma Ric_time : ricci (g n) p 0 0 = n p * laplacian n p := by
  simp [ricci, riemannUp, hn.dΓ, hn.Γ, template, ↓sum4]
  rw [laplacian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hn.ne]
  rarith

lemma scal : scalar (g n) p = -(2 * laplacian n p / n p) := by
  simp only [scalar, hn.sum_inv]
  rw [sum4]
  simp only [hn.Ric_time, hn.Ric_space, entries, ite_true, Fin.succ_ne_zero, ite_false, one_mul,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [← laplacian]
  field_simp [hn.ne]
  rarith

variable {u : V 4 → ℝ} (hu : pd 0 u =ᶠ[𝓝 p] fun _ => 0)

lemma Hess_space (u : V 4 → ℝ) (i j : Fin 3) :
    hessian (g n) u p i.succ j.succ = pd i.succ (pd j.succ u) p := by
  simp [hessian, hn.Γ, template]

include hu

lemma Hess_mixed (i : Fin 3) : hessian (g n) u p i.succ 0 = 0 := by
  simp [hessian, hn.Γ, template, sum4, hu.eq_of_nhds, hu.pd_eq, pd_const]

lemma Hess_time : hessian (g n) u p 0 0 = -(n p * dot n u p) := by
  simp [hessian, hn.Γ, template, sum4, hu.eq_of_nhds, hu.pd_eq, pd_const, dot, Finset.mul_sum, mul_assoc]

lemma grad_sq : (∑ i, pd i u p * gradUp (g n) u p i) = dot u u p := by
  simp [sum4, hu.eq_of_nhds, gradUp, hn.inv, Matrix.mulVec_diagonal, entries, dot]

end Good

/-- Reduced static conformal vacuum equations. -/
structure Vacuum (n u : V 4 → ℝ) (p : V 4) : Prop where
  space (i j : Fin 3) :
    -(u p ^ 2 * pd j.succ (pd i.succ n) p) + (2 * n p * u p) * pd i.succ (pd j.succ u) p +
      (u p ^ 2 * laplacian n p / 3 - n p * dot u u p) * (if i = j then 1 else 0) = 0
  time :
    2 * u p ^ 2 * laplacian n p / 3 - 2 * u p * dot n u p + n p * dot u u p = 0

lemma Good.vanish {u : V 4 → ℝ} {h : V 4 → Mat 4 4} [CurvatureAPI] [ConformalAPI]
    (hn : Good n p) (hh : IsMetricAt 2 h p) (hu : ContDiffAt ℝ 2 u p)
    (hst : pd 0 u =ᶠ[𝓝 p] fun _ => 0) (hne : u p ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, g n q = u q ^ 2 • h q) (hv : Vacuum n u p) :
    ricci h p = 0 := by
  have scalar_eq : n p * scalar (g n) p = -(2 * laplacian n p) := by
    rw [hn.scal, mul_neg, mul_div_cancel₀ _ hn.ne]
  have formula (i j) :
      (2 * n p * u p ^ 2) * schouten h p i j =
        u p ^ 2 * (n p * ricci (g n) p i j) +
        (2 * n p * u p) * hessian (g n) u p i j +
        (u p ^ 2 * laplacian n p / 3 - n p * dot u u p) * g n p i j := by
    have hEq := hn.metric.conformal_schouten hh hu hne he
    rw [hn.grad_sq hst, schouten.eq_1 (g n)] at hEq
    have hs := congrArg (fun M => M i j) hEq
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hs
    linear_combination n p * hs - (u p ^ 2 * g n p i j / 6) * scalar_eq
  suffices schouten h p = 0 by simp [hh.ricci_schouten, this]
  have c : 2 * n p * u p ^ 2 ≠ 0 := by simp [hn.ne, hne]
  have mx (i : Fin 3) : schouten h p i.succ 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left c
    rw [formula, hn.Ric_mixed, hn.Hess_mixed hst]
    simp [g]
  ext i j
  rw [Matrix.zero_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · apply (mul_eq_zero.mp _).resolve_left c
    rw [formula, hn.Ric_time, hn.Hess_time hst, g, Matrix.diagonal_apply_eq, entries, ite_eq_left rfl]
    linear_combination n p ^ 2 * hv.time
  · rw [← hh.isSymm_schouten.apply]
    exact mx _
  · exact mx _
  · rename_i i j
    apply (mul_eq_zero.mp _).resolve_left c
    rw [formula, hn.Ric_space, mul_div_cancel₀ _ hn.ne, hn.Hess_space, mul_neg]
    simpa [g, Matrix.diagonal_apply, entries] using hv.space i j

end Warped

namespace Iso

/-! ### Radial Hessian stated in terms of dependence on `a = m / (2ρ)` -/

variable {m : ℝ}

def a (m : ℝ) (p : V 4) : ℝ := A m (rad (sp p))

def s (p : V 4) := (rad (sp p))⁻¹

namespace Good

variable (hp : Good m p)
include hp

lemma plus : 1 + a m p ≠ 0 := hp.ψ_pos.ne'

lemma minus : 1 - a m p ≠ 0 := hp.iso_good.minus.ne'

lemma da_radial (v : V 4) : DA p v (rad ∘ sp) (ang p ⬝ᵥ sp v) :=
  (da_sp p v).chain (da_rad hp.sp_ne _)

lemma da_s (i : Fin 3) : DA p (Pi.single i.succ 1) s (-(s p ^ 2 * ang p i)) := by
  refine ((hp.da_radial _).inv hp.rad_pos.ne').change ?_
  rw [sp_single_succ, dotProduct_single_one, s, inv_pow, Function.comp_apply]
  rarith

lemma da_a (v : V 4) :
    DA p v (a m) (-(a m p * s p) * (ang p ⬝ᵥ sp v)) := by
  refine ((hp.da_radial v).unary (d_A m hp.rad_pos.ne')).change ?_
  rw [a, s, div_eq_mul_inv, Function.comp_apply]
  rarith

lemma da_a_succ (i : Fin 3) :
    DA p (Pi.single i.succ 1) (a m) (-(a m p * s p) * ang p i) :=
  (hp.da_a _).change (by simp [sp_single_succ])

lemma da_ang (i j : Fin 3) :
    DA p (Pi.single i.succ 1) (fun q => ang q j)
      (s p * ((if i = j then 1 else 0) - ang p i * ang p j)) := by
  have hd := (ang_cd hp.sp_ne).differentiableAt (by decide)
  refine (DA.ofDiff (differentiableAt_pi.mp hd j) _).change ?_
  change pd i.succ (fun q => ang q j) p = _
  rw [pd_apply hd, pd, d_ang hp.sp_ne, sp_single_succ]
  simp [s, Pi.single_apply, eq_comm]

lemma cd_a : ContDiffAt ℝ 2 (a m) p :=
  (hp.A_cd.comp p (f := fun q => (m,q))
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)

end Good

structure Profile where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  df {x : ℝ} : 1 + x ≠ 0 → HasDerivAt f (f' x) x
  df' {x : ℝ} : 1 + x ≠ 0 → HasDerivAt f' (f'' x) x

namespace Profile
variable (P : Profile)

def eval (m : ℝ) (p : V 4) := P.f (a m p)

variable (hp : Good m p)
include hp

lemma dt : pd 0 (P.eval m) p = 0 :=
  (((hp.da_a (Pi.single 0 1)).unary (P.df hp.plus)).change (by simp [sp_single_zero])).eq

lemma dx (i : Fin 3) :
    pd i.succ (P.eval m) p = -(a m p * s p) * ang p i * P.f' (a m p) :=
  ((hp.da_a_succ i).unary (P.df hp.plus)).eq

lemma dxx (i j : Fin 3) :
    pd i.succ (pd j.succ (P.eval m)) p =
      a m p * s p ^ 2 * ((a m p * P.f'' (a m p) + 3 * P.f' (a m p)) * (ang p i * ang p j) -
        P.f' (a m p) * (if i = j then 1 else 0)) := by
  have he : pd j.succ (P.eval m) =ᶠ[𝓝 p]
      fun q => -(a m q * s q) * ang q j * P.f' (a m q) :=
    hp.eventually.mono fun _ h => P.dx h j
  have ha := hp.da_a_succ i
  rw [he.pd_eq]
  refine ((((ha.mul (hp.da_s i)).neg.mul (hp.da_ang i j)).mul
    (ha.unary (P.df' hp.plus))).change ?_).eq
  rarith

lemma lap :
    Warped.laplacian (P.eval m) p = a m p ^ 2 * s p ^ 2 * P.f'' (a m p) := by
  simp only [Warped.laplacian, P.dxx hp, ite_true, mul_one,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← dotProduct, ang_dot hp.sp_ne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rarith

lemma dot (Q : Profile) :
    Warped.dot (P.eval m) (Q.eval m) p =
      a m p ^ 2 * s p ^ 2 * P.f' (a m p) * Q.f' (a m p) := by
  rw [Warped.dot, ← mul_one (_ * Q.f' _), ← ang_dot hp.sp_ne, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.dx hp, Q.dx hp]
  rarith

end Profile

/-! ### Substitution into the reduced equations -/

/-- Conformal factor dividing out the spatial coefficient. -/
def scaleProfile : Profile where
  f x := 1 / (1+x)^2
  f' x := -2 / (1+x)^3
  f'' x := 6 / (1+x)^4
  df {x} hx := by
    refine ((hasDerivAt_const x (1:ℝ)).fun_div (((hasDerivAt_id' x).const_add 1).fun_pow 2)
      (pow_ne_zero _ hx)).congr_deriv ?_
    field_simp
    ring
  df' {x} hx := by
    refine ((hasDerivAt_const x (-2:ℝ)).fun_div (((hasDerivAt_id' x).const_add 1).fun_pow 3)
      (pow_ne_zero _ hx)).congr_deriv ?_
    field_simp
    ring

/-- Lapse in the conformal metric. -/
def lapseProfile : Profile where
  f x := (1-x) / (1+x)^3
  f' x := (-4+2*x) / (1+x)^4
  f'' x := (18-6*x) / (1+x)^5
  df {x} hx := by
    have h := hasDerivAt_id' x
    refine ((h.const_sub 1).fun_div ((h.const_add 1).fun_pow 3) (pow_ne_zero _ hx)).congr_deriv ?_
    field_simp
    ring
  df' {x} hx := by
    have h := hasDerivAt_id' x
    refine (((h.const_mul 2).const_add (-4)).fun_div ((h.const_add 1).fun_pow 4)
      (pow_ne_zero _ hx)).congr_deriv ?_
    field_simp
    ring

namespace Good

variable (hp : Good m p)
include hp

lemma vacuum : Warped.Vacuum (lapseProfile.eval m) (scaleProfile.eval m) p where
  space i j := by
    rw [lapseProfile.dxx hp, scaleProfile.dxx hp, lapseProfile.lap hp, scaleProfile.dot hp]
    simp only [eq_comm (a := j) (b := i), Profile.eval, lapseProfile, scaleProfile]
    field_simp [hp.plus]
    rarith
  time := by
    rw [lapseProfile.lap hp, lapseProfile.dot hp, scaleProfile.dot hp]
    simp only [Profile.eval, lapseProfile, scaleProfile]
    field_simp [hp.plus]
    rarith

lemma conf :
    Warped.g (lapseProfile.eval m) p = scaleProfile.eval m p ^ 2 • iso m p := by
  rw [Warped.g, metric_eq, ← Matrix.diagonal_smul]
  congr 1
  ext i
  cases i using Fin.cases <;>
    simp [Warped.entries, lapse, ψ, Profile.eval, lapseProfile, scaleProfile, a] <;>
    field_simp [hp.iso_good.plus.ne']

lemma ricci_zero [CurvatureAPI] [ConformalAPI] : ricci (iso m) p = 0 := by
  have hu : ContDiffAt ℝ 2 (scaleProfile.eval m) p :=
    contDiffAt_const.div ((contDiffAt_const.add hp.cd_a).pow 2) (pow_ne_zero _ hp.plus)
  have hne : scaleProfile.eval m p ≠ 0 :=
    div_ne_zero one_ne_zero (pow_ne_zero _ hp.plus)
  have hn : Warped.Good (lapseProfile.eval m) p :=
    ⟨(contDiffAt_const.sub hp.cd_a).div ((contDiffAt_const.add hp.cd_a).pow 3)
      (pow_ne_zero _ hp.plus), div_ne_zero hp.minus (pow_ne_zero _ hp.plus)⟩
  exact hn.vanish (hp.metric.of_le (by decide)) hu
    (hp.eventually.mono fun _ h => scaleProfile.dt h) hne
    (hp.eventually.mono fun _ h => h.conf) hp.vacuum

end Good
end Iso

variable {m : ℝ}

section
variable [CurvatureAPI] [ConformalAPI]

lemma mkIsoFacts [SecondAPI] (hp : Iso.Good m p) : IsoFacts m p where
  cd_joint := hp.cd_joint
  metric := hp.metric
  sliced := hp.sliced
  ricci := hp.ricci_zero
  sliceData := Iso.slice_data hp

lemma Bulk.ricci_zero (hp : Bulk m p) : ricci (Far.phys (h m)) p = 0 := by
  rw [← ricci_congr hp.pull_Ξ_germ,
    (hp.good_Ξ.metric.of_le (by decide)).ricci_pullback
      (hp.Ξ_smooth.cd.of_le (by decide)) hp.det_Ξ,
    pullback, hp.good_Ξ.ricci_zero]
  simp [pull]

end

namespace Compare

/-! ### Dependence on the 2-jet -/

abbrev JetOne := Mat 4 4 × (Fin 4 → Mat 4 4)

def gamma (t : JetOne) : T3 4 := fun i j k =>
  2⁻¹ * ∑ l, t.1⁻¹ i l * (t.2 j k l + t.2 k j l - t.2 l j k)

lemma gamma_diff {t : JetOne} (ht : t.1.det ≠ 0) : DifferentiableAt ℝ gamma t := by
  have hL : DifferentiableAt ℝ (fun t => t.1⁻¹) t := differentiableAt_fst.matrix_inv ht
  have hR : DifferentiableAt ℝ Prod.snd t := differentiableAt_snd
  have h (i) := (differentiableAt_pi.mp hR i).matrix_elem
  exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
    differentiableAt_pi.mpr fun k => (differentiableAt_const (2:ℝ)⁻¹).mul
      (.fun_sum fun l _ => (hL.matrix_elem i l).mul (((h j k l).add (h k j l)).sub (h l j k)))

variable {g k : V 4 → Mat 4 4}

lemma d_christ (hg : IsMetricAt 2 g p) (i : Fin 4) :
    pd i (christ g) p =
      fderiv ℝ gamma (g p, fun j => pd j g p) (pd i g p, fun j => pd i (pd j g) p) := by
  have h := hg.contDiffAt
  have hg' := h.differentiableAt (by decide)
  have hd (j) := (h.pd (m := 1) j le_rfl).differentiableAt (by decide)
  have hd' := differentiableAt_pi.mpr hd
  refine (pd_comp (i := i) (g := gamma) ?_ (hg'.prodMk hd')).trans ?_
  · exact gamma_diff hg.det_ne
  · rw [pd_prodMk hg' hd', pd_pi hd]

lemma weyl_jet (hg : IsMetricAt 2 g p) (hk : IsMetricAt 2 k p)
    (he : g p = k p) (he' : ∀ i, pd i g p = pd i k p)
    (he'' : ∀ i j, pd i (pd j g) p = pd i (pd j k) p) :
    weyl g p = weyl k p := by
  have hΓ : christ g p = christ k p := by unfold christ; simp only [he, he']
  have hd (i) : pd i (christ g) p = pd i (christ k) p := by
    simp only [d_christ hg, d_christ hk, he, he', he'']
  have hr : riemannUp g p = riemannUp k p := by unfold riemannUp; simp only [hΓ, hd]
  unfold weyl riemann schouten scalar ricci
  rw [he, hr]

lemma weyl_contact {u : V 4 → ℝ} {b : V 4 → Mat 4 4}
    (hg : IsMetricAt 2 g p) (hk : IsMetricAt 2 k p)
    (hu : ContDiffAt ℝ 2 u p) (hb : ContDiffAt ℝ 2 b p)
    (u0 : u p = 0) (b0 : b p = 0) (b1 : ∀ i, pd i b p = 0)
    (he : (fun q => g q - k q) =ᶠ[𝓝 p] fun q => u q • b q) :
    weyl g p = weyl k p := by
  have dd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
      (hf : ContDiffAt ℝ 2 f p) (i : Fin 4) : DifferentiableAt ℝ (pd i f) p :=
    (hf.pd (m := 1) i le_rfl).differentiableAt (by decide)
  have h2 : (2 : ℕ∞ω) ≠ ∞ := by decide
  have d2 : (2 : ℕ∞ω) ≠ 0 := by decide
  have h1 (i) : (fun q => pd i g q - pd i k q) =ᶠ[𝓝 p]
      fun q => pd i u q • b q + u q • pd i b q := by
    filter_upwards [hg.contDiffAt.eventually h2, hk.contDiffAt.eventually h2, hu.eventually h2,
      hb.eventually h2, he.eventuallyEq_nhds] with q dg dk du db h
    rw [← pd_fun_sub (dg.differentiableAt d2) (dk.differentiableAt d2), h.pd_eq,
      pd_fun_smul (du.differentiableAt d2) (db.differentiableAt d2)]
  refine weyl_jet hg hk (sub_eq_zero.mp ?_) (fun i => sub_eq_zero.mp ?_)
    (fun i j => sub_eq_zero.mp ?_)
  · rw [he.eq_of_nhds, u0, zero_smul]
  · rw [(h1 i).eq_of_nhds, u0, b0, zero_smul, smul_zero, zero_add]
  · have db := hb.differentiableAt d2
    have du := hu.differentiableAt d2
    rw [← pd_fun_sub (dd hg.contDiffAt j) (dd hk.contDiffAt j), (h1 j).pd_eq,
      pd_fun_add ((dd hu j).fun_smul db) (du.fun_smul (dd hb j)),
      pd_fun_smul (dd hu j) db, pd_fun_smul du (dd hb j)]
    simp [b0, u0, b1]

lemma weyl_cubic {u : V 4 → ℝ} {b : V 4 → Mat 4 4}
    (hg : IsMetricAt 2 g p) (hk : IsMetricAt 2 k p)
    (hu : ContDiffAt ℝ 2 u p) (hb : ContDiffAt ℝ 2 b p)
    (h0 : u p = 0) (he : ∀ q, g q - k q = u q ^ 3 • b q) :
    weyl g p = weyl k p := by
  refine weyl_contact hg hk hu ((hu.mul hu).fun_smul hb) h0 (by simp [h0]) ?_ ?_
  · intro i
    have du := hu.differentiableAt (by decide)
    rw [pd_fun_smul (du.fun_mul du) (hb.differentiableAt (by decide)), pd_fun_mul du du]
    simp [h0]
  · exact Eventually.of_forall fun q => (he q).trans (by dsimp only; rw [smul_smul, pow_succ', sq])

/-! ### Massless comparison metric -/

def cov (m : ℝ) (p : V 4) : V 4 :=
  fun i => pd i (ret m ∘ sp) p

def term (m : ℝ) (p : V 4) : Mat 4 4 :=
  (2*m / L m p) • Matrix.vecMulVec (cov m p) (cov m p)

def comparison (m : ℝ) (p : V 4) : Mat 4 4 :=
  h m p - (Far.y p ^ 3) • term m p

lemma cov_dot (v : V 4) : cov m p ⬝ᵥ v = fderiv ℝ (ret m ∘ sp) p v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

lemma term_sym : (term m p).IsSymm := by
  refine Matrix.IsSymm.smul ?_ _
  ext i j
  exact mul_comm _ _

lemma cd_U (hp : Zone m p) : ContDiffAt ℝ ∞ (ret m ∘ sp) p :=
  hp.outer.ret_smooth.cd.comp p contDiff_sp.contDiffAt

lemma cd_term (hp : Zone m p) : ContDiffAt ℝ ∞ (term m) p := by
  have hc : ContDiffAt ℝ ∞ (cov m) p :=
    contDiffAt_pi.mpr fun i => (cd_U hp).pd i (by decide)
  exact (contDiffAt_const.div hp.L_smooth.cd hp.L_pos.ne').fun_smul (vecMulVec_cd hc hc)

lemma metric (hp : Zone m p) (hy : Far.y p = 0) : IsMetricAt 2 (comparison m) p where
  contDiffAt := (hp.h_smooth.cd.sub
    (((Far.contDiffAt_y hp.sp_ne).pow 3).fun_smul (cd_term hp))).of_le (by decide)
  eventually_isSymm := hp.metric.eventually_isSymm.mono fun _ hs => hs.sub (term_sym.smul _)
  det_ne := by simpa [comparison, hy] using hp.metric.det_ne

/-- Flat coordinates (retarded time plus areal radius, areal position). -/
def flatMap (m : ℝ) (p : V 4) : V 4 :=
  tx (ret m (sp p) + r m p) (r m p • ang p)

lemma cd_flat (hp : Bulk m p) : ContDiffAt ℝ ∞ (flatMap m) p :=
  ((cd_U hp.zone).add hp.r_smooth.cd).tx
    (hp.r_smooth.cd.fun_smul (ang_cd hp.zone.sp_ne))

lemma d_flat (hp : Bulk m p) (v : V 4) :
    fderiv ℝ (flatMap m) p v =
      tx (fderiv ℝ (ret m ∘ sp) p v + fderiv ℝ (r m) p v)
        (r m p • fderiv ℝ ang p v + fderiv ℝ (r m) p v • ang p) := by
  have hr := DA.ofCd hp.r_smooth.cd v
  exact (((DA.ofCd (cd_U hp.zone) v).add hr).tx'
    (hr.smul (DA.ofCd (ang_cd hp.zone.sp_ne) v))).eq

lemma pull_flat (hp : Bulk m p) :
    comparison m p = Far.y p ^ 2 • pullback (flatMap m) (fun _ => eta 4) p := by
  have he : h m p = Far.y p ^ 2 • Far.phys (h m) p := by
    rw [Far.phys, smul_smul, ← mul_pow, mul_inv_cancel₀ hp.y_ne, one_pow, one_smul]
  refine bil_ext fun v w => ?_
  rw [comparison, sub_bil, he, smul_bil, hp.bondi, smul_bil, term, smul_bil, bil_vecMulVec,
    cov_dot, cov_dot, smul_bil, pull_bil, bil_eta, d_flat hp, d_flat hp, H_r]
  have hd : fderiv ℝ ang p v ⬝ᵥ ang p = 0 := by rw [dotProduct_comm, ang_orth hp.zone.sp_ne]
  simp only [tx_zero, sp_tx, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hd, ang_dot hp.zone.sp_ne, ang_orth hp.zone.sp_ne]
  rarith

variable [CurvatureAPI] [ConformalAPI]

lemma weyl_bulk (hp : Bulk m p) (hk : IsMetricAt 2 (comparison m) p) :
    weyl (comparison m) p = 0 := by
  have hn : (jacmat (flatMap m) p).det ≠ 0 := by
    intro hh
    apply hk.det_ne
    rw [pull_flat hp, Matrix.det_smul, pullback, det_pull, hh]
    simp
  have he : IsMetricAt 2 (fun _ => eta 4) (flatMap m p) :=
    ⟨contDiffAt_const, Eventually.of_forall (fun _ => (lorentz_eta 4).isSymm),
      (lorentz_eta 4).det_ne⟩
  have hf : ContDiffAt ℝ 3 (flatMap m) p := (cd_flat hp).of_le (by decide)
  rw [hk.conformal_weyl (he.pullback hf hn) (Far.contDiffAt_y hp.zone.sp_ne) hp.y_ne
      (hp.eventually.mono fun _ h => pull_flat h),
    he.weyl_pullback hf hn, weyl_const, Pi.zero_apply]
  have h0 (A : Mat 4 4) : pull4 0 A = 0 := by
    ext
    simp [pull4, eval4]
  rw [h0, smul_zero]

lemma weyl_scri (hp : Zone m p) (h0 : p 0 = 0) : weyl (h m) p = 0 := by
  have hy := Far.y_eq_zero.mpr h0
  have hk := metric hp hy
  rw [weyl_cubic (hp.metric.of_le (by decide)) hk (Far.contDiffAt_y hp.sp_ne)
    ((cd_term hp).of_le (by decide)) hy (fun q => by simp [comparison])]
  have hc := (hk.weyl_contDiffAt (s := 0) le_rfl).continuousAt
  have ht : Tendsto (fun t => tx t (sp p)) (𝓝[≠] 0) (𝓝 p) := by
    simpa only [id_eq, ← h0, tx_sp] using
      (continuousAt_id (x := (0 : ℝ))).tx (continuousAt_const (y := sp p))
        |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp ht) tendsto_const_nhds ?_
  filter_upwards [ht.eventually hp.eventually, ht.eventually (hk.eventually (by decide)),
    self_mem_nhdsWithin] with t hz hm hn
  exact weyl_bulk ⟨hz, hn⟩ hm

end Compare

public theorem makeAPI [CurvatureAPI] [ConformalAPI] [SecondAPI] : API where
  outerFacts := mkOuterFacts
  zoneFacts := mkZoneFacts
  interiorFacts := mkInteriorFacts
  bottomFacts := mkBottomFacts
  isoFacts := mkIsoFacts
  stereoFacts := mkStereoFacts
  metric_phys hp h0 := Bulk.metric ⟨hp, h0⟩
  ricci_phys hp h0 := Bulk.ricci_zero ⟨hp, h0⟩
  weyl_scri := Compare.weyl_scri
  bend_cd R hp := hp.bend_cd R
  bend_det R hp := hp.bend_det R
  d_bend := Outer.d_bend
  sliced_bend := make_sliced_bend
  massPar_continuous := mass_cont
  F_flat := make_F_flat
  L_flat := make_L_flat
  lap_flat := make_lap_flat
  Ξ_flat := make_Ξ_flat
  iso_flat := Iso.flat
  iso_smul := Iso.scale

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Static.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static
