module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.DN
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.DN
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Transport of critical slots in an optical patch

Use coordinates `Y, t, angles`. Let `S` denote Schouten. Put
`T = (-Y, 1, b)`, where `b` is shift, giving the incoming derivative
(direction of the height gradient). The transport identity here
features only integrable coefficient errors:

`(T·∂ - 1) X = stir(∂_t b, ∂_ang b; X) + drive`.

* Critical slots `X`: density-weighted `S_Yi`, i ≠ Y, `∂Y σ` and `∂Y trS`.
* The stirring term is bilinear.
* The driving terms use only `K, ∂Y b, S_ang-ang`, `Y S_Y-ang` and
  their conormal derivatives.

This follows from the contracted Bianchi and Lie identities. Also,
the critical slots control `Y S_YY` and `∂Y f`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.Critical

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith SmoothBranching.TensorRing.Gen

open SmoothBranching.Far SmoothBranching.Far.Sys SmoothBranching.Coord _root_.Filter _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

@[expose] public section

inductive Slot
  | mixed (i : Fin 3)
  | screen (a b : Fin 2)
  | trace
  deriving Fintype, Inhabited

section
variable (K : V 4 → M)

/-- Volume density (real log also on negative determinants). -/
def vol (z : V 4) := Real.exp (Real.log (K z).det / 2)
def area (z : V 4) := vol K z * (f (K z))⁻¹

abbrev tanIx (i : Fin 3) : Fin 4 := i.succ

/-- Angle index as coordinate index. -/
abbrev ang (a : Fin 2) := tanIx a.succ

def sh (a : Fin 2) (z : V 4) := bsh (K z) a
def sigm (a b : Fin 2) (z : V 4) := σ (K z) a b
def si (a b : Fin 2) (z : V 4) := (σ (K z))⁻¹ a b

def slots (z : V 4) : Slot → ℝ
  | .mixed i => area K z * schouten K z 0 (tanIx i)
  | .screen a b => pd 0 (sigm K a b) z
  | .trace => pd 0 (trS K) z

def flux (a : Fin 2) (i : Fin 3) (z : V 4) :=
  vol K z * ∑ b, si K a b z * schouten K z (ang b) (tanIx i)
def tide (a b : Fin 2) (z : V 4) := f (K z) * Saa K z a b
def tideTrace (z : V 4) :=
  f (K z) * (((σ (K z))⁻¹ * Saa K z) ^ 2).trace

def drive (z : V 4) : Slot → ℝ
  | .mixed i =>
    vol K z * (pd (tanIx i) (trS K) z -
      (∑ a, ∑ b, pd (tanIx i) (si K a b) z * Saa K z a b) / 2) -
    ∑ a, pd (ang a) (flux K a i) z
  | .screen a b =>
    (-2) * (tide K a b z + z 0 * pd 0 (tide K a b) z) -
    ∑ c,
      (pd (ang a) (pd 0 (sh K c)) z * sigm K c b z +
       pd (ang b) (pd 0 (sh K c)) z * sigm K c a z +
       pd 0 (sh K c) z * pd (ang c) (sigm K a b) z)
  | .trace =>
    tideTrace K z + z 0 * pd 0 (tideTrace K) z -
    ∑ c, pd 0 (sh K c) z * pd (ang c) (trS K) z

def wind (z : V 4) (i : Fin 3) (a : Fin 2) := pd (tanIx i) (sh K a) z

def stir (w : Fin 3 → Fin 2 → ℝ) (x : Slot → ℝ) : Slot → ℝ
  | .mixed i =>
    -(∑ a, (w a.succ a * x (.mixed i) + w i a * x (.mixed a.succ)))
  | .screen a b =>
    -(∑ c, (w a.succ c * x (.screen c b) + w b.succ c * x (.screen c a)))
  | .trace => 0

abbrev sSlot (i j : Fin 4) (z : V 4) := schouten K z i j
abbrev entry (i j : Fin 4) (z : V 4) := K z i j

def lower (i j k : Fin 4) (z : V 4) :=
  (pd i (entry K j k) z + pd j (entry K i k) z - pd k (entry K i j) z) / 2

/-- For recovering ∂Y S_ab: lower-order and tangential terms of Cotton. -/
def turn (a b : Fin 2) (z : V 4) :=
  pd (ang b) (sSlot K (ang a) 0) z +
  ((∑ c, ∑ d, si K c d z * lower K 0 (ang a) (ang d) z * sSlot K (ang c) (ang b) z) +
    (z 0 * sSlot K 0 (ang a) z) * sSlot K 0 (ang b) z) -
  ((∑ c, ∑ d, si K c d z * lower K (ang b) (ang a) (ang d) z * sSlot K (ang c) 0 z) +
    sSlot K (ang b) (ang a) z * (z 0 * sSlot K 0 0 z))

/-- Trace correction for that recovery. -/
def residue (z : V 4) :=
  pd 0 (trS K) z +
  (∑ a, ∑ b, ∑ c, ∑ d,
    si K a c z * pd 0 (sigm K c d) z * si K d b z * sSlot K (ang a) (ang b) z) -
  ∑ a, ∑ b, si K a b z * turn K a b z

end

end -- public

variable {K : V 4 → M} {z : V 4} (h : Interior K z)

/-! ## Contracted Bianchi in divergence form -/

include h

lemma dk : DifferentiableAt ℝ K z := h.m1.contDiffAt.differentiableAt one_ne_zero

lemma dv : DifferentiableAt ℝ (vol K) z := by
  unfold vol
  simp only [div_eq_mul_inv]
  exact (((dk h).matrix_det.log h.met.det_ne).mul_const _).exp

lemma vol_identity (i) :
    pd i (vol K) z = vol K z * ∑ j, christ K z j i j := by
  have c : ∑ j, christ K z j i j = ((K z)⁻¹ * pd i K z).trace / 2 := by
    simp only [christ, trace, diag_apply, Matrix.mul_apply]
    tensor_ring! [h.sym.inv.apply]
  have d := ((Real.hasDerivAt_log h.met.det_ne).div_const 2).exp
  unfold vol
  rw [pd_fun_comp d.differentiableAt (dk h).matrix_det, d.hasFDerivAt.fderiv,
    pd_det (dk h) h.met.det_ne, c]
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp [h.met.det_ne]

section
variable [CurvatureAPI] [BianchiAPI]

lemma contracted (k) :
    pd k (trS K) z =
      ∑ i, ∑ j, (K z)⁻¹ i j * nabla K (schouten K) z i j k := by
  rw [h.pd_trS]
  conv_rhs => enter [2, i, 2, j]; rw [h.curl]
  simp only [dStar, Pi.smul_apply]
  tensor_ring! [h.m2.weyl_skew_left, h.m2.trace_weyl, h.sym.inv.apply]

def current (K : V 4 → M) (i k : Fin 4) (z : V 4) :=
  vol K z * ∑ j, (K z)⁻¹ i j * schouten K z j k

lemma divergence (k) :
    ∑ i, pd i (current K i k) z =
      vol K z * (pd k (trS K) z -
        (∑ i, ∑ j, pd k (fun x => (K x)⁻¹ i j) z * schouten K z i j) / 2) := by
  have di := (dk h).matrix_inv h.met.det_ne
  have dp i j := (di.matrix_elem i j).fun_mul (h.diff_s.matrix_elem j k)
  unfold current
  conv_lhs =>
    enter [2, i]
    rw [pd_fun_mul (dv h) (DifferentiableAt.fun_sum (fun j _ => dp i j)),
      pd_fun_sum (fun j _ => dp i j)]
  simp only [pd_fun_mul (di.matrix_elem _ _) (h.diff_s.matrix_elem _ _),
    pd_matrix_elem di, pd_matrix_elem h.diff_s, vol_identity h, contracted h,
    nabla, h.m1.pd_inv]
  tensor_ring! [h.m1.christ_symm, h.s_sym.apply, h.sym.inv.apply]

end

/-! ## Inverse metric and the divergence terms -/

local notation "δ" i:max j:max => (if (i) = (j) then (1 : ℝ) else 0)

omit h in
lemma extend (v : V 2) (j) : up v j = ∑ a, δ j (ang a) * v a := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [ang, tanIx, up0]
  refine Fin.cases ?_ (fun b => ?_) i
  · simp [ang, tanIx]
    rfl
  simp [ang, tanIx]
  rfl

lemma inverse (i j) :
    (K z)⁻¹ i j =
      Sys.N K z i * δ j 0 + Sys.N K z j * δ i 0 +
      ∑ a, ∑ b, si K a b z * δ i (ang a) * δ j (ang b) := by
  rw [h.null_inv ((σ (K z))⁻¹ : Mat 2 2) (fun a => Pi.single a 1)]
  · simp only [extend, L, Pi.neg_apply, Pi.single_apply, si]
    tensor_ring!
  · intro a b
    simp only [bil, mulVec, dotProduct, Pi.single_apply]
    tensor_ring! [inv_mul_delta h.sd]

lemma dsi (a b) : DifferentiableAt ℝ (si K a b) z :=
  (((cd_σ h.m1.contDiffAt).matrix_inv h.sd).matrix_elem a b).differentiableAt one_ne_zero

lemma inverse_pd (k i j) :
    pd k (fun x => (K x)⁻¹ i j) z =
      pd k (Sys.N K) z i * δ j 0 + pd k (Sys.N K) z j * δ i 0 +
      ∑ a, ∑ b, pd k (si K a b) z * δ i (ang a) * δ j (ang b) := by
  rw [(show _ =ᶠ[𝓝 z] _ from h.near.mono fun _ hw => inverse hw i j).pd_eq]
  simp (maxDischargeDepth := 12) only [pd_fun_add, pd_fun_sum, pd_fun_mul, pd_const,
    mul_zero, add_zero, pd_apply h.dN,
    DifferentiableAt.fun_add, DifferentiableAt.fun_sum, DifferentiableAt.fun_mul,
    differentiableAt_const, differentiableAt_pi.mp h.dN, dsi h, implies_true]

lemma sh_pd (k a) :
    pd k (bsh ∘ K) z a = pd k (sh K a) z := (pd_apply h.db a).symm

lemma t_pd (k i) :
    pd k (T K) z i =
      -(δ k 0 * δ i 0) + ∑ a, δ i (ang a) * pd k (sh K a) z := by
  have e := D_T h.db (Pi.single k 1)
  change pd k (T K) z = _ + up (pd k (bsh ∘ K) z) at e
  rw [e, Pi.add_apply, Pi.smul_apply, extend]
  simp only [L, Pi.neg_apply, Pi.single_apply, sh_pd h, smul_eq_mul, mul_neg, eq_comm]

lemma n_pd (k : Fin 3) (i) :
    pd (tanIx k) (Sys.N K) z i =
      (f (K z))⁻¹ * ((∑ a, δ i (ang a) * wind K z k a) -
        pd (tanIx k) (f ∘ K) z * Sys.N K z i) := by
  have e : T K =ᶠ[𝓝 z] (f ∘ K) • Sys.N K := h.near.mono fun _ hw => hw.t_eq
  have d := t_pd h (tanIx k) i
  rw [e.pd_eq, pd_smul h.df h.dN] at d
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    show tanIx k ≠ 0 from Fin.succ_ne_zero k,
    ↓reduceIte, zero_mul, neg_zero, zero_add] at d
  unfold wind
  rw [← eq_sub_of_add_eq' d, inv_mul_cancel_left₀ h.fp.ne']

lemma dt : DifferentiableAt ℝ (T K) z :=
  (h.df.smul h.dN).congr_of_eventuallyEq (h.near.mono fun _ hw => hw.t_eq)

section
variable [CurvatureAPI] [BianchiAPI]

lemma current_shape (k : Fin 3) (i) :
    current K i (tanIx k) z =
      T K z i * slots K z (.mixed k) +
      ∑ a, δ i (ang a) * flux K a k z := by
  have ep : Sys.N K z i = (f (K z))⁻¹ * T K z i := rfl
  simp only [current, inverse h, slots, area, flux]
  -- replace the product T^i/f on the right by N^i
  rw [show T K z i * (vol K z * (f (K z))⁻¹ * schouten K z 0 (tanIx k)) =
        vol K z * Sys.N K z i * schouten K z 0 (tanIx k) by rw [ep]; ring]
  tensor_ring! [h.s_N_contract]

omit [CurvatureAPI] [BianchiAPI] in
lemma ds (k : Fin 3) : DifferentiableAt ℝ (fun x => slots K x (.mixed k)) z :=
  ((dv h).mul (h.df.inv h.fp.ne')).mul (h.diff_s.matrix_elem _ _)

omit [CurvatureAPI] [BianchiAPI] in
lemma dflux (a k) : DifferentiableAt ℝ (flux K a k) z :=
  (dv h).mul <| .fun_sum fun b _ => (dsi h _ b).mul (h.diff_s.matrix_elem _ _)

lemma current_pd (k : Fin 3) (i) :
    pd i (current K i (tanIx k)) z =
      pd i (T K) z i * slots K z (.mixed k) +
      T K z i * pd i (fun x => slots K x (.mixed k)) z +
      ∑ a, δ i (ang a) * pd i (flux K a k) z := by
  rw [(show _ =ᶠ[𝓝 z] _ from h.near.mono fun _ hw => current_shape hw k i).pd_eq]
  simp (maxDischargeDepth := 12) only [pd_fun_add, pd_fun_sum, pd_fun_mul, pd_const,
    zero_mul, zero_add, pd_apply (dt h),
    DifferentiableAt.fun_sum, DifferentiableAt.fun_mul, implies_true,
    differentiableAt_const, differentiableAt_pi.mp (dt h), ds h, dflux h]

lemma transport_mixed (k : Fin 3) :
    D (fun x => slots K x (.mixed k)) z (T K z) - slots K z (.mixed k) =
      stir (wind K z) (slots K z) (.mixed k) + drive K z (.mixed k) := by
  rw [← sub_eq_zero, ← sub_eq_zero.mpr (divergence h (tanIx k))]
  have ea a b : Saa K z a b = schouten K z (ang a) (ang b) := rfl
  simp only [current_pd h, t_pd h, inverse_pd h, n_pd h, D_sum, stir, drive, slots, area, wind, ea]
  tensor_ring! [h.s_N_contract, h.s_sym.apply]

end

/-! ## Differentiated screen equation -/

lemma lie_component [CurvatureAPI] (a b : Fin 2) :
    ∑ i, T K z i * pd i (sigm K a b) z =
      (-2) * (z 0 * tide K a b z) -
      ∑ c, (pd (ang a) (sh K c) z * sigm K c b z +
        pd (ang b) (sh K c) z * sigm K c a z) := by
  let e (a) : V 4 := Pi.single (ang a) 1
  have d (a b) :
      bil (K z) (christApply K z (T K z) (e a)) (e b) =
        -(z 0 * f (K z) * schouten K z (ang a) (ang b)) -
        ∑ c, pd (ang a) (sh K c) z * sigm K c b z := by
    have p := h.cov_T_up (Pi.single a 1) (Pi.single b 1)
    rw [up_single, up_single, bil_single] at p
    rw [eq_sub_iff_add_eq', ← p]
    congr 1
    change _ = bil _ (pd (ang a) (bsh ∘ K) z) _
    simp [bil, dotProduct, sh_pd h, sigm]
  change (∑ i, T K z i • pd i (fun x => K x (ang a) (ang b)) z) = _
  rw [← D_sum, D_entry (dk h), ← bil_single (D K z (T K z)), metric_compat h.m1]
  change bil (K z) _ (e b) + bil (K z) (e a) _ = _
  rw [bil_comm h.sym (e a), d, d, h.s_sym.apply (ang a) (ang b), Finset.sum_add_distrib]
  rw [show tide K a b z = f (K z) * schouten K z (ang a) (ang b) from rfl]
  ring

lemma transport_screen [CurvatureAPI] (a b : Fin 2) :
    D (fun x => slots K x (.screen a b)) z (T K z) - slots K z (.screen a b) =
      stir (wind K z) (slots K z) (.screen a b) + drive K z (.screen a b) := by
  have s a b : ContDiffAt ℝ 2 (sigm K a b) z := h.m2.contDiffAt.matrix_elem _ _
  have r c : ContDiffAt ℝ 2 (sh K c) z :=
    contDiffAt_pi.mp (cd_b h.m2.contDiffAt h.sd) c
  have u : DifferentiableAt ℝ (tide K a b) z :=
    h.df.mul (h.diff_s.matrix_elem _ _)
  have e := (show _ =ᶠ[𝓝 z] _ from h.near.mono fun _ hw => lie_component hw a b).pd_eq (i := 0)
  simp (maxDischargeDepth := 12) only [pd_fun_add, pd_fun_sum, pd_fun_mul, pd_fun_sub,
    DifferentiableAt.fun_add, DifferentiableAt.fun_sum, DifferentiableAt.fun_mul,
    differentiableAt_const, diff_proj, differentiableAt_pi.mp (dt h), implies_true,
    u, (s _ _).differentiableAt (by decide),
    ((s _ _).pd _ le_rfl).differentiableAt one_ne_zero,
    ((r _).pd _ le_rfl).differentiableAt one_ne_zero,
    pd_comm (s _ _) 0, pd_comm (r _) 0, pd_apply (dt h), t_pd h, pd_proj, pd_const, ↓reduceIte] at e
  have r := sub_eq_zero.mpr e
  apply sub_eq_zero.mp
  refine Eq.trans ?_ r
  simp only [slots, stir, drive, wind, D_sum]
  tensor_ring!

/-! ## Identities for the estimates -/

variable [CurvatureAPI]

public lemma lapse_eq :
    pd 0 (f ∘ K) z = f (K z) * (z 0 * schouten K z 0 0) := by
  have e := D_congr
    (show _ =ᶠ[𝓝 z] _ from h.near.mono fun _ hw => hw.bil_LN) L
  rw [D_metric h.m1 (differentiableAt_const _) h.dN, D_const, h.cov_L, h.dK_L,
    bil_comm h.sym L, h.cov_N, L1, N1, D_L] at e
  rw [show bil (schouten K z) L L = schouten K z 0 0 by
    rw [L, bil_neg_left, bil_neg_right, neg_neg, bil_single]] at e
  have p : pd 0 (f ∘ K) z * (f (K z))⁻¹ = z 0 * schouten K z 0 0 := by rarith [e]
  rw [← p, mul_comm (pd 0 _ _), mul_inv_cancel_left₀ h.fp.ne']

variable [BianchiAPI]

public lemma schouten_eq (i) :
    schouten K z i 1 =
      z 0 * schouten K z i 0 - ∑ a, sh K a z * schouten K z i (ang a) := by
  have e : ∑ k, T K z k * schouten K z i k = 0 := by
    rw [h.t_eq]
    simp only [Pi.smul_apply]
    tensor_ring! [h.s_sym.apply, h.s_N_contract]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at e
  change -z 0 * schouten K z i 0 + (1 * schouten K z i 1 +
    ∑ a, sh K a z * schouten K z i (ang a)) = 0 at e
  rarith [e]

public lemma transport (s : Slot) :
    D (fun x => slots K x s) z (T K z) - slots K z s =
      stir (wind K z) (slots K z) s + drive K z s := by
  rcases s with k | ⟨a, b⟩ | _
  · exact transport_mixed h k
  · exact transport_screen h a b
  · have sigma := cd_σ h.m2.contDiffAt
    have aa : ContDiffAt ℝ 2 (Saa K) z :=
      cd_σ (h.met.schouten_contDiffAt (by decide))
    have mat := (sigma.matrix_inv h.sd).matrix_mul aa
    have tr {m : V 4 → Mat 2 2} (hc : ContDiffAt ℝ 2 m z) :
        ContDiffAt ℝ 2 (fun x => (m x).trace) z :=
      ContDiffAt.sum (fun i _ => hc.matrix_elem i i)
    have d : ContDiffAt ℝ 2 (trS K) z := tr mat
    have tide : DifferentiableAt ℝ (tideTrace K) z := h.df.mul (by
      simp only [sq]
      exact (tr (mat.matrix_mul mat)).differentiableAt (by decide))
    have e : (fun x => ∑ i, T K x i * pd i (trS K) x)
        =ᶠ[𝓝 z] (fun x => x 0 * tideTrace K x) :=
      h.near.mono fun x hx => by simpa [D_sum, tideTrace, mul_assoc] using hx.trace_eq
    have e := e.pd_eq (i := 0)
    simp (maxDischargeDepth := 12) only [pd_fun_sum, pd_fun_mul, DifferentiableAt.fun_mul,
      differentiableAt_pi.mp (dt h), ((d.pd _ le_rfl).differentiableAt one_ne_zero),
      diff_proj, tide, pd_comm d 0, pd_apply (dt h), t_pd h, pd_proj, implies_true,
      ↓reduceIte] at e
    rw [← sub_eq_zero, ← sub_eq_zero.mpr e]
    simp only [slots, D_sum, stir, drive]
    tensor_ring!

/-! ## Normal derivative of screen Schouten

Cotton gives the trace-free part because the relevant Weyl term
has zero symmetric trace-free part, in screen dimension two.
We arrange the coefficients for direct estimation by ordinary
and critical slots.
-/

omit [BianchiAPI] in
lemma lower_N (i) (a) :
    ∑ j, Sys.N K z j * lower K i (ang a) j z =
      z 0 * sSlot K i (ang a) z := by
  let e : V 4 := Pi.single (ang a) 1
  have zero (x) (hx : Interior K x) : bil (K x) (Sys.N K x) e = 0 := by
    rw [hx.bil_N, show e 0 = 0 from by simp [e, ang, tanIx],
        show e 1 = 0 from by fin_cases a <;> rfl, mul_zero, add_zero]
  have eq := D_metric h.m1 h.dN (differentiableAt_const e) (Pi.single i 1)
  rw [D_zero (h.near.mono zero), h.cov_N, zero z h, mul_zero, neg_zero, zero_sub,
      cov, D_const, zero_add, bil_comm h.sym (Sys.N K z),
      lower_christ h.sym h.met.det_ne] at eq
  rw [← sub_eq_neg_add] at eq
  convert sub_eq_zero.mp eq.symm using 1
  · simp only [lower, pd_matrix_elem (dk h), bil, mulVec, dotProduct, D_sum,
      Matrix.sum_apply, Matrix.smul_apply, e, Pi.single_apply]
    tensor_ring!
  · rw [bil_single]

lemma rotation (i a k) :
    ∑ j, christ K z j i (ang a) * schouten K z j k =
      (∑ c, ∑ d, si K c d z * lower K i (ang a) (ang d) z * schouten K z (ang c) k) +
      z 0 * schouten K z i (ang a) * schouten K z 0 k := by
  have e (j) : christ K z j i (ang a) = ∑ t, (K z)⁻¹ j t * lower K i (ang a) t z := by
    simp only [christ, lower, pd_matrix_elem (dk h)]; tensor_ring!
  simp only [e, inverse h]
  rw [show z 0 * _ = _ from (lower_N h i a).symm]
  tensor_ring! [h.s_N_contract]

def loss (K : V 4 → M) (z : V 4) (a b : Fin 2) :=
  ex z * ∑ i, dStar K z i (ang a) 0 (ang b) * Sys.N K z i

lemma precess (a b) :
    pd 0 (sSlot K (ang a) (ang b)) z = turn K a b z + loss K z a b := by
  have e := h.curl (ang a) 0 (ang b)
  simp only [nabla, Finset.sum_add_distrib, rotation h, h.m1.christ_symm _ (ang b) 0] at e
  rw [← sub_eq_zero, ← sub_eq_zero.mpr e]
  simp only [loss, turn, sSlot, pd_matrix_elem h.diff_s]
  ring

omit h [CurvatureAPI] [BianchiAPI] in
lemma screen_two (σ : Mat 2 2) (sym : σ.IsSymm) (W : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (left : ∀ a b c d, W a b c d = -W b a c d)
    (right : ∀ a b c d, W a b c d = -W a b d c)
    (a b : Fin 2) :
    ∑ c, ∑ d, σ⁻¹ c d * W c a d b =
      (σ.det⁻¹ * W 0 1 0 1) * σ a b := by
  rw [Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv]
  have ld a c d : W a a c d = 0 := by linarith only [left a a c d]
  have rd a b c : W a b c c = 0 := by linarith only [right a b c c]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, ld, rd, left 1 0,
      show ∀ a b, W a b 1 0 = -W a b 0 1 from fun a b => right a b 1 0, sym.apply 0 1] <;> ring

omit [BianchiAPI] in
lemma loss_symm : ∃ r, ∀ a b, loss K z a b + loss K z b a = r * sigm K a b z := by
  let W c a d b := weyl K z (ang c) (ang a) (ang d) (ang b)
  refine ⟨-(ex z * (yLoc z)⁻¹ * ((σ (K z)).det⁻¹ * W 0 1 0 1)), fun a b => ?_⟩
  rw [neg_mul, mul_assoc (_ * _) _ (sigm ..), sigm, ← screen_two]
  · have e : ∑ i, ∑ j, (K z)⁻¹ i j * weyl K z i (ang a) j (ang b) = 0 := by
      tensor_ring! [h.sym.inv.apply, h.m2.trace_weyl]
    rw [← sub_eq_zero, ← show ex z * (yLoc z)⁻¹ * _ = 0 from
      congrArg (_ * ·) e |>.trans (mul_zero _)]
    simp only [W, loss, dStar, Pi.smul_apply, inverse h, si]
    tensor_ring! [h.m2.weyl_swap]
  · exact h.shape.posDef.isSymm
  · exact fun _ _ _ _ => h.m2.weyl_skew_left ..
  · exact fun _ _ _ _ => h.m2.weyl_skew_right ..

lemma residue_trace :
    residue K z = ∑ a, ∑ b, si K a b z * loss K z a b := by
  have sg : DifferentiableAt ℝ (σ ∘ K) z :=
    (cd_σ h.m1.contDiffAt).differentiableAt one_ne_zero
  have d a b :
      pd 0 (si K a b) z =
        -(∑ c, ∑ d, si K a c z * pd 0 (sigm K c d) z * si K d b z) := by
    change pd 0 (fun x => ((σ ∘ K) x)⁻¹ a b) z = _
    rw [pd_matrix_elem (sg.matrix_inv h.sd), pd_matrix_inv sg h.sd]
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    unfold sigm
    simp only [← pd_matrix_elem sg, si, Function.comp_apply]
    tensor_ring!
  have tr : trS K =ᶠ[𝓝 z] fun x => ∑ a, ∑ b, si K a b x * sSlot K (ang a) (ang b) x := by
    refine h.near.mono fun x hx => ?_
    simp only [trS, trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (_ * ·) (hx.s_sym.apply ..)
  have ds a b := show DifferentiableAt ℝ (sSlot K (ang a) (ang b)) z from
    h.diff_s.matrix_elem _ _
  rw [residue, tr.pd_eq]
  simp (maxDischargeDepth := 8) only [pd_fun_sum, pd_fun_mul, d, DifferentiableAt.fun_sum,
    DifferentiableAt.fun_mul, dsi h, ds, implies_true, precess h]
  tensor_ring!

omit [BianchiAPI] [CurvatureAPI] in
lemma trace_si : ∑ a, ∑ b, si K a b z * sigm K a b z = 2 := by
  have u (a) : ∑ b, si K a b z * sigm K a b z = 1 := by
    simp_rw [sigm, h.shape.posDef.isSymm.apply _ a]
    exact (inv_mul_delta h.sd a a).trans (ite_eq_left rfl)
  simp [u]

lemma residue_eq (r) (hr : ∀ a b, loss K z a b + loss K z b a = r * sigm K a b z) :
    residue K z = r := by
  have symm (a b) : si K a b z = si K b a z := h.shape.posDef.isSymm.inv.apply ..
  have dr : residue K z = ∑ a, ∑ b, si K a b z * ((loss K z a b + loss K z b a) / 2) := by
    rw [residue_trace h]; tensor_ring! [symm]
  rw [dr]
  simp only [hr]
  calc
    _ = r / 2 * (∑ a, ∑ b, si K a b z * sigm K a b z) := by tensor_ring!
    _ = r := by rw [trace_si h]; ring

public lemma normal_S (a b) :
    pd 0 (sSlot K (ang a) (ang b)) z =
      (turn K a b z + turn K b a z + residue K z * sigm K a b z) / 2 := by
  obtain ⟨r, hr⟩ := loss_symm h
  have symm : sSlot K (ang a) (ang b) =ᶠ[𝓝 z] sSlot K (ang b) (ang a) :=
    h.near.mono fun _ hx => hx.s_sym.apply ..
  rw [residue_eq h r hr, ← hr]
  rarith [precess h a b, precess h b a, symm.pd_eq (i := 0)]

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.Critical
