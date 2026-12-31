module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil.AlgebraPencilKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Polarization properties of the principal action pencil

Concludes `Pencil.KernelAPI`: using the kernel solution, prove
* transversality;
* that kernel current is calibrated by the screen reading;
* the collinear spin cancellation to second order in varying frequencies.

Realification is again in effect. The a-slot of
the realified polarization is the actual a-slot times i; thus, the
assembled state of a real polarization is real, including its grad row.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily VRing
open CEFE Matrix Reflection RM
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-!
## Real null polarizations

Three forms, horizontal along the null ray:
* `E`: leg of the realified connection;
* c: Lorentz valued;
* `flux`: kinetic two-form.

Horizontality of c follows by the off-characteristic inverse identity!
Contracting flux with the ray thus produces minus the c-action on the
internal ray. That one-form also vanishes: closed and annihilated by y
(the gauge direction).

The formula `E_eq` is torsion contracted with y. Both slots of E are
transverse to the ray.
-/

namespace Pencil
open Pack Filter CEFE.Wave Internal RM.Icon

structure RealPolar (p e k y) (u : Phase) : Prop extends Mode p e k y u where
  reg : Regular e
  unit : k ⬝ᵥ y = 1
  null : k ⬝ᵥ raised e k = 0

def E (u : Phase) := (legPart u.a).col
def flux (e : Mat 4 4) (u : Phase) := kinetic e.col u.c

lemma packAct_zero (v) : packAct 0 v = 0 := by vring

lemma i₁_packAct (m c v) :
    i₁ m (fun i => packAct (c i) v) = packAct (i₁ m c) v := by
  simp only [i₁_contract]
  vring

variable {p : ESU} {e : Mat 4 4} {k y : V 4} {u : Phase}

namespace RealPolar

variable (h : RealPolar p e k y u)
include h

lemma ne : k ≠ 0 := by
  have g := h.unit
  rintro rfl
  simp at g

lemma partner : mdot (e *ᵥ raised e k) (e *ᵥ y) = 1 := by
  rw [mdot_comm, mdot_raised h.reg, h.unit]

lemma canon : u.b = canonical p e u := (h.free.field h.reg).canon

variable [IconAPI]

lemma E_eq (i) :
    E u i = (ESU.I₀ p).Ω • (u.c i).act (e *ᵥ y) := by
  have g := congrArg (i₂ y) (h.free.field h.reg).curvature
  rw [(i₂_lin _).map_add, primitive₁ h.unit h.A, coupling, Generator.pCoord,
    i₂_map (couple_lin ..), (i₂_lin _).map_zero] at g
  have g' := congrFun (eq_neg_of_add_eq_zero_left g) i
  change u.a i = -couple _ _ at g'
  change (u.a i).e = _
  rw [g']
  change -(couple _ _).e = _
  rw [couple_leg, i₂_plane, h.C, packAct_zero, zero_sub, Prod.fst_neg, smul_neg, neg_neg]
  rfl

lemma flux_closed : w₂ k (flux e u) = 0 := by
  have g := h.free.kin h.reg
  rw [kin_eq] at g
  exact g

variable [KineticAPI]

lemma c_horiz : i₁ (raised e k) u.c = 0 := by
  have g := KineticAPI.pole_kin h.reg.det k u.c
  rw [h.free.kin h.reg, (KineticAPI.linear_pole ..).map_zero, quad_eq, h.null, zero_smul,
    dualVec_eq, ← i₁_contract] at g
  have b : w₀ k (i₁ (raised e k) u.c) = 0 := (sub_eq_zero.mp g.symm).symm
  have b' := congrArg (i₁ y) b
  rwa [(Icon.real _).cartan₀, h.unit, one_smul, (i₁_lin _).map_zero] at b'

lemma flux_horiz : i₂ (raised e k) (flux e u) = 0 := by
  have g := (Icon.real _).cartan₂ k (raised e k) (flux e u)
  rw [h.null, zero_smul, h.flux_closed, (i₃_lin _).map_zero, zero_add] at g
  have eq : i₂ (raised e k) (flux e u) =
      -(fun i => packAct (u.c i) (e *ᵥ raised e k)) := by
    funext i
    rw [flux, i₂_kinetic, h.c_horiz, packAct_zero, zero_sub]
    rfl
  rw [longitudinal h.unit g, eq, ← neg_one_smul ℝ, (i₁_lin _).map_smul, neg_one_smul,
    i₁_packAct, h.C, packAct_zero, neg_zero, (w₀_lin _).map_zero]

lemma annihilate (i) : packAct (u.c i) (e *ᵥ raised e k) = 0 := by
  have g := congrFun h.flux_horiz i
  rwa [flux, i₂_kinetic, h.c_horiz, packAct_zero, Pi.zero_apply, zero_sub, neg_eq_zero] at g

omit [KineticAPI] in
lemma E_contract (m) : i₁ m (E u) = (ESU.I₀ p).Ω • (i₁ m u.c).act (e *ᵥ y) := by
  let f : LorAlg → V 4 := fun b => (ESU.I₀ p).Ω • b.act (e *ᵥ y)
  have lf : IsLinearMap ℝ f := by
    unfold f
    generalize (ESU.I₀ p).Ω = r, e *ᵥ y = v
    constructor <;> intros <;> vring
  rw [show E u = f ∘ u.c from funext h.E_eq, i₁_map lf]

lemma E_horiz : i₁ (raised e k) (E u) = 0 := by
  rw [h.E_contract, h.c_horiz,
    show ∀ v, LorAlg.act 0 v = 0 from fun v => congrArg Prod.fst (packAct_zero v), smul_zero]

lemma E_vert (i) : mdot (e *ᵥ raised e k) (E u i) = 0 := by
  have g := congrArg Prod.fst (h.annihilate i)
  change (u.c i).act _ = 0 at g
  have scale (t : ℝ) x y : mdot x (t • y) = t * mdot x y := by vring
  rw [h.E_eq, scale, act_skew, g, show ∀ v, mdot v 0 = 0 by intro v; vring, neg_zero, mul_zero]

lemma left (m) : reading e (raised e k) m u = 0 := by
  rw [reading, ← i₁_col _ (legPart u.a)]
  let f := mdot (e *ᵥ raised e k)
  have lf : IsLinearMap ℝ f := by
    unfold f
    generalize e *ᵥ raised e k = v
    constructor <;> intros <;> vring
  change f (i₁ m (E u)) = 0
  rw [← i₁_map lf, show f ∘ E u = 0 from funext h.E_vert, (i₁_lin _).map_zero]

lemma right (m) : reading e m (raised e k) u = 0 := by
  rw [reading, ← i₁_col _ (legPart u.a), show (legPart u.a).col = E u from rfl,
    h.E_horiz]
  generalize e *ᵥ m = v
  vring

end RealPolar

variable {q : S3} {h : Fin 4 → ℂ} {v : Ix.State → ℂ}
variable [IconAPI]

lemma Polar.re (g : Polar q e k h v) (he : Regular e) :
    RealPolar (0, q) e k (vecRe h) (getRe q h v) :=
  ⟨(get_modes he g.unit g.real g.killed).1, he, real_unit g.unit, g.null⟩

lemma Polar.im (g : Polar q e k h v) (he : Regular e) :
    RealPolar (0, q) e k (vecRe h) (getIm q h v) :=
  ⟨(get_modes he g.unit g.real g.killed).2, he, real_unit g.unit, g.null⟩

lemma Polar.transverse [KineticAPI] (g : Polar q e k h v) (he : Regular e) (m) :
    probe e (raised e k) m ⬝ᵥ (conn q h *ᵥ v) = 0 ∧
    probe e m (raised e k) ⬝ᵥ (conn q h *ᵥ v) = 0 := by
  rw [← rowA_extract, ← mulVec_mulVec, ← extract_mix, mix, mulVec_add, mulVec_smul]
  simp only [dotProduct_add, dotProduct_smul, probe_mark, (g.re he).left, (g.re he).right,
    (g.im he).left, (g.im he).right, Complex.ofReal_zero, mul_zero, smul_zero, add_zero, and_self]

end Pencil

/-!
## Screen calibration on real polarizations

Take k proportional to the normalized screen covector. Decompose c
into a wave lift plus longitudinal. By `E_eq`, the associated metric
variation is, modulo longitudinal, just the TT parameter times the scale
(`metric_form`). Screen reading of the state has an additional factor of
temporal frequency from the gradient.

The current is insensitive to longitudinal terms and computed directly
on the wave lift: vary the metric by time-column dilation.
-/

namespace Pencil
open Pack CEFE.Wave Internal RM.Icon
open Screen Screen.Proof

lemma raised_scale (a : ℝ) (e k) : raised e (a • k) = a • raised e k := mulVec_smul ..

lemma freq_cov {e θ} (hr : regular e θ) :
    freq e (-(Screen.ray e θ 0)) (-Screen.dir e θ) = cov θ := by
  have he := isUnit_iff_ne_zero.mpr hr.1.ne'
  have shape (t : ℝ) (n : V 3) : (-t) • join 1 (-n) = vecT (-t) (t • n) := by vring
  rw [freq, shape, ← internal_cov hr, pull_cov, mulVec_mulVec, ← transpose_mul,
    nonsing_inv_mul _ he, transpose_one, one_mulVec]

lemma solder_entry (e d i j) :
    solderVar e d i j = mdot (e.col i) (d.col j) + mdot (e.col j) (d.col i) := by
  rw [mdot_comm (e.col j), mdot_eta, mdot_eta, solderVar, Matrix.add_apply,
    Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
  rfl

def block (x : Pol) : Mat 4 4 :=
  (.of (join 0 (fun i => (2:ℝ)⁻¹ • join 0 (x i))) : Mat 4 4)ᵀ

lemma pol_col (e n x) : polForm e n x = (block (tt n x) * e).col := by
  unfold polForm block
  generalize (join _ _ : Frm (V 4)) = f
  vring

lemma block_space (x) :
    (solderVar 1 (block x)).submatrix Fin.succ Fin.succ =
      (2:ℝ)⁻¹ • (.of x + (Matrix.of x)ᵀ) := by vring

lemma block_scrTF (n) {x} (hx : IsTT (-n) x) :
    scrTF n (solderVar 1 (block x)) = Matrix.of x := by
  have sym : (Matrix.of x)ᵀ = .of x := Matrix.ext fun i j => hx.symm j i
  have hz : n ᵥ* (Matrix.of x) = 0 := by
    rw [show n ᵥ* (Matrix.of x) = -contract3 (-n) x by vring, hx.transverse, neg_zero]
  have hp : scrProj n * Matrix.of x = .of x := by
    rw [scrProj, sub_mul, one_mul, vecMulVec_mul, hz, vecMulVec_zero, sub_zero]
  have hp' := congrArg Matrix.transpose hp
  rw [transpose_mul, proj_transpose, sym] at hp'
  have ht : (Matrix.of x).trace = 0 := by
    rw [show (Matrix.of x).trace = tracePol x by vring, hx.trace]
  unfold scrTF
  dsimp only
  rw [block_space, sym, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
    hp, hp', ht, zero_div, zero_smul, sub_zero]

lemma tf_product {e θ} (hr : regular e θ) (m) :
    tf e θ (solderVar e (m * e)) = scrTF (Screen.dir e θ) (solderVar 1 m) := by
  have eq : solderVar e (m * e) = eᵀ * solderVar 1 m * e := by
    simp only [solderVar, transpose_mul, transpose_one, mul_add, add_mul, mul_one, one_mul,
      Matrix.mul_assoc]
  have b := mul_nonsing_inv e (isUnit_iff_ne_zero.mpr hr.1.ne')
  rw [tf, eq, Matrix.mul_assoc, Matrix.mul_assoc _ e, b, mul_one, ← Matrix.mul_assoc,
    ← transpose_mul, b, transpose_one, one_mul]

lemma clock_eval (e : Mat 4 4) (r s : ℝ) (v w : V 4) :
    w13 mdot (clockVar e).col (r • s • long4 v w) =
      r * s * v 0 * mdot (e.col 0) w := by vring

lemma skew_metric (Ω r : ℝ) (x v y u : V 4) (b : LorAlg) (hy : mdot v y = 1) :
    mdot u (Ω • (skew x v + r • b).act y) =
      Ω * (mdot u x - mdot u v * mdot x y + mdot u (b.act y) * r) := by vring_mod [hy]

namespace RealPolar
open scoped RealArith

variable [IconAPI]
variable {p : ESU} {e : Mat 4 4} {k y : V 4} {u : Phase}
variable {t : ℝ} {n : V 3} {x : Pol} {b : LorAlg}
variable (h : RealPolar p e k y u) (fk : k = freq e t n)
variable (decomp : u.c = waveA e t n x + long4 k b)

include h fk
omit [IconAPI] in
lemma ray_eq : raised e k = Wave.ray e t n := by
  rw [fk, ← dualVec_eq, dualVec_freq h.reg.det]

omit [IconAPI] in
lemma int_eq : e *ᵥ raised e k = rayInt t n := by
  rw [h.ray_eq fk, Wave.ray, push_vec, inv_e h.reg]

include decomp

lemma metric_form : ∃ f, solderVar e (legPart u.a) = (ESU.I₀ p).Ω •
    (solderVar e (block (tt n x) * e) + (vecMulVec k f + vecMulVec f k)) := by
  have g (i j) :
      mdot (e.col i) ((legPart u.a).col j) =
        (ESU.I₀ p).Ω * (mdot (e.col i) (polForm e n x j) -
          k i * mdot (polForm e n x j) (e *ᵥ y) + mdot (e.col i) (b.act (e *ᵥ y)) * k j) := by
    change mdot _ (E u j) = _
    rw [h.E_eq, decomp, Pi.add_apply]
    change mdot _ (_ • (skew (polForm e n x j) (rayInt t n) + k j • b).act _) = _
    rw [← h.int_eq fk, skew_metric _ _ _ _ _ _ _ h.partner, mdot_col h.reg]
  refine ⟨fun i => mdot (e.col i) (b.act (e *ᵥ y)) - mdot (polForm e n x i) (e *ᵥ y), ?_⟩
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.add_apply, vecMulVec_apply,
    vecMulVec_apply, solder_entry, solder_entry, g, g, pol_col]
  rarith

omit [IconAPI] in
lemma current_form [LiftAPI] [KineticAPI] (hn : dot n n = 1) :
    current p e (clockVar e) u u =
      dotPol (tt n x) (tt n x) / 2 * e.det * raised e k 0 * k 0 := by
  have ker : kin e k (waveA e t n x) = 0 := by rw [fk, LiftAPI.kin_wave _ _ hn]
  have eq := current_self h.canon (clockVar e)
  rw [decomp, show e.col = colegs e from rfl, KineticAPI.current_long ker,
    LiftAPI.current_wave h.reg.det _ hn, ← h.ray_eq fk, ← h.int_eq fk, clock_eval,
    mdot_col h.reg] at eq
  rarith [eq]

end RealPolar

def display (e : Mat 4 4) (θ : V 3) (k : V 4) (u : Phase) : Mat 3 3 :=
  k 0 • tf e θ (solderVar e (legPart u.a))

def flatDot (x y : Mat 3 3) := dotPol x y

lemma flat_scaled (r s : ℝ) (x : Pol) :
    flatDot (r • s • Matrix.of x) (r • s • Matrix.of x) = (r * s)^2 * dotPol x x := by
  vring

lemma tf_err {e θ} (hr : regular e θ) (hn : cov θ ⬝ᵥ raised e (cov θ) = 0)
    (a : ℝ) (f : V 4) :
    tf e θ (vecMulVec (a • cov θ) f + vecMulVec f (a • cov θ)) = 0 := by
  have g := tf_kernel hr hn f f 0
  rw [zero_smul, add_zero] at g
  rw [show vecMulVec (a • cov θ) f + vecMulVec f (a • cov θ) =
      a • (vecMulVec (cov θ) f + vecMulVec f (cov θ)) by vring,
    (tf_lin ..).map_smul, g, smul_zero]

lemma display_scale {e θ} (hr : regular e θ) (q : S3) (x : Pol) (a : ℝ) :
    let k := a • cov θ
    let s := k 0 • (ESU.I₀ (0, q)).Ω • Matrix.of x
    flatDot s s = -weight q e θ * (bias *
      (dotPol x x / 2 * e.det * raised e k 0 * k 0)) := by
  dsimp only
  have k₀ : (a • cov θ) 0 = -a := by rw [Pi.smul_apply, cov, vecT_zero, smul_eq_mul, mul_neg_one]
  rw [flat_scaled, k₀, show (ESU.I₀ (0, q)).Ω = S3.z q from rfl, raised_scale, Pi.smul_apply,
    smul_eq_mul]
  have eq : weight q e θ * (bias * e.det * raised e (cov θ) 0) = 2 * S3.z q ^ 2 :=
    div_mul_cancel₀ _ (denominator_pos hr).ne'
  linear_combination - a ^ 2 * dotPol x x / 2 * eq

lemma RealPolar.calibrate [IconAPI] [LiftAPI] [KineticAPI]
    {q : S3} {e θ k y u} (h : RealPolar (0, q) e k y u)
    {a : ℝ} (hk : k = a • cov θ) (hr : regular e θ) :
    flatDot (display e θ k u) (display e θ k u) =
      -weight q e θ * (bias * current (0, q) e (clockVar e) u u) := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hk
    exact h.ne hk
  have gn := h.null
  rw [hk, raised_scale, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_eq_zero_iff_left ha, mul_eq_zero_iff_left ha] at gn
  let t := a * (-(Screen.ray e θ 0))
  let n := -Screen.dir e θ
  have ht : t ≠ 0 := mul_ne_zero ha (neg_ne_zero.mpr hr.2.2.ne')
  have hn : dot n n = 1 := by
    have eq (w : V 3) : dot (-w) (-w) = w ⬝ᵥ w := by vring
    exact (eq _).trans (dir_unit hr gn)
  have fk : k = freq e t n := by unfold t n; rw [freq_scale, freq_cov hr, hk]
  obtain ⟨x, b, dec⟩ : ∃ x b, u.c = waveA e t n x + long4 k b := by
    have ker := h.free.kin h.reg
    rw [fk] at ker ⊢
    exact ⟨_, _, KineticAPI.null_kernel h.reg.det ht hn ker⟩
  obtain ⟨f, eq⟩ := h.metric_form fk dec
  have tt_h : IsTT (-Screen.dir e θ) (tt n x) := LiftAPI.isTT_tt hn x
  rw [h.current_form fk dec hn, display, eq, hk, (tf_lin ..).map_smul, (tf_lin ..).map_add,
    tf_err hr gn, add_zero, tf_product hr, block_scrTF _ tt_h]
  exact display_scale hr q _ a

end Pencil

/-!
## Calibration on complex polarizations. Realification of the dK form.

A complex polarization is the sum of two real tokens with coefficients
1, i. Calibration follows first on complex diagonal (mixed terms cancel),
then by polarization. We give also a formula for the spin on tokens.
-/

namespace Pencil
open Pack CEFE.Wave Internal Screen.Proof

def token (k : V 4) (u : Phase) := Pencil.inject k *ᵥ mark u

lemma main_inject (q k) : main q * Pencil.inject k = trimA * proj q := by
  rw [main_def, Matrix.mul_assoc, vals_inject, Matrix.mul_assoc, trimA_idem, proj_trim]

lemma legPart_linear : IsLinearMap ℝ legPart := by poly_fam

variable {q : S3} {e : Mat 4 4} {k : V 4} {h : Fin 4 → ℂ}
variable {u v w : Phase} {x y : Ix.State → ℂ}

lemma main_token (hu : Admissible (0, q) u) (k) :
    main q *ᵥ token k u = enc phase u.withoutA := by
  rw [token, mulVec_mulVec, main_inject, ← mulVec_mulVec, proj_mark_of hu, trim_mark, trim_enc]

lemma dK_star_token (hu : Admissible (0, q) u) (hv : Admissible (0, q) v) (e d k l) :
    star (token k u) ⬝ᵥ (dK q e d *ᵥ token l v) = ((bias * current (0, q) e d u v : ℝ) : ℂ) := by
  rw [dK_def, ← mulVec_mulVec, ← mulVec_mulVec, star_adjoint_dot, main_token hu, star_enc,
    main_token hv, slope_eval, current_withoutA]

variable [IconAPI]

lemma Polar.token_eq (g : Polar q e k h x) :
    token k (getRe q h x) + Complex.I • token k (getIm q h x) = x := by
  have a := ((kernel_reduce g.unit _).mp g.killed).1
  rw [← extract_mix, mix, mulVec_add, mulVec_smul] at a
  exact a

lemma token_enc (k u) :
    token k u = enc state (u.withoutA, Icon.w₀ k u.a) := by
  rw [token, Pencil.inject, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    trim_mark, trim_enc, rowVals_adj, rowA_mark, smul_mulVec,
    mulVec_smul (wedge₀ _), smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, wedge₀_enc packA]
  erw [show Pack.one packA = packGrad from rfl, rowGrad_adj, ← _root_.map_add]
  exact congrArg (enc state) (Prod.ext (add_zero _) (zero_add _))

lemma star_token (k u) : star (token k u) = token k u := by erw [token_enc, star_enc]

lemma conn_token (hk : column k ⬝ᵥ h = 1) (hu : Admissible (0, q) u) :
    conn q h *ᵥ token k u = -Complex.I • enc packA u.a := by
  rw [← rowA_extract, ← mulVec_mulVec, token, mulVec_mulVec (mark u), extract_inject q hk,
    proj_mark_of hu, rowA_mark]

lemma spin_token (hk : column k ⬝ᵥ h = 1) (hu : Admissible (0, q) u)
    (hv : Admissible (0, q) v) (hw : Admissible (0, q) w) (e l m) :
    spin q e h (token k u) (token l v) (token m w) =
      -Complex.I * ((bias * current (0, q) e (legPart u.a) v w : ℝ) : ℂ) := by
  let f : Frm TAlg →ₗ[ℝ] ℝ := (current_lin (0,q) e v w).mk'.comp legPart_linear.mk'
  have g := congrArg f (sum_vector packA u.a)
  rw [_root_.map_sum] at g
  change _ = -Complex.I * ((bias * f u.a : ℝ) : ℂ)
  rw [spin, conn_token hk hu, ← g, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← star_token l, dK_star_token hv hw, _root_.map_smul, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul, enc_apply, mul_left_comm bias, Complex.ofReal_mul (packA u.a i), mul_assoc]
  rfl

lemma screen_token (e θ k u) :
    Screen.matrix e θ *ᵥ token k u = enc pack (display e θ k u) := by
  erw [token_enc, matrix_eq, matrix_mulVec_enc _ _ (read_lin e θ), Screen.read, display]
  change enc pack (Screen.tf e θ (solderVar e (legPart (k 0 • u.a)))) = _
  have f : IsLinearMap ℝ (solderVar e) := by poly_fam
  rw [legPart_linear.map_smul, f.map_smul, (tf_lin ..).map_smul]

omit [IconAPI] in
lemma pack_pair (v w) : pack v ⬝ᵥ pack w = flatDot v w := by
  erw [flatDot, dotPol_eq]
  rfl

omit [IconAPI] in
lemma star_diag {I : Type} [Fintype I] (M : Matrix I I ℂ) (x y)
    (hxy : star x ⬝ᵥ M *ᵥ y = star y ⬝ᵥ M *ᵥ x) :
    star (x + Complex.I • y) ⬝ᵥ M *ᵥ (x + Complex.I • y) =
      star x ⬝ᵥ M *ᵥ x + star y ⬝ᵥ M *ᵥ y := by
  simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, mulVec_add, mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
  linear_combination - (star y ⬝ᵥ M *ᵥ y) * Complex.I_mul_I

def defect (q : S3) (e : Mat 4 4) (θ : V 3) :=
  gram (Screen.matrix e θ) -
    (-(Screen.weight q e θ : ℂ)) • dK q e (clockVar e)

omit [IconAPI] in
lemma defect_eval (q e θ x y) :
    star x ⬝ᵥ defect q e θ *ᵥ y =
      (star (Screen.matrix e θ *ᵥ x) ⬝ᵥ Screen.matrix e θ *ᵥ y) -
      -(Screen.weight q e θ : ℂ) * (star x ⬝ᵥ dK q e (clockVar e) *ᵥ y) := by
  rw [defect, sub_mulVec, smul_mulVec, gram, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_adjoint_dot]

lemma defect_symm (hu : Admissible (0, q) u) (hv : Admissible (0, q) v) (e θ k) :
    star (token k u) ⬝ᵥ defect q e θ *ᵥ token k v =
      star (token k v) ⬝ᵥ defect q e θ *ᵥ token k u := by
  rw [defect_eval, defect_eval, screen_token, screen_token, star_enc, star_enc, dotProduct_comm,
    dK_star_token hu hv, dK_star_token hv hu, current_comm]

omit [IconAPI] in
lemma polarize {I : Type} [Fintype I] (M : Matrix I I ℂ) (x y)
    (hx : star x ⬝ᵥ M *ᵥ x = 0) (hy : star y ⬝ᵥ M *ᵥ y = 0)
    (h : ∀ a : ℂ, star (x + a • y) ⬝ᵥ M *ᵥ (x + a • y) = 0) :
    star x ⬝ᵥ M *ᵥ y = 0 := by
  have g (a : ℂ) : a * (star x ⬝ᵥ M *ᵥ y) + conj a * (star y ⬝ᵥ M *ᵥ x) = 0 := by
    have z := h a
    rw [star_add, star_smul, Complex.star_def, add_dotProduct, smul_dotProduct, smul_eq_mul,
      mulVec_add, mulVec_smul, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hx, hy, mul_zero, zero_add, add_zero] at z
    exact z
  have s := g 1
  have d := g Complex.I
  rw [Complex.conj_I] at d
  rw [_root_.map_one] at s
  apply (mul_eq_zero_iff_left Complex.I_ne_zero).mp
  linear_combination (Complex.I * s + d) / 2

variable [KineticAPI] [LiftAPI] {θ : V 3} {a : ℝ}

lemma RealPolar.defect_zero {z} (g : RealPolar (0, q) e k z u)
    (hk : k = a • Screen.cov θ) (hr : Screen.regular e θ) :
    star (token k u) ⬝ᵥ defect q e θ *ᵥ token k u = 0 := by
  rw [defect_eval, screen_token, star_enc, dot_enc, pack_pair, g.calibrate hk hr,
    dK_star_token g.free.adm g.free.adm, Complex.ofReal_mul, Complex.ofReal_neg, sub_self]

lemma Polar.diagonal (g : Polar q e k h x) (he : Regular e)
    (hk : k = a • Screen.cov θ) (hr : Screen.regular e θ) :
    star x ⬝ᵥ defect q e θ *ᵥ x = 0 := by
  have r := g.re he
  have i := g.im he
  rw [← g.token_eq, star_diag _ _ _ (defect_symm r.free.adm i.free.adm ..),
    r.defect_zero hk hr, i.defect_zero hk hr, add_zero]

lemma screen_eval (he : Regular e) (hk : k = a • Screen.cov θ) (hr : Screen.regular e θ)
    (hx : Polar q e k h x) (hy : Polar q e k h y) :
    star (Screen.matrix e θ *ᵥ x) ⬝ᵥ (Screen.matrix e θ *ᵥ y) =
      -(Screen.weight q e θ : ℂ) * (star x ⬝ᵥ (dK q e (clockVar e) *ᵥ y)) := by
  rw [← sub_eq_zero, ← defect_eval]
  refine polarize _ _ _ (hx.diagonal he hk hr) (hy.diagonal he hk hr) fun b => ?_
  have hz : Polar q e k h (x + b • y) :=
    { hx with killed := by rw [mulVec_add, mulVec_smul, hx.killed, hy.killed, smul_zero, add_zero] }
  exact hz.diagonal he hk hr

end Pencil

/-!
## Horizontal tensors and collinear cancellation

Suppose we have differentiable paths of tensors of type 1,1,2 in four
dimensions. Throughout, the tensor T is horizontal in each slot with
respect to its own ray (also differentiable). At zero, rays are collinear
and T vanishes. Then dT at zero is horizontal on the common ray in all
slots; its alternation therefore vanishes.
-/

namespace Pencil
open Pack Filter CEFE.Wave Internal RM.Icon

namespace Horizontal
open CEFE.FormCalc

abbrev Tensor := Frm (Frm (Two ℝ))

def alt3 (t : Frm (Two ℝ)) : Tri ℝ :=
  cyc fun i j k => (t i).get j k

def alt (t : Tensor) := sum4 fun i => alt3 (t i) i

lemma alt3_lin : IsLinearMap ℝ alt3 := by poly_fam

lemma alt_lin : IsLinearMap ℝ alt := by poly_fam

lemma alt3_contr (n t) :
    i₃ n (alt3 t) =
      i₁ n t - CEFE.two (fun i j => i₂ n (t i) j - i₂ n (t j) i) := by
  rw [i₁_contract]
  simp only [i₂, Fin.sum_univ_succ]
  vring

lemma get_0 (i j) : (0 : Two ℝ).get i j = 0 := by fin_cases i <;> fin_cases j <;> vring

lemma i₃_zero {n} {u : Tri ℝ} (h : i₃ n u = 0) (i j) : n i * u j = n j * u i := by
  have g : w₁ n u = 0 := Prod.ext
    (neg_eq_zero.mp (congrArg Prod.snd h))
    (neg_eq_zero.mp (congrArg Prod.fst h))
  have b := congrArg (fun a => a.get i j) g
  rw [w₁, get_w11, get_0] at b
  exact sub_eq_zero.mp b

lemma all_horizontal {t} {n : V 4} (hn : n ≠ 0)
    (h : i₁ n t = 0) (h' : ∀ i, i₁ n (t i) = 0) (h'' : ∀ i j, i₂ n (t i j) = 0) :
    alt t = 0 := by
  have g : i₁ n (alt3 ∘ t) = 0 := by rw [i₁_map alt3_lin, h, alt3_lin.map_zero]
  have gh (i) : i₃ n (alt3 (t i)) = 0 := by
    rw [alt3_contr, h']
    simp only [h'', Pi.zero_apply, sub_self]
    vring
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  apply (mul_eq_zero_iff_left (show n j ≠ 0 from hj)).mp
  have v := congrFun g j
  rw [i₁, Finset.sum_apply, Pi.zero_apply] at v
  rw [alt, sum4_eq, Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ => i₃_zero (gh i) j i)).trans v

lemma through_deriv {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {f : X → Y → Z} (hf : IsBilinearMap ℝ f)
    {x : ℝ → X} {y : ℝ → Y} {x₀ : X} {c : ℝ} {z : Y}
    (hx : DifferentiableAt ℝ x 0)
    (hc : c ≠ 0) (hs : x 0 = c • x₀)
    (hy : HasDerivAt y z 0) (hy₀ : y 0 = 0)
    (h : ∀ᶠ t in 𝓝 0, f (x t) (y t) = 0) : f x₀ z = 0 := by
  let B : X →L[ℝ] Y →L[ℝ] Z := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp hf.toLinearMap)
  have b := ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
    (fun _ => hx.hasDerivAt) (fun _ => hy)
  rw [hy₀, _root_.map_zero, add_zero] at b
  have g : HasDerivAt (fun t => f (x t) (y t)) (f (x 0) z) 0 := b
  have eq := g.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h)
  rwa [hs, hf.smul_left, smul_eq_zero_iff_right hc] at eq

structure Holds (t : Tensor) (x y z : V 4) : Prop where
  first : i₁ x t = 0
  second : ∀ i, i₁ y (t i) = 0
  third : ∀ i j, i₂ z (t i j) = 0

lemma cancel_deriv [IconAPI] {t : ℝ → Tensor} {x y z : ℝ → V 4} {a b : ℝ}
    (dx : DifferentiableAt ℝ x 0)
    (dy : DifferentiableAt ℝ y 0)
    (dz : DifferentiableAt ℝ z 0)
    (n : x 0 ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : y 0 = a • x 0) (hz : z 0 = b • x 0)
    (dt : DifferentiableAt ℝ t 0) (t₀ : t 0 = 0)
    (h : ∀ᶠ s in 𝓝 0, Holds (t s) (x s) (y s) (z s)) :
    HasDerivAt (fun s => alt (t s)) 0 0 := by
  have eq : alt (deriv t 0) = 0 := by
    apply all_horizontal n
    · exact through_deriv (Icon.real _).i₁_bil dx one_ne_zero (one_smul ℝ _).symm
        dt.hasDerivAt t₀ (h.mono (fun _ g => g.first))
    · exact fun i => through_deriv (Icon.real _).i₁_bil dy ha hy
        (hasDerivAt_pi.mp dt.hasDerivAt i) (congrFun t₀ i) (h.mono (fun _ g => g.second i))
    · exact fun i j => through_deriv (Icon.real _).i₂_bil dz hb hz
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp dt.hasDerivAt i) j)
        (congrFun (congrFun t₀ i) j) (h.mono (fun _ g => g.third i j))
  have d : HasDerivAt (fun s => alt (t s)) (alt (deriv t 0)) 0 :=
    alt_lin.mk'.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 dt.hasDerivAt
  rwa [eq] at d

end Horizontal

end Pencil

/-!
## The collinear cancellation

Apply to T built from E, c, flux on three independent real polarizations.
When collinear, T vanishes *before* alternation: all internals are transverse,
and c-action and dual map transverse into the ray. By the canonical current
formula, the alternation corresponds to spin itself.

Return to the complex spin by trilinearity.
-/

namespace Pencil
open Pack Filter CEFE.Wave Internal RM.Icon

namespace Horizontal
open CEFE.FormCalc

def oneCell (x : V 4) (b : LorAlg) (z : Two HP) : Two ℝ :=
  map₂ (fun h => mdot x (pairCurrent b h)) z

def twoCell (x : V 4) (c : Frm LorAlg) (z : Two HP) :=
  fun i => oneCell x (c i) z

def spinTensor (e : Mat 4 4) (u v w : Phase) : Tensor :=
  fun i => twoCell (E u i) v.c (flux e w)

lemma pair_lin (x b) : IsLinearMap ℝ (fun h => mdot x (pairCurrent b h)) := by poly_fam

lemma get_cell (x b z i j) :
    (oneCell x b z).get i j = mdot x (pairCurrent b (z.get i j)) :=
  get_map (pair_lin x b) ..

lemma alt3_cell (x c z) :
    alt3 (twoCell x c z) = fun i => mdot x (w12 pairCurrent c z i) := by
  have h : IsLinearMap ℝ (mdot x) := by poly_fam
  simp only [alt3, twoCell, w12, cyc, get_cell, tri_map, h.map_add]

lemma current_alt {p e u v w} (hv : Phase.b v = canonical p e v)
    (hw : Phase.b w = canonical p e w) :
    current p e (legPart (Phase.a u)) v w = alt (spinTensor e u v w) := by
  rw [current_eq hv hw]
  simp only [alt, spinTensor, alt3_cell]
  rfl

lemma killed_pair {n y x v : V 4} {b : LorAlg} (hy : mdot n y = 1)
    (hb : b.dual.act n = 0) (hx : mdot n x = 0) (hv : mdot n v = 0) :
    mdot x (b.act v) = 0 := by
  have g : mdot n y • b = skew (b.act y) n - (skew (b.dual.act n) y).dual := by vring
  rw [hy, one_smul, hb, show (skew 0 y).dual = 0 by vring, sub_zero] at g
  rw [g]
  generalize b.act y = z
  rw [show mdot x ((skew z n).act v) = mdot x z * mdot n v - mdot n x * mdot z v by vring,
    hv, hx, mul_zero, zero_mul, sub_self]

lemma cell_vanish {n y x : V 4} {b : LorAlg} (hy : mdot n y = 1)
    (hb : packAct b n = 0) (hx : mdot n x = 0)
    {e} {u : Phase} (hc : ∀ i, packAct (u.c i) n = 0) :
    oneCell x b (flux e u) = 0 := by
  have hz (z : V 4) : mdot z 0 = 0 := by vring
  have v (i z) : mdot x (pairCurrent b (packAct (u.c i) z)) = 0 := by
    have a : (u.c i).act n = 0 := congrArg Prod.fst (hc i)
    have d : (u.c i).dual.act n = 0 := congrArg Prod.snd (hc i)
    have p : b.dual.dual.act n = 0 := by
      rw [show b.dual.dual.act n = -b.act n by vring,
        show b.act n = 0 from congrArg Prod.fst hb, neg_zero]
    have q : b.dual.act n = 0 := congrArg Prod.snd hb
    have sub (v w) : mdot x (v - w) = mdot x v - mdot x w := by vring
    change mdot x (b.dual.act ((u.c i).act z) - b.act ((u.c i).dual.act z)) = 0
    rw [sub, killed_pair hy p hx (by rw [act_skew, a, hz, neg_zero]),
      killed_pair hy q hx (by rw [act_skew, d, hz, neg_zero]), sub_self]
  have sub (z z') : mdot x (pairCurrent b (z - z')) =
      mdot x (pairCurrent b z) - mdot x (pairCurrent b z') := (pair_lin x b).map_sub ..
  refine Two.ext fun i j => ?_
  rw [get_cell, flux, kinetic, get_w11, sub, v, v, sub_self, get_0]

variable {p : ESU} {e : Mat 4 4} {k l m x y z : V 4} {a b : ℝ}
variable {u v w : Phase} (hu : RealPolar p e k x u)
    (hv : RealPolar p e l y v) (hw : RealPolar p e m z w)

include hv in
lemma scale_ne (hl : l = a • k) : a ≠ 0 := by
  rintro rfl
  rw [zero_smul] at hl
  exact hv.ne hl

include hu in
lemma ray_ne : raised e k ≠ 0 := by
  intro h
  have g := hu.partner
  rw [h, mulVec_zero, show ∀ v, mdot 0 v = 0 by intro v; vring] at g
  exact zero_ne_one g

variable [IconAPI] [KineticAPI]

include hv in
lemma kills (hl : l = a • k) (i) : packAct (v.c i) (e *ᵥ raised e k) = 0 := by
  have g := hv.annihilate i
  have f : IsLinearMap ℝ (packAct (v.c i)) := by poly_fam
  rwa [hl, raised_scale, mulVec_smul, f.map_smul, smul_eq_zero_iff_right (scale_ne hv hl)] at g

include hu hv hw

lemma tensor_vanish (hl : l = a • k) (hm : m = b • k) : spinTensor e u v w = 0 := by
  funext i j
  exact cell_vanish hu.partner (kills hv hl j) (hu.E_vert i) (kills hw hm)

lemma holds : Holds (spinTensor e u v w) (raised e k) (raised e l) (raised e m) where
  first := by
    let f := fun x => twoCell x v.c (flux e w)
    have lf : IsLinearMap ℝ f := by unfold f; poly_fam
    change i₁ _ (f ∘ E u) = _
    rw [i₁_map lf, hu.E_horiz, lf.map_zero]
  second i := by
    let f := fun b => oneCell (E u i) b (flux e w)
    have lf : IsLinearMap ℝ f := by unfold f; poly_fam
    change i₁ _ (f ∘ v.c) = _
    rw [i₁_map lf, hv.c_horiz, lf.map_zero]
  third i j := by
    unfold spinTensor twoCell oneCell
    rw [i₂_map (pair_lin ..), hw.flux_horiz]
    funext j'
    exact (pair_lin ..).map_zero

end Horizontal

open Horizontal

def Vanishes (f : ℝ → ℂ) : Prop := f 0 = 0 ∧ HasDerivAt f 0 0

lemma Vanishes.congr {f g} (h : Vanishes f) (eq : g =ᶠ[𝓝 0] f) : Vanishes g :=
  ⟨eq.self_of_nhds.trans h.1, h.2.congr_of_eventuallyEq eq⟩

lemma Vanishes.mix {f g} (h : Vanishes f) (j : Vanishes g) (c : ℂ) :
    Vanishes (fun t => f t + c * g t) := by
  refine ⟨by dsimp only; rw [h.1, j.1, mul_zero, add_zero], ?_⟩
  have a := h.2.add (j.2.const_mul c)
  rw [mul_zero, add_zero] at a
  exact a

lemma vanishes_real {f : ℝ → ℝ} (h : f 0 = 0) (d : HasDerivAt f 0 0) :
    Vanishes (fun t => -Complex.I * ((bias * f t : ℝ) : ℂ)) := by
  refine ⟨by dsimp only; rw [h, mul_zero, Complex.ofReal_zero, mul_zero], ?_⟩
  have a := ((d.const_mul bias).ofReal_comp).const_mul (-Complex.I)
  rw [mul_zero, Complex.ofReal_zero, mul_zero] at a
  exact a

variable {q : S3} {e : Mat 4 4}
variable {k l m : ℝ → V 4} {a b : ℝ}
variable {h h' h'' : ℝ → Fin 4 → ℂ}

structure TokenPath (q : S3) (e) (k : ℝ → V 4) (h : ℝ → Fin 4 → ℂ) (u : ℝ → Phase) : Prop where
  unit : ∀ᶠ t in 𝓝 0, column (k t) ⬝ᵥ h t = 1
  diff_k : DifferentiableAt ℝ k 0
  diff : DifferentiableAt ℝ u 0
  polar : ∀ᶠ t in 𝓝 0, RealPolar (0, q) e (k t) (vecRe (h t)) (u t)

lemma TokenPath.diff_ray {u} (g : TokenPath q e k h u) :
    DifferentiableAt ℝ (fun t => raised e (k t)) 0 := by
  have d : ContDiff ℝ ∞ (raised e) := by unfold raised; poly_fam
  exact (d.differentiable (by simp) _).comp _ g.diff_k

lemma tensor_diff {u v w : ℝ → Phase}
    (du : DifferentiableAt ℝ u 0)
    (dv : DifferentiableAt ℝ v 0)
    (dw : DifferentiableAt ℝ w 0) :
    DifferentiableAt ℝ (fun t => spinTensor e (u t) (v t) (w t)) 0 := by
  have d : ContDiff ℝ ∞ (fun x : Phase × Phase × Phase => spinTensor e x.1 x.2.1 x.2.2) := by
    poly_fam
  have g := (d.differentiable (by simp) _).comp _ (du.prodMk (dv.prodMk dw))
  simpa only [Function.comp_def] using g

lemma TokenPath.cancel [IconAPI] [KineticAPI] {u v w}
    (hu : TokenPath q e k h u)
    (hv : TokenPath q e l h' v)
    (hw : TokenPath q e m h'' w)
    (hl : l 0 = a • k 0) (hm : m 0 = b • k 0) :
    Vanishes (fun t => spin q e (h t)
      (token (k t) (u t)) (token (l t) (v t)) (token (m t) (w t))) := by
  have pu := hu.polar.self_of_nhds
  have pv := hv.polar.self_of_nhds
  have pw := hw.polar.self_of_nhds
  have z := tensor_vanish pu pv pw hl hm
  let f := fun t => alt (spinTensor e (u t) (v t) (w t))
  have z' : f 0 = 0 := by unfold f; rw [z, alt_lin.map_zero]
  have d : HasDerivAt f 0 0 := cancel_deriv hu.diff_ray hv.diff_ray hw.diff_ray
    (ray_ne pu) (scale_ne pv hl) (scale_ne pw hm)
    (by rw [hl, raised_scale]) (by rw [hm, raised_scale]) (tensor_diff hu.diff hv.diff hw.diff)
    z ((hu.polar.and (hv.polar.and hw.polar)).mono (fun _ g => holds g.1 g.2.1 g.2.2))
  apply (vanishes_real z' d).congr
  filter_upwards [hu.unit, hu.polar, hv.polar, hw.polar] with t unit uu vv ww
  rw [spin_token unit uu.free.adm vv.free.adm ww.free.adm, current_alt vv.canon ww.canon]

lemma spin_mix₁ (q e h x y z x' c) :
    spin q e h (x + c • x') y z = spin q e h x y z + c * spin q e h x' y z := by
  unfold spin
  rw [mulVec_add, mulVec_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]

lemma spin_mix₂ (q e h x y z y' c) :
    spin q e h x (y + c • y') z = spin q e h x y z + c * spin q e h x y' z := by
  unfold spin
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, mul_left_comm _ c]

lemma spin_mix₃ (q e h x y z z' c) :
    spin q e h x y (z + c • z') = spin q e h x y z + c * spin q e h x y z' := by
  unfold spin
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add,
    mul_left_comm _ c]

lemma diff_mv {I J : Type} [Fintype I] [Fintype J]
    {A : ℝ → Matrix I J ℂ} {v : ℝ → J → ℂ}
    (hA : DifferentiableAt ℝ A 0) (hv : DifferentiableAt ℝ v 0) :
    DifferentiableAt ℝ (fun t => A t *ᵥ v t) 0 := by
  have h : DifferentiableAt ℝ (fun t => (A t : I → J → ℂ)) 0 := hA
  unfold Matrix.mulVec dotProduct
  refine differentiableAt_pi.mpr fun i => ?_
  exact DifferentiableAt.fun_sum (fun j _ =>
    (differentiableAt_pi.mp (differentiableAt_pi.mp h i) j).mul (differentiableAt_pi.mp hv j))

variable [IconAPI]
variable {x y z : ℝ → Ix.State → ℂ}

lemma PolarPath.diff_extract (g : PolarPath q e k h x) :
    DifferentiableAt ℝ (fun t => extract q (h t) *ᵥ x t) 0 := by
  refine diff_mv ?_ g.diff_v
  have hI : DifferentiableAt ℝ (fun _ : ℝ => ESU.I₀ (0, q)) 0 := differentiableAt_const _
  have d := (extract_smooth.differentiable (by simp) _).comp _ (hI.prodMk g.diff_h)
  simp only [Function.comp_def] at d
  exact d

lemma PolarPath.split (g : PolarPath q e k h x) (he : Regular e)
    (F : ℝ → (Ix.State → ℂ) → ℂ)
    (hF : ∀ t r s c, F t (r + c • s) = F t r + c * F t s)
    (hz : ∀ u, TokenPath q e k h u → Vanishes (fun t => F t (token (k t) (u t)))) :
    Vanishes (fun t => F t (x t)) := by
  have hu : ∀ᶠ t in 𝓝 0, column (k t) ⬝ᵥ h t = 1 := g.polar.mono fun _ p => p.unit
  have r : TokenPath q e k h (fun t => getRe q (h t) (x t)) :=
    ⟨hu, g.diff_ζ,
      phaseRe.toContinuousLinearMap.differentiableAt.comp _ g.diff_extract,
      g.polar.mono fun _ p => p.re he⟩
  have i : TokenPath q e k h (fun t => getIm q (h t) (x t)) :=
    ⟨hu, g.diff_ζ,
      phaseIm.toContinuousLinearMap.differentiableAt.comp _ g.diff_extract,
      g.polar.mono fun _ p => p.im he⟩
  apply ((hz _ r).mix (hz _ i) Complex.I).congr
  filter_upwards [g.polar] with t p
  rw [← hF, p.token_eq]

lemma collinear_path [KineticAPI] (he : Regular e)
    (hx : PolarPath q e k h x) (hy : PolarPath q e l h' y) (hz : PolarPath q e m h'' z)
    (hl : l 0 = a • k 0) (hm : m 0 = b • k 0) :
    Vanishes (fun t => spin q e (h t) (x t) (y t) (z t)) := by
  refine hx.split he (fun t r => spin q e (h t) r (y t) (z t))
    (fun _ _ _ _ => spin_mix₁ ..) (fun u hu => ?_)
  refine hy.split he (fun t s => spin q e (h t) (token (k t) (u t)) s (z t))
    (fun _ _ _ _ => spin_mix₂ ..) (fun v hv => ?_)
  exact hz.split he (fun t => spin q e (h t) (token (k t) (u t)) (token (l t) (v t)))
    (fun _ _ _ _ => spin_mix₃ ..) (fun w hw => hu.cancel hv hw hl hm)

omit [IconAPI] in
lemma Polar.constant {r s v} (g : Polar q e r s v) :
    PolarPath q e (fun _ => r) (fun _ => s) (fun _ => v) :=
  ⟨Eventually.of_forall (fun _ => g), differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _⟩

/-! ### Assembly -/

variable [LiftAPI] [KineticAPI]

theorem sound (he : Regular e) : Sound e where
  off_null _ _ _ kn hu := off_null he kn hu
  on_null _ _ _ _ kn hu hr := on_null he hu hr kn
  transverse hv := hv.transverse he
  tie kn hu nn beat hv := tie he ⟨kn, nn, beat⟩ hu hv
  screen hr hv hw := screen_eval he rfl hr hv hw
  collinear hv hw hz :=
    (collinear_path he hv.constant hw.constant hz.constant rfl rfl).1
  collinear_deriv hv hw hz wa wb := (collinear_path he hv hw hz wa wb).2

end Pencil

theorem makePencilKernelAPI [IconAPI] [Wave.LiftAPI] [Wave.KineticAPI] :
    Pencil.KernelAPI where
  sound := Pencil.regular_nhds.mono fun _ => Pencil.sound

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.makePencilKernelAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
