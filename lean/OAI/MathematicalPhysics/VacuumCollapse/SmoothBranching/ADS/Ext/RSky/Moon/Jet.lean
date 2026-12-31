module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Linear spin model

On the round photon band we use the Schwarzschild optical Hamiltonian plus
the linear-in-spin term. We verify this jet directly from the BL formula
and set up a smooth remainder allowing metric perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith TangentTactic

open Sky.Photon Ax _root_.Set _root_.Filter
open scoped Topology Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed

open Kerr Matrix

abbrev Pair := V 3 × V 3

def D (q : Pair) := q.1 ⬝ᵥ q.2
def turn (x : V 3) := vec3 (-x 1) (x 0) 0
def J (q : Pair) := turn q.1 ⬝ᵥ q.2

abbrev r (q : Pair) := rad q.1
def f (r : ℝ) := 1 - 2 / r
def normSq (q : Pair) :=
  q.2 ⬝ᵥ q.2 - (1 - f (r q)) * (D q / r q) ^ 2
def base (q : Pair) := √(f (r q) * normSq q)

def spin (s : ℝ) := √3 * s / 2
def frame (s r : ℝ) := √3 * s / r ^ 3
def ham (s : ℝ) (q : Pair) := base q + frame s (r q) * J q

structure Good (q : Pair) : Prop where
  ext : 2 < r q
  ne : q.2 ≠ 0

variable {q : Pair} {k : ℕ∞ω}

lemma turn_dot (x y : V 3) : turn x ⬝ᵥ y = x 0 * y 1 - x 1 * y 0 := by
  rw [dotProduct, Fin.sum_univ_three, turn, vec3_0, vec3_1, vec3_2]
  rarith

lemma turn_perp (x : V 3) : turn x ⬝ᵥ x = 0 := by rw [turn_dot]; rarith

lemma cd_turn : ContDiff ℝ k turn :=
  contDiff_vec3 (contDiff_apply _ _ _).neg (contDiff_apply _ _ _) contDiff_const

lemma cd_J : ContDiff ℝ k J :=
  (cd_turn.comp contDiff_fst).dotProduct contDiff_snd

lemma cd_D : ContDiff ℝ k D := contDiff_fst.dotProduct contDiff_snd

lemma f_pos {r : ℝ} (h : 2 < r) : 0 < f r :=
  sub_pos.mpr ((div_lt_one (zero_lt_two.trans h)).mpr h)

lemma ham_zero : ham 0 q = base q := by
  rw [ham, frame, mul_zero, zero_div, zero_mul, add_zero]

lemma continuous_r : Continuous r := continuous_rad.comp continuous_fst

namespace Good

variable (h : Good q)
include h

lemma eventually : ∀ᶠ z in 𝓝 q, Good z := by
  filter_upwards [continuous_r.continuousAt.eventually (lt_mem_nhds h.ext),
    continuous_snd.continuousAt.eventually_ne h.ne] using fun _ ha hb => ⟨ha, hb⟩

lemma rp : 0 < r q := zero_lt_two.trans h.ext
lemma fp : 0 < f (r q) := f_pos h.ext
lemma xne : q.1 ≠ 0 := rad_pos_iff.mp h.rp
lemma pp : 0 < rad q.2 := rad_pos_iff.mpr h.ne

lemma np : 0 < normSq q := by
  have hd : |D q / r q| ≤ rad q.2 := by
    rw [abs_div, abs_of_pos h.rp, div_le_iff₀ h.rp, mul_comm]
    exact abs_dotProduct_le ..
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hsq
  have he : 0 ≤ 1 - f (r q) := by
    rw [f, sub_sub_cancel]
    exact (div_pos zero_lt_two h.rp).le
  rw [normSq, ← rad_sq]
  rarith [he * hsq, h.fp * sq_pos_of_pos h.pp]

lemma sq : base q ^ 2 = f (r q) * normSq q :=
  Real.sq_sqrt (mul_pos h.fp h.np).le

lemma bp : 0 < base q := Real.sqrt_pos.mpr (mul_pos h.fp h.np)

lemma cd_r : ContDiffAt ℝ k r q :=
  (contDiffAt_rad h.xne).comp q contDiffAt_fst

lemma cd_f : ContDiffAt ℝ k (fun z => f (r z)) q :=
  contDiffAt_const.sub (contDiffAt_const.div h.cd_r h.rp.ne')

lemma cd_base : ContDiffAt ℝ k base q := by
  have : ContDiffAt ℝ k normSq q :=
    (contDiffAt_snd.dotProduct contDiffAt_snd).sub ((contDiffAt_const.sub h.cd_f).mul
      ((cd_D.contDiffAt.div h.cd_r h.rp.ne').pow 2))
  exact (h.cd_f.mul this).sqrt (mul_pos h.fp h.np).ne'

lemma cd_ham (s : ℝ) : ContDiffAt ℝ k (Function.uncurry ham) (s,q) := by
  have cf : ContDiffAt ℝ k (fun y => frame y.1 (r y.2)) (s,q) :=
    ((contDiffAt_const (c := √3)).mul contDiffAt_fst).div
      ((h.cd_r.comp (s,q) contDiffAt_snd).pow 3) (by exact pow_ne_zero _ h.rp.ne')
  exact (h.cd_base.comp (s,q) contDiffAt_snd).add
    (cf.mul (cd_J.contDiffAt.comp (s,q) contDiffAt_snd))

end Good

/-! ## Matrix calculation -/

abbrev M := Mat 4 4

namespace Calc

variable (x : V 4)

/-- Diagonal data: temporal `a`, radial `b`, angular 1. -/
def block (a b : ℝ) : M :=
  1 + (a-1) • square dt + (b-1) • square (dr x)

lemma dtdt : dt ⬝ᵥ dt = 1 := dt_dotProduct _
lemma dtdr : dt ⬝ᵥ dr x = 0 := dt_dotProduct _
lemma drdt : dr x ⬝ᵥ dt = 0 := (dotProduct_comm ..).trans (dtdr x)
lemma dta : dt ⬝ᵥ axis x = 0 := dt_dotProduct _

lemma dotTx (x p : V 3) : tx 0 x ⬝ᵥ tx 0 p = x ⬝ᵥ p := by
  simp only [dotProduct, Fin.sum_univ_succ (n := 3), tx_zero, tx_succ, zero_mul, zero_add]

lemma axis_tx : axis x = tx 0 (turn (sp x)) := ext4 rfl rfl rfl rfl

lemma dra : dr x ⬝ᵥ axis x = 0 := by
  rw [dr, axis_tx, dotTx, dotProduct_comm, dotProduct_smul, turn_perp, smul_zero]

lemma drdr (hr : 0 < srad x) : dr x ⬝ᵥ dr x = 1 := by
  rw [dr, dotTx]
  exact rad_eq_one.mp (rad_dir (rad_pos_iff.mp hr))

lemma block_mul (hr : 0 < srad x) (a b c d : ℝ) :
    block x a b * block x c d = block x (a*c) (b*d) := by
  simp only [block, square, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    vecMulVec_smul, dtdt, dtdr, drdt, drdr x hr]
  module

lemma gamma0 : gamma 0 x = dt := by rw [gamma, zero_smul, sub_zero]
lemma adjust0 : adjust 0 x = 1 := by rw [adjust, zero_div, zero_smul, sub_zero]
lemma sigma0 : sigma 0 x = srad x ^ 2 := by rw [sigma]; rarith
lemma delta0 {r : ℝ} (h : 0 < r) : delta 0 r = f r * r ^ 2 := by
  rw [delta, f]
  rarith [div_mul_cancel₀ 2 h.ne' * r]

lemma bl0 (hr : 0 < srad x) :
    bl 0 x = block x (-f (srad x)) (f (srad x))⁻¹ := by
  have hs := pow_ne_zero 2 hr.ne'
  dsimp only [bl]
  rw [sigma0, delta0 hr, gamma0, adjust0, pull, transpose_one, Matrix.one_mul,
    Matrix.mul_one, unitAngular, smul_inv_smul₀ hs, mul_div_cancel_right₀ _ hs,
    mul_comm (f _), div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, block]
  module

def inv0 : M := block x (-(f (srad x))⁻¹) (f (srad x))

lemma inv_ok (hr : 2 < srad x) : bl 0 x * inv0 x = 1 := by
  have hp := zero_lt_two.trans hr
  rw [bl0 x hp, inv0, block_mul x hp, neg_mul_neg, mul_inv_cancel₀ (f_pos hr).ne',
    inv_mul_cancel₀ (f_pos hr).ne', block, sub_self, zero_smul, zero_smul,
    add_zero, add_zero]

lemma inv_eq (hr : 2 < srad x) : (bl 0 x)⁻¹ = inv0 x :=
  Matrix.inv_eq_right_inv (inv_ok x hr)

lemma det_ne (hr : 2 < srad x) : (bl 0 x).det ≠ 0 := by
  have e := congrArg det (inv_ok x hr)
  rw [det_mul, det_one] at e
  exact left_ne_zero_of_mul (ne_zero_of_eq_one e)

lemma cd_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → V 4} {y : E} (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y) :
    ContDiffAt ℝ k (fun y => vecMulVec (f y) (g y)) y :=
  contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg j)

lemma tan_outer {f g : ℝ → V 4} {u v : V 4} {x d : ℝ}
    (hf : HasTan x d f u) (hg : HasTan x d g v) :
    HasTan x d (fun y => vecMulVec (f y) (g y)) (vecMulVec u (g x) + vecMulVec (f x) v) :=
  HasTan.matrix_intro fun i => HasTan.pi fun j => (hf.eval i).mul (hg.eval j)

lemma delta_ne (hr : 2 < srad x) (a : ℝ) : delta a (srad x) ≠ 0 :=
  (show 0 < delta a (srad x) from by
    rw [delta]
    rarith [(zero_lt_two.trans hr) * hr, sq_nonneg a]).ne'

lemma cd_bl (hr : 2 < srad x) (a : ℝ) :
    ContDiffAt ℝ k (Function.uncurry bl) (a,x) := by
  have hp := zero_lt_two.trans hr
  have hs := pow_ne_zero 2 hp.ne'
  have ht := (sigma_pos a hp).ne'
  have hx : ContDiffAt ℝ k Prod.snd (a,x) := contDiffAt_snd
  have ha : ContDiffAt ℝ k Prod.fst (a,x) := contDiffAt_fst
  have rr := (contDiffAt_srad hp).comp _ hx
  have dd := (contDiffAt_dr hp).comp _ hx
  have ax := contDiff_axis.contDiffAt.comp _ hx
  have del : ContDiffAt ℝ k (fun z => delta z.1 (srad z.2)) (a,x) :=
    ((rr.pow 2).sub (contDiffAt_const.mul rr)).add (ha.pow 2)
  have sig : ContDiffAt ℝ k (Function.uncurry sigma) (a,x) :=
    (rr.pow 2).add ((ha.pow 2).mul (((contDiffAt_pi.mp hx 3).div rr (by exact hp.ne')).pow 2))
  have c := (rr.pow 2).inv (by exact hs)
  have ang : ContDiffAt ℝ k (fun z => unitAngular z.2) (a,x) :=
    c.smul (contDiffAt_const.sub (cd_outer dd dd))
  have gam : ContDiffAt ℝ k (Function.uncurry gamma) (a,x) :=
    contDiffAt_const.sub (ha.smul (c.smul ax))
  have adj : ContDiffAt ℝ k (Function.uncurry adjust) (a,x) :=
    contDiffAt_const.sub ((ha.div sig (by exact ht)).smul (cd_outer ax gam))
  exact (((sig.div del (by exact delta_ne x hr a)).smul (cd_outer dd dd)).sub
    ((del.div sig (by exact ht)).smul (cd_outer gam gam))).add
    (sig.smul ((adj.matrix_transpose.matrix_mul ang).matrix_mul adj))

def twist := vecMulVec dt (axis x) + vecMulVec (axis x) dt

lemma angular_twist :
    vecMulVec dt (axis x) * unitAngular x + unitAngular x * vecMulVec (axis x) dt =
    (srad x ^ 2)⁻¹ • twist x := by
  have hdt : axis x ⬝ᵥ dt = 0 := (dotProduct_comm ..).trans (dta x)
  have hdr : axis x ⬝ᵥ dr x = 0 := (dotProduct_comm ..).trans (dra x)
  simp only [unitAngular, square, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec, dta, dra,
    hdt, hdr, zero_smul, vecMulVec_zero, sub_zero, twist, smul_add]

lemma tan_bl (hr : 2 < srad x) (d : ℝ) :
    HasTan 0 d (fun a => bl a x) ((-2 * d / srad x ^ 3) • twist x) := by
  have hp := zero_lt_two.trans hr
  have hs := pow_ne_zero 2 hp.ne'
  have ht := (sigma_pos 0 hp).ne'
  have hd := delta_ne x hr 0
  have del : HasTan 0 d (fun a => delta a (srad x)) 0 := by
    unfold delta
    tangent_deriv
    norm_num
  have sig : HasTan 0 d (fun a => sigma a x) 0 := by
    unfold sigma
    tangent_deriv
    norm_num
  have gam : HasTan 0 d (fun a => gamma a x) ((-d / srad x ^ 2) • axis x) := by
    unfold gamma
    tangent_deriv
    rw [axialForm]
    module
  have adj : HasTan 0 d (fun a => adjust a x)
      ((-d / srad x ^ 2) • vecMulVec (axis x) dt) := by
    unfold adjust
    tangent_deriv (disch := exact ht) [sig, tan_outer, gam]
    simp only [zero_mul, zero_div, zero_smul, add_zero, zero_sub, sigma0, gamma0]
    rw [div_eq_mul_inv, neg_mul, neg_smul]
  dsimp only [bl, pull, square]
  tangent_deriv (disch := first | exact ht | exact hd) [sig, tan_outer, gam, adj, del]
  simp only [zero_mul, mul_zero, zero_smul, smul_zero, add_zero,
    zero_sub, zero_add, sigma0, gamma0, adjust0, transpose_one, Matrix.one_mul, Matrix.mul_one,
    transpose_smul, transpose_vecMulVec, Matrix.smul_mul, Matrix.mul_smul,
    smul_vecMulVec, vecMulVec_smul]
  rw [← smul_add, ← smul_add, add_comm (vecMulVec _ _), ← twist, angular_twist,
    delta0 hp, mul_div_cancel_right₀ _ hs, smul_smul, smul_comm (srad x ^ 2),
    smul_inv_smul₀ hs, ← neg_smul, ← add_smul, f]
  module

lemma sandwich (a b : ℝ) : block x a b * twist x * block x a b = a • twist x := by
  have hdt : axis x ⬝ᵥ dt = 0 := (dotProduct_comm ..).trans (dta x)
  have hdr : axis x ⬝ᵥ dr x = 0 := (dotProduct_comm ..).trans (dra x)
  simp only [block, square, twist, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    vecMulVec_zero, dtdt, dtdr, drdt, dta, dra, hdt, hdr, one_smul, zero_smul,
    smul_zero, add_zero, zero_add]
  module

lemma tan_inv (hr : 2 < srad x) (d : ℝ) :
    HasTan 0 d (fun a => (bl a x)⁻¹)
      (((-2 * d / srad x ^ 3) * (f (srad x))⁻¹) • twist x) := by
  have h := (tan_bl x hr d).matrix_inv (det_ne x hr)
  rw [inv_eq x hr, Matrix.mul_smul, Matrix.smul_mul, inv0, sandwich, neg_smul, smul_neg,
    neg_neg, smul_smul] at h
  exact h

def A (G : M) := G 0 0
def B (G : M) (p : V 3) := (G *ᵥ tx 0 p) 0
def C (G : M) (p : V 3) := tx 0 p ⬝ᵥ (G *ᵥ tx 0 p)
def disc (G : M) (p : V 3) := (B G p)^2 - A G * C G p

lemma mat_vec (x y z : V 4) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma A0 : A (inv0 x) = -(f (srad x))⁻¹ := by
  simp only [A, inv0, block, square, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, dt_zero, dr, tx_zero, one_apply_eq]
  rarith

variable (p : V 3)

lemma act0 :
    inv0 x *ᵥ tx 0 p =
      tx 0 p + (f (srad x)-1) • (dr x ⬝ᵥ tx 0 p) • dr x := by
  rw [inv0, block, add_mulVec, add_mulVec, one_mulVec,
    smul_mulVec, square, mat_vec, dt_dotProduct, tx_zero, zero_smul, smul_zero,
    add_zero, smul_mulVec, square, mat_vec]

lemma B0 : B (inv0 x) p = 0 := by
  rw [B, act0, Pi.add_apply, tx_zero, zero_add, dr, Pi.smul_apply, Pi.smul_apply,
    tx_zero, smul_zero, smul_zero]

lemma C0 : C (inv0 x) p = normSq (sp x,p) := by
  rw [C, act0, dotProduct_add, dotTx, dotProduct_smul, dotProduct_smul,
    dotProduct_comm _ (dr _), dr, dotTx, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, normSq, D]
  dsimp only
  change _ = _ - (1 - f (srad x)) * (_ / srad x) ^ 2
  rarith

lemma A' (c : ℝ) : A (c • twist x) = 0 := by
  have e : axis x 0 = 0 := rfl
  simp only [A, twist, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, e]
  rw [mul_zero, zero_mul, add_zero, smul_zero]

lemma act' (c : ℝ) :
    (c • twist x) *ᵥ tx 0 p = c • J (sp x,p) • dt := by
  rw [smul_mulVec, twist, add_mulVec, mat_vec, mat_vec, dt_dotProduct,
    tx_zero, zero_smul, add_zero, axis_tx, dotTx]
  rfl

lemma B' (c : ℝ) : B (c • twist x) p = c * J (sp x,p) := by
  rw [B, act', Pi.smul_apply, Pi.smul_apply, dt_zero, smul_eq_mul, smul_eq_mul, mul_one]

lemma C' (c : ℝ) : C (c • twist x) p = 0 := by
  rw [C, act', dotProduct_comm, smul_dotProduct, smul_dotProduct, dt_dotProduct,
    tx_zero, smul_zero, smul_zero]

open OpticK

lemma root_form (g : M) :
    rootR g p = (B g⁻¹ p - √(disc g⁻¹ p)) / A g⁻¹ := rfl

variable {x p} (h : Good (sp x,p))
include h

lemma disc_eq :
    disc (bl 0 x)⁻¹ p = (-(A (inv0 x)) * base (sp x,p))^2 := by
  rw [inv_eq x h.ext, disc, A0, B0, C0, mul_pow, h.sq]
  change _ = _ * (f (srad x) * _)
  rarith [inv_mul_cancel₀ (f_pos (show 2 < srad x from h.ext)).ne' *
    ((f (srad x))⁻¹ * normSq (sp x,p))]

omit h in
lemma Aneg {x : V 4} (hr : 2 < srad x) : A (inv0 x) < 0 := by
  rw [A0]
  exact neg_lt_zero.mpr (inv_pos.mpr (f_pos hr))

lemma disc_ne : disc (bl 0 x)⁻¹ p ≠ 0 :=
  (disc_eq h).symm ▸ pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (Aneg h.ext).ne) h.bp.ne')

lemma root0 : rootR (bl 0 x) p = base (sp x,p) := by
  rw [root_form, disc_eq h, Real.sqrt_sq
      (mul_pos (neg_pos.mpr (Aneg h.ext)) h.bp).le, inv_eq x h.ext,
    B0, div_eq_iff (Aneg h.ext).ne]
  rarith

lemma root_tan (d : ℝ) :
    HasTan 0 d (fun a => rootR (bl a x) p) (2 * d / srad x ^ 3 * J (sp x,p)) := by
  let m := (-2 * d / srad x ^ 3) * (f (srad x))⁻¹
  have t := tan_inv x h.ext d
  have v := t.mulVec (.const _ _ (tx 0 p))
  rw [mulVec_zero, add_zero] at v
  have ta : HasTan 0 d (fun a => A (bl a x)⁻¹) 0 := by
    have t' := (t.matrix_eval 0).eval 0
    change HasTan 0 d _ (A (m • twist x)) at t'
    rwa [A'] at t'
  have tb : HasTan 0 d (fun a => B (bl a x)⁻¹ p) (m * J (sp x,p)) :=
    (B' x p m) ▸ v.eval 0
  have tc : HasTan 0 d (fun a => C (bl a x)⁻¹ p) 0 := by
    have tc := (HasTan.const _ _ (tx 0 p)).dot v
    rw [zero_dotProduct, zero_add] at tc
    change HasTan 0 d _ (C (m • twist x) p) at tc
    rwa [C'] at tc
  have td : HasTan 0 d (fun a => disc (bl a x)⁻¹ p) 0 := by
    unfold disc
    tangent_deriv [ta, tb, tc]
    rw [inv_eq x h.ext, B0]
    norm_num
  simp only [root_form]
  tangent_deriv [ta, tb, td]
  · rw [inv_eq x h.ext, A0]
    dsimp only [m]
    rw [inv_neg, inv_inv]
    rarith [inv_mul_cancel₀ (f_pos (show 2 < srad x from h.ext)).ne' * (2*d/srad x^3*J (sp x,p))]
  · exact disc_ne h
  · rw [inv_eq x h.ext]
    exact (Aneg h.ext).ne

omit h in
lemma cd_root {G : M} (hg : G.det ≠ 0) (ha : A G⁻¹ ≠ 0) (hd : disc G⁻¹ p ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry rootR) (G,p) := by
  have i : ContDiffAt ℝ k (fun z => z.1⁻¹) (G,p) := contDiffAt_fst.matrix_inv (by exact hg)
  have x : ContDiffAt ℝ k (fun z => tx 0 z.2) (G,p) := contDiffAt_const.tx contDiffAt_snd
  have a := i.matrix_elem 0 0
  have v := i.matrix_mulVec x
  have b := contDiffAt_pi.mp v 0
  exact (b.sub (((b.pow 2).sub (a.mul (x.dotProduct v))).sqrt (by exact hd))).div a (by exact ha)

lemma cd_root0 : ContDiffAt ℝ k (Function.uncurry rootR) (bl 0 x,p) :=
  cd_root (det_ne x h.ext) (by rw [inv_eq x h.ext]; exact (Aneg h.ext).ne) (disc_ne h)

end Calc

open OpticK

lemma root_smul (g : M) {c : ℝ} (hc : 0 ≤ c) (p : V 3) :
    rootR g (c • p) = c * rootR g p := by
  have t := tx_smul 0 p c
  rw [mul_zero] at t
  have d : Calc.disc g⁻¹ (c • p) = c ^ 2 * Calc.disc g⁻¹ p := by
    dsimp only [Calc.disc, Calc.B, Calc.C]
    rw [t, mulVec_smul, Pi.smul_apply, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rarith
  rw [Calc.root_form, Calc.root_form, d, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc,
    Calc.B, t, mulVec_smul, Pi.smul_apply, smul_eq_mul, Calc.B]
  rarith

/-! ## Smooth remainder -/

abbrev Data := ℝ × Pair × M

def defect (d : Data) : ℝ :=
  let s := d.1
  let q := d.2.1
  rootR (bl (spin s) (tx 0 q.1) + s • d.2.2) q.2 - ham s q

def tail := Division.quot Prod.fst defect

lemma spin_zero : spin 0 = 0 := by rw [spin, mul_zero, zero_div]

lemma Good.rebase (h : Good q) : Good (sp (tx 0 q.1),q.2) := by rwa [sp_tx]

lemma Good.cd_defect (h : Good q) :
    ContDiffAt ℝ k defect (0,q,0) := by
  have u : ContDiffAt ℝ k (fun d : Data => spin d.1) (0,q,0) :=
    (contDiffAt_const.mul contDiffAt_fst).div_const _
  have v : ContDiffAt ℝ k (fun d : Data => tx 0 d.2.1.1) (0,q,0) :=
    contDiffAt_const.tx contDiffAt_snd.fst.fst
  have g := ((Calc.cd_bl (tx 0 q.1) h.rebase.ext (spin 0)).comp (0,q,(0:M)) (u.prodMk v)).add
    (contDiffAt_fst.smul contDiffAt_snd.snd)
  refine (ContDiffAt.comp (g := Function.uncurry rootR) _ ?_
    (g.prodMk contDiffAt_snd.fst.snd)).sub
    ((h.cd_ham 0).comp (0,q,0) (contDiffAt_fst.prodMk contDiffAt_snd.fst))
  change ContDiffAt ℝ k _ (bl (spin 0) _ + (0:ℝ) • (0 : M),q.2)
  rw [spin_zero, zero_smul, add_zero]
  exact Calc.cd_root0 h.rebase

lemma Good.defect_vanish (h : Good q) :
    ∀ᶠ d : Data in 𝓝 (0,q,0), d.1 = 0 → defect d = 0 := by
  have t : Continuous (fun d : Data => d.2.1) := continuous_snd.fst
  filter_upwards [t.continuousAt.eventually h.eventually] with d hd he
  dsimp only [defect]
  rw [he, spin_zero, zero_smul, add_zero, Calc.root0 hd.rebase, sp_tx, ham_zero,
    Prod.mk.eta, sub_self]

lemma fst_ne (x : Data) : fderiv ℝ Prod.fst x ≠ 0 := by
  intro h
  have e := (HasTan.fst (HasTan.id x (1,0))).eq
  change fderiv ℝ Prod.fst x (1,0) = 1 at e
  rw [h, _root_.zero_apply] at e
  exact zero_ne_one e

lemma Good.cd_tail (h : Good q) :
    ContDiffAt ℝ 1 tail (0,q,0) :=
  Division.contDiffAt_quot (by decide) contDiffAt_fst h.cd_defect (fst_ne _) h.defect_vanish

lemma Good.tan_defect (h : Good q) :
    HasTan 0 1 (fun s => defect (s,q,0)) 0 := by
  have t : HasTan 0 1 spin (√3/2) := by
    unfold spin
    tangent_deriv
    rarith
  have g := Calc.root_tan h.rebase (√3/2)
  have g' := t.comp (by rw [spin_zero]; exact g)
  have u : HasTan 0 1 (fun s => ham s q) (2 * (√3/2) / r q ^ 3 * J q) := by
    unfold ham frame
    tangent_deriv
    rarith
  rw [srad, sp_tx, Prod.mk.eta, ← r] at g'
  simp only [defect, smul_zero, add_zero]
  simpa only [sub_self] using g'.sub u

lemma Good.tail_zero (h : Good q) : tail (0,q,0) = 0 := by
  have t : HasTan (0:ℝ) 1 (fun s => (s,q,(0:M))) (1,0) :=
    (HasTan.id _ _).prod (.const ..)
  have dt := h.cd_defect.differentiableAt one_ne_zero
  have e : fderiv ℝ defect (0,q,0) (1,0) = 0 :=
    (t.comp (.of_diff dt)).eq.symm.trans h.tan_defect.eq
  rw [Division.fderiv_eq_quot_smul contDiffAt_fst rfl (fst_ne _) dt h.defect_vanish,
    _root_.smul_apply] at e
  have de : fderiv ℝ Prod.fst ((0,q,0) : Data) (1,0) = 1 := (HasTan.fst (HasTan.id _ _)).eq
  rwa [de, smul_eq_mul, mul_one] at e

lemma Good.tail_flat (h : Good q) (v : Pair) :
    fderiv ℝ tail (0,q,0) (0,v,0) = 0 := by
  have t : HasTan q v (fun y => ((0 : ℝ),y,(0:M))) (0,v,0) :=
    (HasTan.const ..).prod ((HasTan.id ..).prod (.const ..))
  have e : (fun y => tail (0,y,0)) =ᶠ[𝓝 q] fun _ => 0 :=
    h.eventually.mono fun _ hg => hg.tail_zero
  exact (t.comp (.of_diff (h.cd_tail.differentiableAt one_ne_zero))).eq.symm.trans
    (by rw [e.fderiv_eq, fderiv_const_apply, _root_.zero_apply])

def residue (s : ℝ) (g : Field4) (x : V 4) : M :=
  s⁻¹ • (g - bl (spin s)) x

lemma split_root {s : ℝ} (hs : s ≠ 0) (g : Field4) (x : V 4) (p : V 3) :
    rootR (g x) p =
      ham s (sp x,p) + s * tail (s,(sp x,p),residue s g x) := by
  have e : s * tail (s,(sp x,p),residue s g x) = defect (s,(sp x,p),residue s g x) :=
    Division.smul_quot (f := Prod.fst) (g := defect) (x := (s,_,_)) (fun h => (hs h).elim)
  rw [e]
  dsimp only [defect, residue]
  have hx : bl (spin s) (tx 0 (sp x)) = bl (spin s) x := rfl
  rw [hx, smul_inv_smul₀ hs, Pi.sub_apply, add_sub_cancel, add_sub_cancel]

/-! ## Model dynamics

Compute the exact reduced saddle variables. We use `√f * D` instead of
just `D` so that its acceleration is independent of radial momentum except
through energy.
-/

def din (s : ℝ) (q : Pair) := fderiv ℝ (Function.uncurry ham) (s,q)

def model (s : ℝ) (q : Pair) : Pair :=
  (fun i => din s q (0,0,Pi.single i 1), fun i => -din s q (0,Pi.single i 1,0))

lemma dual3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (j : V 3 →L[ℝ] E) (x : V 3) :
    L (j x) = x ⬝ᵥ (fun i => L (j (Pi.single i 1))) := by
  have h : (∑ i, x i • (Pi.single i 1 : V 3)) = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i _ hi
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  conv => lhs; rw [← h]
  simp only [map_sum, map_smul, dotProduct, smul_eq_mul]

open ContinuousLinearMap (inl inr) in
lemma din_dot_p (s : ℝ) (q : Pair) (p : V 3) :
    din s q (0,0,p) = p ⬝ᵥ (model s q).1 :=
  dual3 (din s q) ((inr ℝ ℝ Pair).comp (inr ℝ (V 3) (V 3))) p

open ContinuousLinearMap (inl inr) in
lemma din_dot_x (s : ℝ) (q : Pair) (x : V 3) :
    din s q (0,x,0) = -(x ⬝ᵥ (model s q).2) := by
  change _ = -(x ⬝ᵥ -(fun i => din s q (0,Pi.single i 1,0)))
  rw [dotProduct_neg, neg_neg]
  exact dual3 (din s q) ((inr ℝ ℝ Pair).comp (inl ℝ (V 3) (V 3))) x

lemma din_dot (s : ℝ) (q v : Pair) :
    din s q (0,v) = v.2 ⬝ᵥ (model s q).1 - v.1 ⬝ᵥ (model s q).2 := by
  rw [sub_eq_add_neg, ← din_dot_x, ← din_dot_p, ← map_add, Prod.mk_add_mk,
    Prod.mk_add_mk, zero_add, zero_add, add_zero]

lemma din_model (s : ℝ) (q : Pair) :
    din s q (0,model s q) = 0 := by
  rw [din_dot, dotProduct_comm, sub_self]

lemma turn_sym (x y : V 3) : turn x ⬝ᵥ y = -(x ⬝ᵥ turn y) := by
  rw [dotProduct_comm x, turn_dot, turn_dot]
  rarith

lemma tan_turn (x v : V 3) : HasTan x v turn (turn v) := by
  refine HasTan.pi fun i => ?_
  fin_cases i
  · exact ((HasTan.id x v).eval 1).neg
  · exact (HasTan.id x v).eval 0
  · exact .const ..

def stretch (q : Pair) := √(f (r q))
def push (q : Pair) := stretch q * D q

lemma tan_D (q v : Pair) :
    HasTan q v D (v.1 ⬝ᵥ q.2 + q.1 ⬝ᵥ v.2) :=
  (HasTan.id _ _).fst.dot (HasTan.id _ _).snd

lemma tan_J (q v : Pair) :
    HasTan q v J (turn v.1 ⬝ᵥ q.2 + turn q.1 ⬝ᵥ v.2) :=
  ((HasTan.id q v).fst.comp (tan_turn ..)).dot (HasTan.id _ _).snd

namespace Good

variable (h : Good q)
include h

lemma tan_ham (s : ℝ) (v : Pair) : HasTan q v (ham s) (din s q (0,v)) :=
  ((HasTan.const q v s).prod (HasTan.id q v)).comp
    (.of_diff ((h.cd_ham s).differentiableAt one_ne_zero))

lemma tan_r (v : Pair) : HasTan q v r ((q.1 ⬝ᵥ v.1) / r q) := by
  refine (HasTan.id ..).fst.comp (g := rad) ⟨differentiableAt_rad h.xne, ?_⟩
  rw [fderiv_rad h.xne, dir, smul_dotProduct, smul_eq_mul, ← r, div_eq_inv_mul]

lemma stretch_pos : 0 < stretch q := Real.sqrt_pos.mpr h.fp
lemma stretch_sq : stretch q ^ 2 = f (r q) := Real.sq_sqrt h.fp.le
lemma cd_stretch : ContDiffAt ℝ k stretch q := h.cd_f.sqrt h.fp.ne'
lemma cd_push : ContDiffAt ℝ k push q := h.cd_stretch.mul cd_D.contDiffAt

lemma var_f {v : Pair} {t : ℝ} (ht : HasTan q v r (t * r q)) :
    HasTan q v (fun z => f (r z)) ((1-f (r q)) * t) := by
  unfold f
  tangent_deriv (disch := exact h.rp.ne') [ht]
  rw [sub_sub_cancel, ← inv_pow]
  rarith [mul_inv_cancel₀ h.rp.ne' * (2 * (r q)⁻¹ * t)]

lemma var_frame (s : ℝ) {v : Pair} {t : ℝ} (ht : HasTan q v r (t * r q)) :
    HasTan q v (fun z => frame s (r z)) (-3*t*frame s (r q)) := by
  unfold frame
  tangent_deriv (disch := exact pow_ne_zero _ h.rp.ne') [ht]
  norm_num
  field_simp [h.rp.ne']

lemma var_sq {v : Pair} {t d : ℝ} (ht : HasTan q v r (t * r q)) (hd : HasTan q v D d) :
    HasTan q v normSq
      (2*(v.2 ⬝ᵥ q.2) +
        (1-f (r q)) * (3*(D q/r q)^2*t - 2*(D q/r q)*(d/r q))) := by
  have hx := var_f h ht
  unfold normSq
  tangent_deriv (disch := exact h.rp.ne') [hx, ht, hd]
  rw [dotProduct_comm q.2]
  norm_num
  field_simp [h.rp.ne']
  ring

lemma variation (s : ℝ) (v : Pair) (t d j : ℝ)
    (ht : q.1 ⬝ᵥ v.1 = t * r q ^ 2)
    (hd : v.1 ⬝ᵥ q.2 + q.1 ⬝ᵥ v.2 = d)
    (hj : -(v.1 ⬝ᵥ turn q.2) + turn q.1 ⬝ᵥ v.2 = j) :
    din s q (0,v) =
      (1 / (2 * base q)) *
        ((1-f (r q)) * t * normSq q + f (r q) *
          (2*(v.2 ⬝ᵥ q.2) +
            (1-f (r q)) * (3*(D q/r q)^2*t - 2*(D q/r q)*(d/r q)))) +
      (-3*t*frame s (r q)*J q + frame s (r q) * j) := by
  have a := h.tan_r v
  rw [ht, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ h.rp.ne'] at a
  have b := tan_D q v
  rw [hd] at b
  have c := tan_J q v
  rw [turn_sym, hj] at c
  exact (h.tan_ham s v).eq.symm.trans
    ((((h.var_f a).mul (h.var_sq a b)).sqrt (mul_pos h.fp h.np).ne').add
      ((h.var_frame s a).mul c)).eq

lemma velocity (s : ℝ) (p : V 3) :
    p ⬝ᵥ (model s q).1 =
      f (r q) / base q *
        (p ⬝ᵥ q.2 - (1-f (r q)) * (D q/r q) * ((q.1 ⬝ᵥ p)/r q)) +
      frame s (r q) * (turn q.1 ⬝ᵥ p) := by
  rw [← din_dot_p, h.variation s _ 0 (q.1 ⬝ᵥ p) (turn q.1 ⬝ᵥ p)]
  · ring
  · rw [dotProduct_zero, zero_mul]
  · rw [zero_dotProduct, zero_add]
  · rw [zero_dotProduct, neg_zero, zero_add]

lemma radial_dot (s : ℝ) :
    q.1 ⬝ᵥ (model s q).1 = f (r q) ^ 2 * D q / base q := by
  rw [h.velocity, turn_perp, ← D, ← rad_sq, ← r, pow_two (r q),
    mul_div_cancel_right₀ _ h.rp.ne', mul_assoc (1 - _), div_mul_cancel₀ _ h.rp.ne']
  rarith

lemma conserve (s : ℝ) :
    fderiv ℝ J q (model s q) = 0 := by
  have z := h.variation s (turn q.1, turn q.2) 0 0 0
    (by rw [dotProduct_comm, turn_perp, zero_mul])
    (by rw [turn_sym, neg_add_cancel]) (by rw [neg_add_cancel])
  rw [din_dot, turn_perp] at z
  rw [(tan_J ..).eq, turn_sym, dotProduct_comm (model s q).1]
  dsimp only at z
  rarith [z]

lemma dilation (s : ℝ) :
    fderiv ℝ D q (model s q) =
      (1/(2*base q)) *
        ((3*f (r q)-1)*normSq q - f (r q)*(1-f (r q))*(D q/r q)^2)
      + 3*frame s (r q)*J q := by
  have z := h.variation s (-q.1,q.2) (-1) 0 0
    (by rw [dotProduct_neg, ← rad_sq, neg_one_mul])
    (by rw [neg_dotProduct, neg_add_cancel])
    (by rw [neg_dotProduct, turn_sym, neg_neg, add_neg_cancel])
  rw [din_dot, neg_dotProduct] at z
  rw [(tan_D ..).eq, dotProduct_comm (model s q).1]
  dsimp only [normSq] at *
  rarith [z]

lemma acceleration (s : ℝ) :
    fderiv ℝ push q (model s q) =
      stretch q * (((3*f (r q)-1)/(2*f (r q))) * base q + 3*frame s (r q)*J q) := by
  have a : HasTan q (model s q) r ((f (r q)^2 * D q / base q / r q^2) * r q) := by
    rw [pow_two (r q), ← div_div, div_mul_cancel₀ _ h.rp.ne',
      ← h.radial_dot s]
    exact h.tan_r _
  have b := ((h.var_f a).sqrt h.fp.ne').mul
    (HasTan.of_diff (tan_D q (model s q)).diff)
  change HasTan _ _ push (_ + stretch q * _) at b
  rw [b.eq, h.dilation, ← stretch]
  have e : normSq q = base q^2 / f (r q) :=
    (eq_div_iff h.fp.ne').mpr ((mul_comm ..).trans h.sq.symm)
  rw [e, ← h.stretch_sq]
  field_simp [h.bp.ne', h.rp.ne', h.stretch_pos.ne']
  ring

lemma cont_din (s : ℝ) :
    ContinuousAt (Function.uncurry din) (s,q) :=
  (h.cd_ham s).continuousAt_fderiv one_ne_zero

lemma cont_model (s : ℝ) :
    ContinuousAt (Function.uncurry model) (s,q) :=
  (continuousAt_pi.mpr fun _ => (h.cont_din s).clm_apply continuousAt_const).prodMk
    (continuousAt_pi.mpr fun _ => ((h.cont_din s).clm_apply continuousAt_const).neg)

end Good

/-! ### Saddle variables

`z`: radial distance in scaled units (same as `R`).
`u`: radius adjusted for pitch (specific angular momentum).
`v`: rescaled radial speed.
-/

def shape (r : ℝ) := (2*r-3)*√3 / r^3
def z (s : ℝ) (q : Pair) := (r q - 3) / s

def inc (s : ℝ) (q : Pair) := J q / ham s q
def vert (s : ℝ) (q : Pair) := q.2 2 / ham s q
def fac (s : ℝ) (q : Pair) := stretch q / ham s q

def u (s : ℝ) (q : Pair) := z s q + shape (r q) * inc s q
def v (s : ℝ) (q : Pair) := push q / ham s q / s

def kz (s : ℝ) (q : Pair) := f (r q)^2 * ham s q / (r q * base q * stretch q)
def ku (s : ℝ) (q : Pair) := (1 + s * deriv shape (r q) * inc s q) * kz s q
def kv (q : Pair) := stretch q / (r q * f (r q))

lemma v_eq (s : ℝ) (q : Pair) : v s q = fac s q * D q / s := by
  unfold v fac push
  rarith

lemma cd_shape {r : ℝ} (h : 0 < r) : ContDiffAt ℝ k shape r := by
  have t : ContDiffAt ℝ k (fun y => 2*y-3) r :=
    ((contDiffAt_const (c := (2:ℝ))).mul contDiffAt_id).sub contDiffAt_const
  exact (t.mul (contDiffAt_const (c := √3))).div
    (contDiffAt_id.pow 3) (by exact pow_ne_zero _ h.ne')

namespace Good

variable (h : Good q) {s : ℝ}
include h

lemma cd_inc (he : ham s q ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry inc) (s,q) :=
  (cd_J.comp contDiff_snd).contDiffAt.div (h.cd_ham s) (by exact he)

lemma cd_vert (he : ham s q ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry vert) (s,q) :=
  (contDiffAt_pi.mp contDiffAt_snd.snd 2).div (h.cd_ham s) (by exact he)

lemma cd_fac (he : ham s q ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry fac) (s,q) :=
  (h.cd_stretch.comp (s,q) contDiffAt_snd).div (h.cd_ham s) (by exact he)

lemma tan_z (s : ℝ) (w : Pair) :
    HasTan q w (z s) ((q.1 ⬝ᵥ w.1)/r q / s) := by
  unfold z
  simpa only [sub_zero] using ((h.tan_r w).sub (.const _ _ 3)).div_const s

lemma model_z (he : ham s q ≠ 0) :
    fderiv ℝ (z s) q (model s q) = kz s q * v s q := by
  rw [(h.tan_z ..).eq, h.radial_dot, kz, v, push, ← mul_div_assoc]
  apply congrArg (· / s)
  field_simp [he, h.stretch_pos.ne']

lemma tan_inc (he : ham s q ≠ 0) (w : Pair) :
    HasTan q w (inc s) (fderiv ℝ (inc s) q w) :=
  .of_diff (((tan_J q w).div (h.tan_ham s w) he).diff)

lemma model_inc (he : ham s q ≠ 0) :
    fderiv ℝ (inc s) q (model s q) = 0 := by
  unfold inc
  rw [((HasTan.of_diff (tan_J q (model s q)).diff).div (h.tan_ham s (model s q)) he).eq,
    h.conserve, din_model]
  rarith

lemma tan_u (hs : s ≠ 0) (he : ham s q ≠ 0) (w : Pair) :
    HasTan q w (u s)
      ((1 + s * deriv shape (r q) * inc s q) * fderiv ℝ (z s) q w +
        shape (r q) * fderiv ℝ (inc s) q w) := by
  have d := ((cd_shape h.rp).differentiableAt one_ne_zero).hasDerivAt
  have t := (h.tan_z s w).add (((h.tan_r w).chain d).mul (h.tan_inc he w))
  rw [(h.tan_z ..).eq]
  unfold u
  convert t using 1
  rarith [mul_div_cancel₀ ((q.1 ⬝ᵥ w.1)/r q) hs * (deriv shape (r q) * inc s q)]

lemma model_u (hs : s ≠ 0) (he : ham s q ≠ 0) :
    fderiv ℝ (u s) q (model s q) = ku s q * v s q := by
  rw [(h.tan_u hs he ..).eq, h.model_z he, h.model_inc he, mul_zero, add_zero, ku]
  exact (mul_assoc ..).symm

lemma tan_v (he : ham s q ≠ 0) (w : Pair) :
    HasTan q w (v s)
      (fderiv ℝ (fac s) q w * (D q/s) +
        fac s q * ((w.1 ⬝ᵥ q.2 + q.1 ⬝ᵥ w.2) / s)) := by
  have dt : DifferentiableAt ℝ (fac s) q :=
    ((HasTan.of_diff (h.cd_stretch.differentiableAt one_ne_zero)).div (h.tan_ham s w) he).diff
  rw [show v s = fun q => fac s q * (D q/s) by funext q; rw [v_eq, mul_div_assoc]]
  exact (HasTan.of_diff dt).mul ((tan_D q w).div_const s)

lemma model_v (hs : s ≠ 0) (he : ham s q ≠ 0) :
    fderiv ℝ (v s) q (model s q) = kv q * u s q := by
  have t := ((HasTan.of_diff (h.cd_push.differentiableAt one_ne_zero)).div
    (h.tan_ham s (model s q)) he).div_const s
  unfold v
  rw [t.eq, h.acceleration, din_model, mul_zero, mul_zero, add_zero, u, z, inc, kv]
  field_simp [hs, he, h.rp.ne', h.fp.ne']
  unfold ham f frame shape
  rarith [div_mul_cancel₀ 2 h.rp.ne' * (stretch q * base q),
    div_mul_cancel₀ 2 h.rp.ne' * (stretch q * (√3*s/r q^3) * J q)]

end Good

/-! ### Momentum normalization -/

def plaque (c : ℝ) (y : Pt) : Pair := (sp y.1,c • y.2)

variable {c : ℝ} (s : ℝ) (y : Pt)

lemma plaque_D : D (plaque c y) = c * (sp y.1 ⬝ᵥ y.2) :=
  dotProduct_smul ..

lemma plaque_J : J (plaque c y) = c * pPhi y := by
  dsimp only [J, plaque]
  rw [dotProduct_smul, turn_dot]
  rfl

lemma plaque_ham (hc : 0 ≤ c) :
    ham s (plaque c y) = c * ham s (plaque 1 y) := by
  have n : normSq (plaque c y) = c ^ 2 * normSq (plaque 1 y) := by
    simp only [normSq, plaque_D]
    dsimp only [plaque, r]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, one_smul]
    rarith
  simp only [ham, base, n, plaque_J]
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  dsimp only [plaque, r]
  rarith

lemma plaque_u (hc : 0 < c) : u s (plaque c y) = u s (plaque 1 y) := by
  simp only [u, inc, plaque_J]
  rw [plaque_ham s y hc.le, mul_div_mul_left _ _ hc.ne', one_mul]
  rfl

lemma plaque_vert (hc : 0 < c) : vert s (plaque c y) = vert s (plaque 1 y) := by
  unfold vert
  rw [plaque_ham s y hc.le]
  dsimp only [plaque]
  rw [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne', one_smul]

lemma plaque_v (hc : 0 < c) : v s (plaque c y) = v s (plaque 1 y) := by
  simp only [v, push, plaque_D]
  rw [plaque_ham s y hc.le, mul_left_comm, mul_div_mul_left _ _ hc.ne', one_mul]
  rfl

lemma tan_plaque (c : ℝ) (y w : Pt) : HasTan y w (plaque c) (plaque c w) := by
  have t := (HasTan.const y w c).smul (HasTan.id y w).snd
  rw [zero_smul, zero_add] at t
  exact (HasTan.id y w).fst.sp.prod t

/-! ### Exact vector field comparison -/

def pack (s c : ℝ) (g : Field4) (y : Pt) : Data :=
  (s,plaque c y,residue s g y.1)

variable {s y} {g : Field4}

structure Valid (s c : ℝ) (g : Field4) (y : Pt) : Prop where
  ne : s ≠ 0
  pos : 0 < c
  good : Good (plaque c y)
  dr : DifferentiableAt ℝ (residue s g) y.1
  dt : DifferentiableAt ℝ tail (pack s c g y)

namespace Valid

variable (h : Valid s c g y)
include h

lemma gradient (w : Pt) :
    c * fderiv ℝ (H g) y w =
      din s (plaque c y) (0,plaque c w) +
      s * fderiv ℝ tail (pack s c g y)
        (0,plaque c w,fderiv ℝ (residue s g) y.1 w.1) := by
  have e : H g = (fun t => (ham s (plaque c t) + s * tail (pack s c g t)) / c) := by
    funext t
    unfold H
    rw [eq_div_iff h.pos.ne', mul_comm, ← root_smul _ h.pos.le]
    exact split_root h.ne ..
  have p := tan_plaque c y w
  have k := (HasTan.const _ _ s).prod
    (p.prod ((HasTan.id ..).fst.comp (.of_diff h.dr)))
  change HasTan _ _ (pack s c g) _ at k
  have b := (HasTan.const _ _ s).mul (k.comp (.of_diff h.dt))
  rw [e, (((p.comp (h.good.tan_ham s _)).add b).div_const c).eq,
    mul_div_cancel₀ _ h.pos.ne', zero_mul, zero_add]

lemma velocity (i : Fin 3) :
    ((plaque c (flow g y)).1 - (model s (plaque c y)).1) i =
      s * fderiv ℝ tail (pack s c g y) (0,(0,Pi.single i 1),0) := by
  have p : plaque c (0,Pi.single i 1) = c • ((0,Pi.single i 1) : Pair) := by
    rw [Prod.smul_mk, smul_zero]
    rfl
  have e := h.gradient (0,Pi.single i 1)
  rw [p, map_zero, ← show c • ((0,(0,Pi.single i 1)) : ℝ × Pair) = (0,c • _) by
    rw [Prod.smul_mk, smul_zero],
    ← show c • ((0,(0,Pi.single i 1),0) : Data) = (0,c • _,0) by
      rw [Prod.smul_mk, Prod.smul_mk _ (_ : Pair), smul_zero, smul_zero],
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  dsimp only [plaque, flow]
  rw [sp_tx, Pi.sub_apply]
  apply mul_left_cancel₀ h.pos.ne'
  dsimp only [model, plaque] at *
  rarith [e]

def posCLM : V 3 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := tx 0
      map_add' := fun x y => by rw [← tx_add, zero_add]
      map_smul' := fun c x => (by rw [RingHom.id_apply, ← tx_smul, mul_zero]) }

omit h in
lemma flow_momentum (g : Field4) (y : Pt) (x : V 3) :
    fderiv ℝ (H g) y (tx 0 x,0) = -(x ⬝ᵥ (flow g y).2) := by
  have e := dual3 (fderiv ℝ (H g) y)
    ((ContinuousLinearMap.inl ℝ (V 4) (V 3)).comp posCLM) x
  change fderiv ℝ (H g) y (tx 0 x,0) =
    x ⬝ᵥ (fun i => fderiv ℝ (H g) y (tx 0 (Pi.single i 1),0)) at e
  simp only [tx_single_succ] at e
  rw [← dotProduct_neg]
  dsimp only [flow]
  simpa only [Pi.neg_def, neg_neg] using e

lemma momentum (x : V 3) :
    x ⬝ᵥ ((plaque c (flow g y)).2 - (model s (plaque c y)).2) =
      -(s * fderiv ℝ tail (pack s c g y)
        (0,(x,0),fderiv ℝ (residue s g) y.1 (tx 0 x))) := by
  have e := h.gradient (tx 0 x,0)
  have p : plaque c (tx 0 x,0) = (x,0) := by
    dsimp only [plaque]
    rw [sp_tx, smul_zero]
  rw [p, din_dot_x, flow_momentum] at e
  change x ⬝ᵥ (c • _ - _) = _
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rarith [e]

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon
