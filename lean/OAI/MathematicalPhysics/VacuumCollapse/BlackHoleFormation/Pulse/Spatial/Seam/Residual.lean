module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Reference
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Zoom

/-!
# Reference gauge mismatch

`residual` measures how far the reference data (map and gauge)
are from taking one model spacetime (linear Kerr) into the
other. `Lit.residual_at` reduces it to `mismatch`, which uses
only fixed kernels of arguments that will stay in a compact set.
Crucially it vanishes through first order in the spin arguments:
`first_mismatch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped AP.CR AP.Reg

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt
open AP.Bundle

/-! ## Exact reference residuals as fixed kernels

Using a common scale in each comparison lets us ignore the
delay logarithm entirely in these kernels.

Future normalization, so the future radial coordinate is x.
`pastA` represents A evaluated on a tangent after reference
map pullback, `pastN` the same for N but multiplied by the
v ratio. Past W divided by the ratio squared is represented
by `linW`. The formulas use the same x after these
normalizations; see the scaling identities at the end of
this section.
-/

section Kernels

/-- Linear Kerr state. -/
def lin (m x : ℝ) (k : KH) : State := KP.modelAt m x k.1 (ih k)

def linC (m x : ℝ) (k : KH) := (lin m x k).conn
def linW (m x : ℝ) (k : KH) := weigh x (lin m x k).psi

/-- Future tangent components; (dt, δ), (ζ, iω). -/
abbrev Line := (ℝ × ℝ) × (ℂ × ℝ)

def omega (l : Line) : ℂ := -I * l.2.2

def line (x : ℝ) (u : Q) (d : Pt) : Line :=
  ((d.t, dlt x d), (zForm u d.q, (vertForm u d.q).im))

lemma omega_line (x u d) : omega (line x u d) = aForm u d.q := (aForm_eq ..).symm

variable (m x : ℝ) (l : Line) (k : KH)

/-- Future model, using -spin. -/
def laterA := evalA (linC m x (-k)) l.1.1 l.2.1 (omega l)
def laterN := evalN x (linC m x (-k)) l.1.1 l.1.2 l.2.1

def pastA := evalA (linC m x k)
  (mirrorY (gap m x) x l.1.1 l.1.2)
  (mirrorZ (gap m x) x k l.1.2 l.2.1)
  (mirrorO (gap m x) x k l.1.2 (omega l))

def pastN := evalN x (linC m x k)
  (mirrorY (gap m x) x l.1.1 l.1.2) l.1.2
  (mirrorZ (gap m x) x k l.1.2 l.2.1)

def mirrorG := gauss (gap m x) (bias x k)

def dBias : ℂ :=
  (x * l.1.2) • k.1 + (x ^ 2 / 2) • (ih k * l.2.1 - 2 * omega l * k.1)

def dGauss (F : ℝ) (b : ℂ) (D : ℝ) (v : ℂ) : M2 :=
  (-D * F⁻¹ / 2) • gauss F b +
    ampl F • mat v 0 (v * conj b + b * conj v - D) (conj v)

def mirrorDG :=
  dGauss (gap m x) (bias x k) (-m * l.1.2) (dBias x l k)

breg cd_lin [ℝ, ℝ, KH] : lin := by intros; unfold lin KP.modelAt; ap_reg
breg cd_linC [ℝ, ℝ, KH] : linC := by intros; unfold linC; ap_reg
breg cd_linW [ℝ, ℝ, KH] : linW := by intros; unfold linW; ap_reg
breg cd_omega [Line] : omega := by intros; unfold omega; ap_reg

breg cd_line [ℝ, Q, Pt] : line if (fun _ u _ => u ≠ 0) := by
  intros; unfold line dlt
  ap_reg [contDiffAt_zForm, contDiffAt_vertForm]
  assumption

breg cd_mirrorG [ℝ, ℝ, KH] : mirrorG if (fun m x _ => 0 < gap m x) := by
  intros; unfold mirrorG; ap_reg; assumption

breg cd_mirrorDG [ℝ, ℝ, Line, KH] : mirrorDG if (fun m x _ _ => 0 < gap m x) := by
  intros; rename_i h; unfold mirrorDG dGauss dBias
  ap_reg <;> first | exact h.ne' | assumption

breg cd_pastA [ℝ, ℝ, Line, KH] : pastA
    if (fun m x _ _ => x ≠ 0 ∧ 0 < gap m x) := by
  intros; rename_i h; unfold pastA mirrorY mirrorZ mirrorO
  ap_reg <;> first | exact h.1 | exact h.2.ne'

breg cd_pastN [ℝ, ℝ, Line, KH] : pastN
    if (fun m x _ _ => x ≠ 0 ∧ 0 < gap m x) := by
  intros; rename_i h; unfold pastN mirrorY mirrorZ
  ap_reg <;> first | exact h.1 | exact h.2.ne'

/-- Off-diagonal extension of mismatch. Give a separate spin
parameter to each gauge slot. On a single-slot axis the dependence
is at most quadratic: now one can test first-order compatibility
using low-degree polynomial identities. -/
def slotMismatch (i j a b k : KH) :=
  let g := mirrorG m x
  let eA := (g i * (pastA m x l k).cj - mirrorDG m x l i) * (g j).adj - laterA m x l k
  let eN := -(g i * (pastN m x l k).cj * (g j).star) - laterN m x l k
  let eW := W.slots (g i).adj (g j).adj (g a).adj (g b).adj
    (W.bar (linW m x k)) - linW m x (-k)
  ((eA, eN), eW)

def mixed (v : Fin 5 → KH) := slotMismatch m x l (v 0) (v 1) (v 2) (v 3) (v 4)

/-- The three model gauge residuals. -/
def mismatch := mixed m x l (fun _ => k)

breg cd_mixed [ℝ, ℝ, Line, Fin 5 → KH] : mixed
    if (fun m x _ _ => x ≠ 0 ∧ 0 < gap m x) := by
  intros; rename_i h; unfold mixed slotMismatch laterA laterN
  ap_reg <;> first | exact h | exact h.1 | exact h.2

breg cd_mismatch [ℝ, ℝ, Line, KH] : mismatch
    if (fun m x _ _ => x ≠ 0 ∧ 0 < gap m x) := by
  intros; unfold mismatch
  ap_reg; assumption

/-! Initial normalization on model data. -/

lemma det_linC : det x (linC m x k) = 1 := by apring

lemma beta_linC : beta x (linC m x k) = bias x k := by
  unfold beta
  rw [det_linC, inv_one]
  apring

lemma lilt_linC (hx : x ≠ 0) :
    lilt x (linC m x k) = gap m x + 5 / 3 * Complex.normSq (bias x k) := by
  rw [lilt, beta_linC]
  apring [mul_inv_cancel₀ hx]

/-! Scaling identities to bring the past model to future units. -/

lemma evalA_scale {r : ℝ} (h : r ≠ 0) (t z w) :
    evalA (linC (m * r⁻¹) (r * x) (r⁻¹ ^ 2 • k)) t z w =
      evalA (linC m x k) (r * t) z w := by
  apring [mul_inv_cancel₀ h]

lemma evalN_scale {r : ℝ} (h : r ≠ 0) (t d z) :
    r • evalN (r * x) (linC (m * r⁻¹) (r * x) (r⁻¹ ^ 2 • k)) t (r * d) z =
      evalN x (linC m x k) (r * t) d z := by
  apring [mul_inv_cancel₀ h, x⁻¹, mul_inv r x]

lemma linW_scale {r : ℝ} (h : r ≠ 0) :
    r⁻¹ ^ 2 • linW (m * r⁻¹) (r * x) (r⁻¹ ^ 2 • k) = linW m x k := by
  apring [mul_inv_cancel₀ h]

end Kernels

/-! ## Reference gauge differential -/

section ReferenceGauge

lemma refB_w (a p) : refB a p = (-3 / 2 * p.ap.w * p.ap.w) • axial a p.q := by
  rw [ap_w]
  unfold refB bias kh spinPair axis
  dsimp only [Prod.smul_fst]
  generalize axial _ _ = z
  apring

lemma deriv_ampl {F} (h : 0 < F) :
    HasDerivAt ampl (-ampl F * F⁻¹ / 2) F := by
  have hs := (Real.sqrt_pos.mpr h).ne'
  have hd := (Real.hasDerivAt_sqrt h.ne').inv hs
  convert! hd using 1
  rw [ampl, Real.sq_sqrt h.le]
  ring

attribute [local irreducible] ampl

lemma deriv_gauss {F : ℝ → ℝ} {b : ℝ → ℂ} {D : ℝ} {v : ℂ} {t}
    (h : HasDerivAt F D t) (k : HasDerivAt b v t) (hp : 0 < F t) :
    HasDerivAt (fun u => gauss (F u) (b u))
      (dGauss (F t) (b t) D v) t := by
  have ha := (deriv_ampl hp).comp t h
  have hc : HasDerivAt (fun u => conj (b u)) (conj v) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ k
  have hr : HasDerivAt (fun u => (F u : ℂ)) D t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ h
  have hm := deriv_mat k (hasDerivAt_const t (1 : ℂ)) ((k.mul hc).sub hr) hc
  convert! ha.smul hm using 1
  apring

namespace Lit

variable {p : Pt} (h : Lit p)
include h

lemma diff_G (a) : DifferentiableAt ℝ (referenceG a) p := by
  apply ContDiffAt.differentiableAt (n := 1) _ one_ne_zero
  ap_reg
  exact ⟨h.red_pos, h.q⟩

attribute [local irreducible] mass axial n dotProduct zForm aForm

lemma d_ref_G (a d) :
    fderiv ℝ (referenceG a) p d =
      mirrorDG (mass p) p.x (line p.x p.q d) (kh a p) := by
  let k (t : ℝ) := t • d + p
  have hz : k 0 = p := by simp [k]
  have dk : HasDerivAt k d 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const d).add_const p)
  have dw : HasDerivAt (fun t => (k t).ap.w) (mass p * dlt p.x d) 0 := by
    have diff : DifferentiableAt ℝ (fun y : Pt => y.ap.w) (k 0) :=
      (diff_ap _).fst.snd
    have hd := diff.hasFDerivAt.comp_hasDerivAt _ dk
    rwa [hz, dw_ap] at hd
  have dF : HasDerivAt (fun t => red (k t)) (-mass p * dlt p.x d) 0 := by
    simp only [red_eq, neg_mul]
    exact dw.const_sub _
  have dB : HasDerivAt (fun t => refB a (k t))
      (dBias p.x (line p.x p.q d) (kh a p)) 0 := by
    have dq : HasDerivAt (fun t => (k t).q) d.q 0 :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Q).hasFDerivAt.comp_hasDerivAt _ dk
    have hn : DifferentiableAt ℝ (axial a) (k 0).q := by
      rw [hz]
      exact (contDiffAt_axial h.q a).differentiableAt one_ne_zero
    have da := hn.hasFDerivAt.comp_hasDerivAt _ dq
    simp only [refB_w]
    convert! (((dw.const_mul (-3 / 2)).mul dw).smul da) using 1
    simp only [Pi.mul_apply, Function.comp_apply, hz]
    rw [dBias, omega_line, ap_w, eq_sub_of_add_eq (d_axial h.q a d.q)]
    apring
  have hp : 0 < red (k 0) := by rw [hz]; exact h.red_pos
  have dg := deriv_gauss dF dB hp
  have ht : Lit (k 0) := by rwa [hz]
  have dg' := (ht.diff_G a).hasFDerivAt.comp_hasDerivAt _ dk
  rw [hz] at dg dg'
  exact dg'.unique dg

end Lit

end ReferenceGauge

/-! ## First-order reference compatibility

For differentiation in the spin parameter, compute separately
in each of the five slots, then add. The sum of single-slot probes
here has **exact even symmetry** (`probes_neg`, by algebra):
indeed each probe has degree ≤2, so this simple test detects the
vanishing of the linear term. We check the symmetry itself, not
needing a polynomial-degree argument in Lean. -/

section

variable {ι E F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sum of probes in individual axes. -/
private def probes (g : (ι → E) → F) (x : E) : F :=
  ∑ i : ι, g (Pi.single i x)

/-- Vanishing diagonal derivative from even symmetry on the sum of probes. -/
private lemma diag_deriv {g : (ι → E) → F} (hg : DifferentiableAt ℝ g 0)
    (h : ∀ x, probes g (-x) = probes g x) (k : E) :
    HasDerivAt (fun t : ℝ => g (fun _ => t • k)) 0 0 := by
  let D := fderiv ℝ g 0
  have hd (x) : HasDerivAt (fun t : ℝ => g (t • x)) (D x) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const x) (by simp)
  have hp (v : E) : HasDerivAt (fun t : ℝ => probes g (t • v)) (D (fun _ => v)) 0 := by
    rw [show (fun _ : ι => v) = ∑ i : ι, Pi.single i v by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, probes, Pi.single_smul]
    exact HasDerivAt.fun_sum fun _ _ => hd _
  have z : D (fun _ => k) = 0 := by
    have a := hp (-k)
    simp only [smul_neg, h] at a
    have e : -D (fun _ => k) = _ := (D.map_neg _).symm.trans (a.unique (hp k))
    have z : (2 : ℝ) • D (fun _ => k) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp e
    exact (smul_eq_zero.mp z).resolve_left (by norm_num)
  rw [← z]
  exact hd _

end

section Vanishing

private lemma recoverM (m) {x} (h : x ≠ 0) : m = (1 / 2 - gap m x) * x⁻¹ := by
  rw [gap, sub_sub_cancel, mul_assoc, mul_inv_cancel₀ h, mul_one]

attribute [local irreducible] gap ampl

variable {m x : ℝ} (l : Line) (k : KH)

private lemma probes_neg (hx : x ≠ 0) (hf : 0 < gap m x) :
    probes (mixed m x l) (-k) = probes (mixed m x l) k := by
  simp [probes, Fin.sum_univ_succ, mixed, Pi.single_apply]
  apring [mul_inv_cancel₀ hx, mul_inv_cancel₀ hf.ne', ampl_id hf, recoverM m hx]

/-- Compatibility of all three gauge formulas for linear Kerr,
through first order in spin. -/
lemma first_mismatch (hx : x ≠ 0) (hf : 0 < gap m x) :
    mismatch m x l 0 = 0 ∧ HasDerivAt (fun t : ℝ => mismatch m x l (t • k)) 0 0 :=
  ⟨by
    unfold mismatch mixed
    apring [mul_inv_cancel₀ hx, mul_inv_cancel₀ hf.ne', ampl_id hf, recoverM m hx],
   diag_deriv (g := mixed m x l)
     (ContDiffAt.differentiableAt (by ap_reg; exact ⟨hx, hf⟩) one_ne_zero)
     (fun z => probes_neg l z hx hf) k⟩

end Vanishing

/-! ## Reference gauge: exact formula and quadratic error -/

section Residual
open SmoothBranching

def modelState (a : V 3) (p : Pt) := lin (mass p) p.x (kh a p)
def modelConn (a : V 3) (p : Pt) := (modelState a p).conn
def modelCode (a : V 3) (p : Pt) := code p.x p.q (modelState a p)

lemma modelForms (a p) :
    (modelCode a p).1 = encode p.x p.q (modelConn a p) := rfl

lemma modelW (a p) : (modelCode a p).2 = linW (mass p) p.x (kh a p) := rfl

lemma det_model (a p) : det p.x (modelConn a p) = 1 := det_linC ..

lemma adapted_model {p : Pt} (hu : p.q ≠ 0) (a) :
    Adapted p.x p.q (modelCode a p).1 := adapted_encode _ hu _

section

attribute [local irreducible] axial n dotProduct

lemma axis_smul (t : ℝ) (a u) : axis (t • a) u = t • axis a u := by
  unfold axis
  rw [KP.axial_smul, smul_dotProduct]
  apring

lemma kh_neg (a p) : kh (-a) p = -kh a p := by
  rw [← neg_one_smul ℝ a, kh, spinPair, axis_smul, neg_one_smul, smul_neg]
  rfl

lemma axis_rot (a t) {u} (hu : u ≠ 0) :
    axis a (rotLift a t u) = axis a u := by
  unfold axis
  rw [axial_rotLift a t hu, n_rotLift, Kerr.axis_dot_rot]

end

/-- Future model. -/
lemma minusConn (a p) :
    modelConn (-a) p = linC (mass p) p.x (-(kh a p)) := by rw [← kh_neg]; rfl

/-- Pulled past model. -/
def reflected (a : V 3) : CodeField :=
  transport (modelCode a) (reference a) (referenceG a)

/-- Gauge formula errors on models. -/
def residual (a : V 3) : CodeField := reflected a - modelCode (-a)

namespace Lit

variable {p : Pt} (h : Lit p)
include h

lemma ref_kh (a) :
    kh a (reference a p) = (refR p)⁻¹ ^ 2 • kh a p := by
  unfold kh spinPair
  rw [ref_q, axis_rot _ _ h.q, h.mass_ref, mul_pow, smul_smul, mul_comm]

lemma ref_conn (a) :
    modelConn a (reference a p) =
      linC (mass p * (refR p)⁻¹) (refR p * p.x) ((refR p)⁻¹ ^ 2 • kh a p) := by
  rw [← h.mass_ref a, ← ref_x a, ← h.ref_kh]; rfl

omit h in
lemma future_A (a d) :
    (modelCode (-a) p).1.1 d = laterA (mass p) p.x (line p.x p.q d) (kh a p) := by
  rw [modelForms, encode_A, minusConn, laterA, omega_line]
  rfl

lemma future_N (a d) :
    (modelCode (-a) p).1.2 d = laterN (mass p) p.x (line p.x p.q d) (kh a p) := by
  rw [modelForms, encode_N h.x.ne', minusConn]
  rfl

lemma past_A (a d) :
    (modelCode a (reference a p)).1.1 (fderiv ℝ (reference a) p d) =
      pastA (mass p) p.x (line p.x p.q d) (kh a p) := by
  rw [modelForms, encode_A, h.ref_conn, evalA_scale _ _ _ h.r.ne', h.d_ref_t, h.d_ref_z,
    h.d_ref_o, pastA, omega_line]
  rfl

lemma past_N (a d) :
    refR p • (modelCode a (reference a p)).1.2 (fderiv ℝ (reference a) p d) =
      pastN (mass p) p.x (line p.x p.q d) (kh a p) := by
  rw [modelForms, encode_N (h.ref_valid a).x, ← dlt, h.d_ref_delta, h.ref_conn, ref_x,
    evalN_scale _ _ _ h.r.ne', h.d_ref_t, h.d_ref_z]
  rfl

lemma past_W (a) :
    (refR p)⁻¹ ^ 2 • (modelCode a (reference a p)).2 =
      linW (mass p) p.x (kh a p) := by
  rw [modelW, h.mass_ref, ref_x, h.ref_kh, linW_scale _ _ _ h.r.ne']

lemma residual_at (a d) :
    (((residual a p).1.1 d, (residual a p).1.2 d), (residual a p).2) =
      mismatch (mass p) p.x (line p.x p.q d) (kh a p) := by
  change (((reflected a p).1.1 d - (modelCode (-a) p).1.1 d,
    (reflected a p).1.2 d - (modelCode (-a) p).1.2 d),
    (reflected a p).2 - (modelCode (-a) p).2) = _
  rw [future_A, h.future_N, modelW, kh_neg, reflected,
    transport_A, transport_N, transport_W, h.ratio_ref,
    ← actN_smul, ← actW_smul, h.past_A, h.d_ref_G, h.past_N, h.past_W]
  rfl

/-! Matching the initial gauge prescription. -/

lemma ref_red (a) : red (reference a p) = red p := by
  rw [red, red, h.mass_ref, ref_x, gap, mul_assoc, inv_mul_cancel_left₀ h.r.ne']
  rfl

lemma ref_bias (a) : refB a (reference a p) = refB a p := by
  rw [refB, ref_x, h.ref_kh, bias, Prod.smul_fst, smul_smul]
  have e : (refR p * p.x) ^ 2 / 2 * (refR p)⁻¹ ^ 2 = p.x ^ 2 / 2 := by
    have hr := h.r.ne'
    field_simp
  rw [e]; rfl

lemma ref_beta (a) :
    beta (reference a p).x (modelConn a (reference a p)) = refB a p := by
  rw [← h.ref_bias]
  exact beta_linC ..

lemma ref_boost (a) :
    boost (red p) (reference a p).x (modelConn a (reference a p)) =
      red p + (5 / 3 * (1 - (red p)⁻¹)) * Complex.normSq (refB a p) := by
  have he : lilt (reference a p).x (modelConn a (reference a p)) =
      red (reference a p) + 5 / 3 * Complex.normSq (refB a (reference a p)) :=
    lilt_linC _ _ _ (h.ref_valid a).x
  rw [boost, he, h.ref_bias, h.ref_red, add_mul, mul_inv_cancel₀ h.red_pos.ne']
  ring

end Lit

end Residual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
