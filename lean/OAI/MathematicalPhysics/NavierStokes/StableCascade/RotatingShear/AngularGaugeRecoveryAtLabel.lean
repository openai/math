module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.AngleAPI
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.DualScan
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.VariationWithRelabeling
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# CF: angular gauge recovery at a label (Paper IV)

Follow the deformation gradient A and its corrected variation D at a
fixed label. We have tangent symmetry and unimodularity. The angular
signal sees the induced variation of the Gram matrix. The goal
`RotatingShear.angle` is recovery of the deformation gradient variation up to
infinitesimal similarities and clock changes (in a weak seminorm).

Divide out the clock ambiguity by pinning (approximately) a component
of the Gram variation to zero. This amounts to subtracting a total
derivative after trimming the angular signal in time. Then invert on
the pinned slice by `Scan.invert`. Read off the drift from the scalar
channel and the spatial strain from the Gram channel. Recover spin up
to a constant by tangent symmetry.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.RotatingShear.Angle

open AsymptoticField MaterialKernel Set Matrix Filter
open Real (exp)
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Following one label

Fixed-label path for CF angle inversion. The corrected, relabeled
variation obeys the tangent conditions to

* unimodularity of the deformation gradient,
* symmetry of the spatial velocity gradient.

We also package some time derivative bounds.
-/

section Smooth
variable {X : Type} {X₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Global regularity plus quantitative first derivative control on a window. -/
structure Smooth (W : Window) (f : 𝓡 → X) (m : ℝ) : Prop where
  reg : Regular f
  norm : ∀ t ∈ W.span, ‖f t‖ ≤ m
  deriv : ∀ t ∈ W.span, ‖dt f t‖ ≤ m

namespace Smooth
variable {W : Window} {m n : ℝ} {f g : 𝓡 → X}

theorem mono (h : Smooth W f m) (l : m ≤ n) : Smooth W f n :=
  ⟨h.reg, fun t ht => (h.norm t ht).trans l, fun t ht => (h.deriv t ht).trans l⟩

theorem cdat (h : Smooth W f m) (t) : HasRegularDerivAlongAt t 1 f (dt f t) :=
  h.reg.atPoint.cdat 1

theorem const {x : X} (h : ‖x‖ ≤ m) : Smooth W (fun _ => x) m :=
  ⟨.const x, fun _ _ => h, fun _ _ => by
    rw [dt, dirDerivWithin_const, norm_zero]; exact (norm_nonneg x).trans h⟩

theorem add [ModelVectorSpace X X₀] [IsUltrametricDist X] (h : Smooth W f m) (k : Smooth W g m) :
    Smooth W (fun t => f t + g t) m where
  reg := h.reg.add k.reg
  norm t ht := um_add (h.norm t ht) (k.norm t ht)
  deriv t ht := by
    rw [dt, ((h.cdat t).add (k.cdat t)).eqn]
    exact um_add (h.deriv t ht) (k.deriv t ht)

variable {A B : 𝓡 → AsymptoticMatrix3}

theorem transpose (h : Smooth W A m) : Smooth W (fun t => (A t)ᵀ) m where
  reg := h.reg.transpose
  norm t ht := (norm_transpose _).trans_le (h.norm t ht)
  deriv t ht := by rw [dt, (h.cdat t).transpose.eqn, norm_transpose]; exact h.deriv t ht

theorem entry (h : Smooth W A m) (i j) : Smooth W (fun t => A t i j) m where
  reg := h.reg.entry i j
  norm t ht := (Matrix.norm_entry_le_entrywise_sup_norm _).trans (h.norm t ht)
  deriv t ht := by
    rw [dt, ((h.cdat t).entry i j).eqn]
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (h.deriv t ht)

theorem mat (h : Smooth W A m) (k : Smooth W B n) :
    Smooth W (fun t => A t * B t) (m * n) where
  reg := h.reg.matMul k.reg
  norm t ht := norm_matMul_le_of_le (h.norm t ht) (k.norm t ht)
  deriv t ht := by
    rw [dt, ((h.cdat t).matMul (k.cdat t)).eqn]
    exact um_add (norm_matMul_le_of_le (h.deriv t ht) (k.norm t ht))
      (norm_matMul_le_of_le (h.norm t ht) (k.deriv t ht))

end Smooth
end Smooth

/-- The experiment at one label. -/
structure Label where
  a : Aperture
  m : Motion
  W : Window
  r : 𝓡 → 𝓡
  v : AsymptoticVector3 → AsymptoticVector3
  h : AsymptoticVector3 → 𝓡
  x : AsymptoticVector3
  c : 𝓡
  hc : Controls a m
  hw : WindowHyp a m W r
  hs : NullSignal a m v h
  hx : x ∈ a.core
  scan : ScanHyp a m W c

namespace Label
variable (L : Label) {t : 𝓡}

/-- Deformation gradient at this label. -/
def A (t) := L.m.A t L.x

def B := dt L.A

/-- Variation of A with relabeling and scale correction. -/
def D (t) := L.m.D L.v t L.x

def scale : 𝓡 := (jacobianWithin univ L.v L.x).trace / 3

def fee (t) := L.h L.x + L.m.clock t

theorem budget : 1 < exp L.W.ω ∧ exp L.W.ω ≤ exp L.a.d ∧
    exp (10^9 * L.a.d) ≤ exp L.W.δ := by
  refine ⟨Real.one_lt_exp_iff.mpr L.W.ω_pos, ?_, Real.exp_le_exp.mpr L.hw.gain⟩
  rw [L.hw.omega]
  trop [lin% L.a.ω_le, lin% L.a.β_le, lin% L.a.ω_pos]

theorem v_reg : RegularAt L.v L.x :=
  L.hs.reg_v.regAt (L.a.isOpen_core.mem_nhds L.hx)

theorem domain : L.x ∈ L.a.domain := L.a.core_subset_domain L.hx

theorem h_norm : ‖L.h L.x‖ ≤ exp L.a.d := (L.hs.jet_h _ L.hx).norm

theorem fee_regular : Regular L.fee := (RegularOn.const _).add L.hc.regular_clock

theorem fee_norm (ht : t ∈ L.W.span) : ‖L.fee t‖ ≤ exp L.a.d :=
  um_add L.h_norm ((L.hc.clock t (L.hw.span ht)).trans (by trop [L.budget]))

theorem scale_norm : ‖L.scale‖ ≤ exp L.a.d := by
  unfold scale
  trop [L.hs.low _ L.hx, Lin.trace.bound (jacobianWithin univ L.v L.x)]

theorem det (ht : t ∈ L.m.I) : (L.A t).det = 1 := L.hc.det t ht _ L.domain

theorem nz (ht : t ∈ L.m.I) : (L.A t).det ≠ 0 := (L.det ht).symm ▸ one_ne_zero

theorem unit (ht : t ∈ L.W.span) : IsUnit (L.A t).det :=
  isUnit_iff_ne_zero.mpr (L.nz (L.hw.span ht))

theorem band_A : Band L.W L.A (exp L.a.d) := L.hw.band_A _ L.hx

theorem band_B : Band L.W L.B (exp L.a.d) := L.hw.band_A' _ L.hx

theorem smooth_A : Smooth L.W L.A (exp L.a.d) :=
  ⟨L.hc.A_regular.after (.prod .id (.const L.x)), L.band_A.norm, L.band_B.norm⟩

theorem sym (ht : t ∈ L.W.span) : ((L.A t)ᵀ * L.B t).IsSymm :=
  L.hw.symm _ L.hx t ht

theorem tr_D (ht : t ∈ L.W.span) : (L.D t * (L.A t)⁻¹).trace = 0 :=
  L.hc.D_traceless L.v_reg (L.hw.span ht) L.domain

theorem tr_B (ht : t ∈ L.W.span) : (L.B t * (L.A t)⁻¹).trace = 0 :=
  trace_dirDerivWithin_of_det (col_uniqueDiffOn_Icc L.hc.time) (L.hw.span ht)
    L.smooth_A.reg.atPoint.diff (fun _ => L.det) _

/-! ### Tangent symmetry -/

/-- Variation of A tangent to the condition: Aᵀ B symmetric. -/
structure Tangent (F : 𝓡 → AsymptoticMatrix3) : Prop where
  smooth : Smooth L.W F (exp (2 * L.a.d))
  sym : ∀ t ∈ L.W.span, ((F t)ᵀ * L.B t + (L.A t)ᵀ * dt F t).IsSymm

theorem Tangent.add {L : Label} {F G} (h : L.Tangent F) (k : L.Tangent G) :
    L.Tangent (fun t => F t + G t) where
  smooth := h.smooth.add k.smooth
  sym t ht := by
    rw [dt, ((h.smooth.cdat t).add (k.smooth.cdat t)).eqn, transpose_add, Matrix.add_mul,
      Matrix.mul_add, add_add_add_comm]
    exact (h.sym t ht).add (k.sym t ht)

theorem tangent_Y : L.Tangent (fun t => L.m.dA t L.x) where
  smooth := Smooth.mono
    ⟨L.hc.dA_regular.after (.prod .id (.const L.x)), L.hw.var _ L.hx, L.hw.var' _ L.hx⟩
    (by trop [L.budget])
  sym := L.hw.tangent _ L.hx

theorem tangent_basis {C : AsymptoticMatrix3} (h : ‖C‖ ≤ exp L.a.d) :
    L.Tangent (fun t => L.A t * C) where
  smooth := (L.smooth_A.mat (.const h)).mono (by trop [])
  sym t ht := by
    rw [dt, ((L.smooth_A.cdat t).matMul (.const C)).eqn, Matrix.mul_zero, add_zero]
    change (_ + _ * (L.B t * C)).IsSymm
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L.A t)ᵀ]
    simpa only [transpose_mul _ C, (L.sym ht).eq] using
      isSymm_transpose_add_self ((L.A t)ᵀ * L.B t * C)

theorem tangent_spatial (u : AsymptoticVector3) (hu : ‖u‖ ≤ exp L.a.d) :
    L.Tangent (fun t => dirDerivWithin univ u (L.m.A t) L.x) := by
  have swap t : dt (fun t => dirDerivWithin univ u (L.m.A t) L.x) t =
    dirDerivWithin univ u (A' L.m t) L.x :=
    (L.hc.A_regular.atPoint (x := (t, L.x))).dirDerivWithin_swap 1 u
  have b : exp L.a.d * ‖u‖ ≤ exp (2 * L.a.d) := by trop [hu]
  constructor
  · constructor
    · exact (L.hc.A_regular.sliceCds_right_open isOpen_univ [u]).after (.prod .id (.const L.x))
    · exact fun t ht => (L.hw.dir _ L.hx t ht u).trans b
    · intro t ht; rw [swap]; exact (L.hw.dir' _ L.hx t ht u).trans b
  intro t ht
  rw [swap]
  have r := L.hc.A_regular.atPoint (x := (t, L.x))
  have a : RegularAt (L.m.A t) L.x := r.holdLeft
  have a' : RegularAt (A' L.m t) L.x := (r.reg_cds_left [1]).holdLeft
  have diff := (a.cdat u).transpose.matMul (a'.cdat u)
  exact diff.isSymm <|
    eventually_of_mem (L.a.isOpen_core.mem_nhds L.hx) (fun y hy => L.hw.symm y hy t ht)

theorem tangent_D : L.Tangent L.D := by
  unfold D
  rw [funext (fun t => L.hc.D_formula L.v_reg t)]
  have x := L.tangent_spatial (L.v L.x) ((L.hs.jet_v _ L.hx).norm)
  have b : ‖jacobianWithin univ L.v L.x - L.scale • 1‖ ≤ exp L.a.d := by
    trop [L.hs.low _ L.hx, L.scale_norm]
  exact (L.tangent_Y.add x).add (L.tangent_basis b)

theorem smooth_D : Smooth L.W L.D (exp (2 * L.a.d)) :=
  L.tangent_D.smooth

end Label

/-!
## Choosing a clock
The metric variation is defined modulo motion along the Gram path,
provided we also change a scalar charge by a total derivative. Choose
a clock drift to kill (up to tiny error) the 12-entry in the reduced
frame. To keep its derivative under control, replace the divisor by
its band approximation.
-/

def dgram (A D : AsymptoticMatrix3) := Dᵀ * A + Aᵀ * D

theorem sym_dgram (A D) : (dgram A D).IsSymm := by
  simpa only [transpose_mul, transpose_transpose, dgram] using isSymm_add_transpose_self (Dᵀ * A)

theorem pull_pair (T A B : AsymptoticMatrix3) : Tᵀ * (Aᵀ * B) * T = (A * T)ᵀ * (B * T) := by
  simp only [transpose_mul, Matrix.mul_assoc]

theorem dgram_pull {A : AsymptoticMatrix3} (D : AsymptoticMatrix3) (h : IsUnit A.det) :
    A⁻¹ᵀ * dgram A D * A⁻¹ = (D * A⁻¹)ᵀ + D * A⁻¹ := by
  rw [dgram, Matrix.mul_add, Matrix.add_mul, pull_pair, pull_pair, mul_nonsing_inv _ h,
    Matrix.mul_one, transpose_one, Matrix.one_mul]

theorem trace_dgram {A D : AsymptoticMatrix3} (h : IsUnit A.det) (hz : (D * A⁻¹).trace = 0) :
    ((gram A)⁻¹ * dgram A D).trace = 0 := by
  rw [gram, Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc, trace_mul_comm,
    dgram_pull D h, trace_add, trace_transpose, hz, add_zero]

theorem reduce_sub (s P Q) : reduced s (P - Q) = reduced s P - reduced s Q := by
  simp only [reduced, Matrix.mul_sub, Matrix.sub_mul]

theorem reduce_smul (s P) (a : 𝓡) : reduced s (a • P) = a • reduced s P := by
  simp only [reduced, Matrix.mul_smul, Matrix.smul_mul]

theorem sym_pull {P : AsymptoticMatrix3} (h : P.IsSymm)
    (A : AsymptoticMatrix3) : (Aᵀ * P * A).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, h, transpose_transpose, Matrix.mul_assoc]

namespace Label
variable (L : Label) {t : 𝓡}

def s := L.W.s L.c
def G (t) := gram (L.A t)
def P (t) := reduced (L.s t) (L.G t)
def dG (t) := dgram (L.A t) (L.D t)
/-- Rate of change of G. -/
def R (t) := dgram (L.A t) (L.B t)
/-- Reduced metric variation. -/
def Q (t) := reduced (L.s t) (L.dG t)
/-- Reduced metric velocity. -/
def S (t) := reduced (L.s t) (L.R t)

/-! ### Bounds on the reduced matrices -/

theorem band_s : Band L.W L.s (exp L.W.ω) :=
  (((Band.const L.W.Ω).mul Slow.id.band).add (.const L.c)).mono
    (by trop [L.W.norm_Ω, L.scan.offset])

theorem band_shear : Band L.W (fun t => shear (L.s t)) (exp L.W.ω) :=
  shear_band L.band_s L.budget.1.le

theorem band_minus : Band L.W (fun t => shear (-L.s t)) (exp L.W.ω) :=
  shear_band L.band_s.neg L.budget.1.le

theorem smooth_minus : Smooth L.W (fun t => shear (-L.s t)) (exp L.W.ω) where
  reg := shear_regular.after ((((RegularOn.const L.W.Ω).mul .id).add (.const L.c)).neg)
  norm := L.band_minus.norm
  deriv t _ := by
    have h : HasRegularDerivAlongAt t 1 (fun t => -L.s t) (-L.W.Ω) := by
      simpa only [zero_mul, mul_one, zero_add, add_zero] using!
        (((HasRegularDerivAlongAt.const L.W.Ω).mul
          (HasRegularDerivAlongAt.id (x := t) (v := 1))).add (.const L.c)).neg
    rw [funext (fun t => shear_line (-L.s t)), dt,
      ((HasRegularDerivAlongAt.const 1).add (h.smul (.const _))).eqn,
      smul_zero, add_zero, zero_add]
    trop [L.W.norm_Ω, norm_delta]

theorem smooth_dG : Smooth L.W L.dG (exp (3 * L.a.d)) :=
  ((L.smooth_D.transpose.mat L.smooth_A).mono (by trop [])).add
    ((L.smooth_A.transpose.mat L.smooth_D).mono (by trop []))

theorem band_R : Band L.W L.R (exp (2 * L.a.d)) :=
  ((L.band_B.transpose.matMul L.band_A).add (L.band_A.transpose.matMul L.band_B)).mono
    (by trop [])

theorem smooth_Q : Smooth L.W L.Q (exp (5 * L.a.d)) :=
  ((L.smooth_minus.transpose.mat L.smooth_dG).mat L.smooth_minus).mono (by trop [L.budget])

theorem band_S : Band L.W L.S (exp (4 * L.a.d)) :=
  ((L.band_minus.transpose.matMul L.band_R).matMul L.band_minus).mono (by trop [L.budget])

theorem pivot (ht : t ∈ L.W.span) : exp L.W.ω ≤ ‖L.S t 0 1‖ := by
  have h : (L.B t)ᵀ * L.A t = (L.A t)ᵀ * L.B t := by
    simpa only [Matrix.IsSymm, transpose_mul, transpose_transpose] using L.sym ht
  rw [S, R, dgram, h, ← two_smul 𝓡, reduce_smul, Matrix.smul_apply, norm_smul]
  refine le_trans ?_ (show ‖reduced (L.s t) ((L.A t)ᵀ * L.B t) 0 1‖ ≤ _ by trop [])
  exact L.scan.rate _ L.hx _ ht

/-! ### Drift -/

/-- Admissible infinitesimal clock correction: fixes the 12-entry to first order,
up to tiny error. -/
structure Drift (θ : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn θ L.W.span
  ni_dt : NearlyInternalOn (dt θ) L.W.span
  reg : ∀ t ∈ L.W.span, RegularAt θ t
  norm : ∀ t ∈ L.W.span, ‖θ t‖ ≤ exp (100 * L.a.d)
  norm_dt : ∀ t ∈ L.W.span, ‖dt θ t‖ ≤ exp (100 * L.a.d)
  error : ∀ t ∈ L.W.span, ‖L.Q t 0 1 - θ t * L.S t 0 1‖ ≤ exp (-L.W.δ + 200 * L.a.d)

theorem drift : ∃ θ, L.Drift θ := by
  obtain ⟨g, hg, gBand, dBand, e⟩ := (L.band_S.entry 0 1).approx
  let q t := L.Q t 0 1
  have hq : Smooth L.W q _ := L.smooth_Q.entry 0 1
  have lower t (ht : t ∈ L.W.span) : exp L.W.ω ≤ ‖g t‖ := by
    refine (L.pivot ht).trans_eq (um_eq_of_near ?_).symm
    rw [norm_sub_rev]
    trop [L.budget, L.pivot ht, e t ht]
  have nz t (ht : t ∈ L.W.span) : g t ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (lower _ ht))
  have hd t ht := (hq.cdat t).div (hg.atPoint.cdat 1) (nz t ht)
  have b t (ht : t ∈ L.W.span) : ‖q t / g t‖ ≤ exp (100 * L.a.d) := by
    trop [L.budget, hq.norm t ht, lower t ht]
  have ni := hq.reg.ni.onSet (S := L.W.span)
  refine ⟨_, ni.div gBand.ni nz, ?_, fun t ht => (hd t ht).reg, b, ?_, ?_⟩
  · have di := (dt_regular hq.reg).ni.onSet (S := L.W.span)
    exact (((di.mul gBand.ni).sub (ni.mul dBand.ni)).div (gBand.ni.pow 2)
      (fun t ht => pow_ne_zero 2 (nz t ht))).congr (fun t ht => (hd t ht).eqn)
  · intro t ht
    rw [dt, (hd t ht).eqn]
    trop [gBand.norm t ht, dBand.norm t ht, hq.norm t ht, hq.deriv t ht, lower t ht, L.budget]
  · intro t ht
    have step : q t - q t / g t * L.S t 0 1 = -(q t / g t * (L.S t 0 1 - g t)) := by
      rw [mul_sub, div_mul_cancel₀ _ (nz _ ht), neg_sub]
    rw [step]
    trop [b t ht, e t ht, L.budget]

/-! ### Unclocked variation -/

def obs (t : 𝓡) : Ivar := (L.dG t, L.fee t)

/-- Variation less the clock drift. -/
def unclock (θ : 𝓡 → 𝓡) (t : 𝓡) : Ivar :=
  (L.dG t - θ t • L.R t, L.fee t - dt θ t)

/-- Unclocked variation, in the reduced frame. -/
def H (θ : 𝓡 → 𝓡) (t : 𝓡) : Ivar :=
  (L.Q t - θ t • L.S t, L.fee t - dt θ t)

variable (θ : 𝓡 → 𝓡)

theorem H_red (t) : (L.H θ t).1 = reduced (L.s t) (L.unclock θ t).1 := by
  simp only [H, unclock, Q, S, reduce_sub, reduce_smul]

theorem sym_H (t) : (L.H θ t).1.IsSymm := by
  rw [L.H_red]
  exact sym_pull ((sym_dgram ..).sub ((sym_dgram ..).smul _)) _

theorem tr_H (ht : t ∈ L.W.span) : ((L.P t)⁻¹ * (L.H θ t).1).trace = 0 := by
  simp only [L.H_red, P, trace_reduced, unclock, G, dG, R]
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    trace_dgram (L.unit ht) (L.tr_D ht), trace_dgram (L.unit ht) (L.tr_B ht), smul_zero, sub_zero]

theorem obs_regular : Regular L.obs := L.smooth_dG.reg.prod L.fee_regular

namespace Drift
variable {L θ}

theorem ni_unclock (d : L.Drift θ) : NearlyInternalOn (L.unclock θ) L.W.span :=
  (L.smooth_dG.reg.ni.onSet.sub (d.ni.smul L.band_R.ni)).prod
    (L.fee_regular.ni.onSet.sub d.ni_dt)

theorem ni_H (d : L.Drift θ) : NearlyInternalOn (L.H θ) L.W.span :=
  (L.smooth_Q.reg.ni.onSet.sub (d.ni.smul L.band_S.ni)).prod d.ni_unclock.snd

theorem norm_H (d : L.Drift θ) (ht : t ∈ L.W.span) :
    ‖L.H θ t‖ ≤ exp (200 * L.a.d) := by
  rw [H, Prod.norm_mk]
  trop [L.smooth_Q.norm t ht, L.band_S.norm t ht, L.fee_norm ht,
    d.norm t ht, d.norm_dt t ht, L.budget]

end Drift
end Label

/-!
## From angular observation to shear scan

Trim the signal integral to the window, then subtract an infinitesimal
time change by integration by parts. In both steps the error terms are
invisible to angular observation, by separation at the edges. Write the
result in shear coordinates to apply dual scan inversion.
-/

/-! ### Linearized signal -/

theorem K_formula (A : AsymptoticMatrix3) (u : AsymptoticVector3) : K₀ A u =
    (3 * density 2 (quad (gram A) u)) • vecMulVec u u -
    density 1 (quad (gram A) u) • (gram A)⁻¹ := by
  rw [quad_gram, gram, Matrix.mul_inv_rev, ← transpose_nonsing_inv]
  simp only [K₀, density, div_eq_mul_inv, one_mul, inv_pow]
  rfl

theorem K_M (A : AsymptoticMatrix3) (u : AsymptoticVector3) : K₀ A u = M (gram A) u (0, 1) := by
  have h : quad 0 u = 0 := by rw [quad, zero_mulVec, dotProduct_zero]
  simp only [K_formula, M, vd, one_mul, h, zero_mul, add_zero, Matrix.mul_zero, smul_zero]

theorem K_cd {A : AsymptoticMatrix3} (h : A.det ≠ 0)
    {u : AsymptoticVector3} (hu : u ≠ 0) (D : AsymptoticMatrix3) :
    HasRegularDerivAlongAt A D (fun A => K₀ A u) (M (gram A) u (dgram A D, 0)) := by
  have g : HasRegularDerivAlongAt A D gram (dgram A D) :=
    HasRegularDerivAlongAt.id.transpose.matMul HasRegularDerivAlongAt.id
  have q : HasRegularDerivAlongAt A D (fun A => quad (gram A) u) (quad (dgram A D) u) := by
    simpa only [zero_dotProduct, zero_add, mulVec_zero, add_zero] using!
      (HasRegularDerivAlongAt.const u).dot (g.mulVec (.const u))
  have b j : HasRegularDerivAlongAt A D (fun A => density j (quad (gram A) u))
      (vd j (gram A) u (dgram A D, 0)) := by
    simp only [vd, zero_mul, zero_add]
    rw [← (density_deriv j (quad_gram_pos h hu)).deriv, ← smul_eq_mul, ← dirDerivWithin_as_smul_deriv]
    exact q.after _ ((density_reg j).regAt (Ioi_mem_nhds (quad_gram_pos h hu)))
  have k := (((HasRegularDerivAlongAt.const 3).mul (b 2)).smul (.const (vecMulVec u u))).sub
    ((b 1).smul (g.matInv (Pos.gram h).det))
  rw [zero_mul, zero_add, smul_zero, add_zero, smul_neg, ← sub_eq_add_neg,
    sub_sub_eq_add_sub, add_sub_right_comm] at k
  rw [funext (fun A => K_formula A u)]
  exact k

namespace Label
variable (L : Label) {t u : 𝓡}

/-! ### Edge separation -/

theorem lag (u t) : L.s u - L.s t = L.W.Ω * (u - t) := by
  simp only [s, Window.s, mul_sub, add_sub_add_right_eq_sub]

theorem P_eq (t) : L.P t = gram (L.A t * shear (-L.s t)) := reduced_gram ..

theorem near : Near L.W L.P where
  band := L.scan.metric _ L.hx
  form t ht := ⟨_, L.P_eq t, by rw [det_mul, L.det (L.hw.span ht), shear_det, one_mul]⟩

theorem norm_mulVec (ht : t ∈ L.W.span) (z : AsymptoticVector3) :
    ‖L.A t *ᵥ z‖ = ‖shear (L.s t) *ᵥ z‖ := by
  rw [← L.near.isometry ht (L.P_eq t) (shear _ *ᵥ z), mulVec_mulVec,
    Matrix.mul_assoc, shear_cancel, Matrix.mul_one]

theorem edge (hu : u ∈ L.W.core) (ht : t ∈ L.m.I) (hn : t ∉ L.W.core) (H : Ivar) :
    ModPoly (fun q => M (L.G t) (ray (L.s u) q) H) 0 := by
  apply invisible H (L.nz ht)
  by_cases h : t ∈ L.W.span
  · have gap : exp (-9/10 * L.W.ω) ≤ ‖u - t‖ := Window.core_gap hu hn
    rw [L.norm_mulVec h, L.norm_mulVec h, shear_ray,
      shear_asymptoticUnitVec, AsymptoticField.norm_asymptoticUnitVec, L.lag]
    exact lt_of_lt_of_le (by trop [gap, L.W.norm_Ω, L.budget]) (ray_norm ..)
  · have hh : ‖L.A t *ᵥ asymptoticUnitVec 2‖ ≤ exp (-L.W.ω / 10) * ‖L.A t *ᵥ ray (L.s u) 0‖ :=
      L.scan.avoid _ L.hx _ hu _ ⟨ht, h⟩
    have hpos := mt (Matrix.eq_zero_of_mulVec_eq_zero (L.nz ht)) (ray_ne (L.s u) 0)
    trop [hh, norm_pos_iff.mpr hpos, L.budget]

theorem I_eq : uIcc L.m.t₀ L.m.t₁ = L.m.I := uIcc_of_le L.hc.time.le

theorem outer (ht : t ∈ uIcc L.m.t₀ L.W.a ∪ uIcc L.W.b L.m.t₁) :
    t ∈ L.m.I ∧ t ∉ L.W.core := by
  have a := L.hw.span L.W.left_mem
  have b := L.hw.span L.W.right_mem
  rw [uIcc_of_le a.1, uIcc_of_le b.2] at ht
  simp only [L.W.core_iff]
  rcases ht with h | h
  · exact ⟨⟨h.1, h.2.trans a.2⟩, fun p => h.2.not_gt (sub_pos.mp p.1.1)⟩
  · exact ⟨⟨b.1.trans h.1, h.2⟩, fun p => h.1.not_gt (sub_pos.mp p.2.1)⟩

/-! ### Trimming -/

/-- Measurement in Gram coordinates at one instant. -/
def read (b q : 𝓡) (J : 𝓡 → Ivar) (t : 𝓡) :=
  M (L.G t) (ray b q) (J t)

theorem signal_eq (b q) :
    intervalIntegral L.m.t₀ L.m.t₁ (L.read b q L.obs) =
      L.m.signal L.v L.h L.x (ray b q) := by
  refine intervalIntegral_congr ?_
  rw [L.I_eq]
  intro t ht
  rw [read]
  change _ = dK₀ (L.A t) (L.D t) _ + L.fee t • K₀ (L.A t) _
  rw [dK₀, (K_cd (L.nz ht) (ray_ne b q) _).eqn, K_M, ← M_smul, ← M_add]
  have e : (dgram (L.A t) (L.D t), (0 : 𝓡)) + L.fee t • (0, 1) = L.obs t := by
    apply Prod.ext <;> simp [obs, dG]
  rw [e]
  rfl

theorem regular_G : Regular L.G := L.smooth_A.reg.transpose.matMul L.smooth_A.reg

theorem pos_G (ht : t ∈ L.m.I) : Pos (L.G t) := Pos.gram (L.nz ht)

theorem trim (hu : u ∈ L.W.core) :
    ModPoly (fun q => intervalIntegral L.W.a L.W.b (L.read (L.s u) q L.obs)) (exp (-L.W.δ)) := by
  refine ModPoly.trim (F := fun t q => L.read (L.s u) q L.obs t) ?_
    (L.I_eq.symm ▸ L.hw.span L.W.left_mem) (L.I_eq.symm ▸ L.hw.span L.W.right_mem) ?_ ?_
  · rw [L.I_eq]
    exact ni_M (L.regular_G.ni.after (.fst .id)) (fun _ h => L.pos_G h.1)
      (.const _) (.snd .id) (L.obs_regular.ni.after (.fst .id))
  · exact fun _ h => L.edge hu (L.outer h).1 (L.outer h).2 _
  · rw [funext (L.signal_eq _)]
    obtain ⟨_, p⟩ := L.hs.signal
    have k : ‖L.s u‖ ≤ exp L.a.ω := L.hw.omega ▸ L.band_s.norm _ (L.W.core_sub hu)
    exact (ModPoly.of_approx (p _ L.hx _ k)).mono (by trop [lin% L.hw.cost])

/-! ### Subtract a total derivative -/

theorem ni_read (b q) {J} (h : NearlyInternalOn J L.W.span) :
    NearlyInternalOn (L.read b q J) L.W.span :=
  ni_M L.regular_G.ni.onSet (fun _ ht => L.pos_G (L.hw.span ht))
    (.const _) (.const _) h

def edgeTerm (θ : 𝓡 → 𝓡) (b q t) :=
  L.read b q (fun t => θ t • (0, 1)) t

namespace Drift
variable {L} {θ : 𝓡 → 𝓡}

theorem parts (d : L.Drift θ) (b q) :
    intervalIntegral L.W.a L.W.b (L.read b q L.obs) -
      intervalIntegral L.W.a L.W.b (L.read b q (L.unclock θ)) =
      L.edgeTerm θ b q L.W.b - L.edgeTerm θ b q L.W.a := by
  rw [← intervalIntegral_sub (L.ni_read b q L.obs_regular.ni.onSet) (L.ni_read b q d.ni_unclock)]
  refine intervalIntegral_eq_sub (F := L.edgeTerm θ b q) (L.ni_read b q (d.ni.smul (.const _))) ?_
  intro t ht
  -- Differentiate θ·K along A.
  have edge : L.edgeTerm θ b q = fun t => θ t • K₀ (L.A t) (ray b q) := by
    funext t
    rw [K_M, ← M_smul]
    rfl
  have k : HasRegularDerivAlongAt t 1 (fun t => K₀ (L.A t) (ray b q))
      (M (L.G t) (ray b q) (L.R t, 0)) :=
    (K_cd (L.nz (L.hw.span ht)) (ray_ne b q) (L.B t)).comp (L.smooth_A.cdat t)
  have e : L.obs t = dt θ t • (0, 1) + θ t • (L.R t, 0) + L.unclock θ t := by
    apply Prod.ext <;> simp [obs, unclock]
  rw [edge, read, read, e, M_add, add_sub_cancel_right, M_add, M_smul, M_smul, G, ← K_M]
  exact (((d.reg t ht).cdat 1).smul k).hasDerivAt.hasDerivWithinAt

theorem read_small (d : L.Drift θ) (hu : u ∈ L.W.core) :
    ModPoly (fun q => intervalIntegral L.W.a L.W.b (L.read (L.s u) q (L.unclock θ)))
      (exp (-L.W.δ)) := by
  have e {t} (ht : t ∈ L.W.span) (hn : t ∉ L.W.core) :
      ModPoly (fun q => L.edgeTerm θ (L.s u) q t) 0 :=
    L.edge hu (L.hw.span ht) hn _
  have err := (e L.W.right_mem L.W.core_right).sub (e L.W.left_mem L.W.core_left)
  refine (((L.trim hu).sub err).mono (by trop [])).congr (fun q _ => ?_)
  beta_reduce
  rw [← d.parts, sub_sub_cancel]

/-! ### Inversion -/

theorem scan (d : L.Drift θ) :
    Scan L.W L.P (L.H θ) (exp (-L.W.δ + 200 * L.a.d)) where
  near := L.near
  ni := d.ni_H
  sym t _ := L.sym_H θ t
  trace _ := L.tr_H θ
  xy t ht := d.error t ht
  point t ht := by trop [d.norm_H ht]
  signal u hu := by
    have cost := L.band_shear.norm _ (L.W.core_sub hu)
    refine (((d.read_small hu).lin (boost_lin (L.s u))).mono (by trop [cost, L.budget])).congr
      (fun q _ => ?_)
    refine Eq.trans ?_ ((boost_lin (L.s u)).intervalIntegral_map (L.ni_read _ _ d.ni_unclock))
    refine intervalIntegral_congr (fun t _ => ?_)
    have h : L.H θ t = (reduced (L.s t) (L.unclock θ t).1, (L.unclock θ t).2) :=
      Prod.ext (L.H_red θ t) rfl
    rw [← L.lag, h, P, profile_reduced]
    rfl

theorem weak_H (d : L.Drift θ) :
    Weak L.W (L.H θ) (exp (-L.W.δ + 300 * L.a.d)) :=
  d.scan.invert.mono (by trop [L.budget])

end Drift

/-!
## Gauge recovery at a label

Complete angular inversion (Paper IV CF). Weak smallness for the
unclocked variation implies that the drift is the known clock plus
an affine one, weakly. Then the symmetric part of the spatial gradient
variation is known modulo these clocks. Recover the skew part up to
a constant via tangent symmetry.
-/

/-! ### Affine clock -/

def baseClock (t) := L.r t + L.h L.x * t
def κ (β t) := L.baseClock t + β

theorem base_regular : Regular L.baseClock :=
  L.hw.regular_r.add ((RegularOn.const _).mul .id)

theorem base_norm (ht : t ∈ L.W.span) : ‖L.baseClock t‖ ≤ exp L.a.d := by
  rw [baseClock]
  trop [L.hw.r_bound t ht, L.h_norm, L.W.norm_mem ht]

theorem base_deriv (ht : t ∈ L.W.span) : HasRegularDerivAlongAt t 1 L.baseClock (L.fee t) := by
  have hr : HasRegularDerivAlongAt t 1 L.r (L.m.clock t) := ⟨L.hw.regular_r.atPoint, L.hw.clock t ht⟩
  rw [fee, add_comm]
  simpa only [zero_mul, mul_one, zero_add] using! hr.add
    ((HasRegularDerivAlongAt.const (L.h L.x)).mul .id)

/-- Metric variation recovered up to the known clock and an affine clock (β the offset). -/
structure Timing (β : 𝓡) : Prop where
  size : ‖β‖ ≤ exp (100 * L.a.d)
  metric : Weak L.W (fun t => L.dG t - L.κ β t • L.R t) (exp (-L.W.δ + 400 * L.a.d))

theorem timing : ∃ β, L.Timing β := by
  obtain ⟨θ, d⟩ := L.drift
  obtain ⟨φ, p, m⟩ := L.W.mass
  let f t := θ t - L.baseClock t
  let β := L.W.pair φ f
  have hf : Weak L.W f (exp (100 * L.a.d)) :=
    .of_bound (d.ni.sub L.base_regular.ni.onSet)
      (fun t ht => um_sub (d.norm t ht) ((L.base_norm ht).trans (by trop [L.budget])))
  have w := d.weak_H
  have hd : L.W.HasDt f (fun t => -(L.H θ t).2) := by
    intro t ht
    change HasDerivWithinAt f (-(L.fee t - dt θ t)) _ t
    rw [neg_sub]
    exact (((d.reg t ht).cdat 1).sub (L.base_deriv ht)).hasDerivAt.hasDerivWithinAt
  have centered := w.snd.neg.center hf.ni hd p m
  have clock := centered.smul L.band_R
  have shape := (L.band_shear.transpose.matMul_weak w.fst).matMul L.band_shear
  refine ⟨β, hf.test p.test, ((shape.add clock).mono (by trop [L.budget])).congr ?_⟩
  intro t _
  simp only [L.H_red, unreduce, unclock]
  change L.dG t - (L.baseClock t + β) • L.R t =
    L.dG t - θ t • L.R t + (θ t - L.baseClock t - β) • L.R t
  rw [sub_sub, sub_smul, ← add_sub_assoc, sub_add_cancel]

/-! ### Skew propagation -/

/-- Spatial velocity gradient. -/
def C (t) := L.B t * (L.A t)⁻¹

/-- Corrected variation per unit spatial displacement. -/
def X (t) := L.D t * (L.A t)⁻¹

/-- Twice the symmetric error. -/
def strain (β t) :=
  ((L.X t)ᵀ + L.X t) - L.κ β t • (L.C t + L.C t)

/-- Twice the skew part. -/
def spin (t) :=
  L.X t - (L.X t)ᵀ

theorem band_inv : Band L.W (fun t => (L.A t)⁻¹) (exp (2 * L.a.d)) :=
  (L.band_A.inv_matrix (fun _ h => L.det (L.hw.span h))).mono (by trop [])

theorem band_C : Band L.W L.C (exp (3 * L.a.d)) :=
  (L.band_B.matMul L.band_inv).mono (by trop [])

theorem weak_spin : Weak L.W L.spin (exp (4 * L.a.d)) := by
  have d := Weak.of_bound (L.smooth_D.reg.ni.onSet (S := L.W.span)) L.smooth_D.norm
  have x := d.matMul L.band_inv
  exact (x.sub x.transpose).mono (by trop [])

theorem sym_C (ht : t ∈ L.W.span) : (L.C t).IsSymm := by
  have h := sym_pull (L.sym ht) (L.A t)⁻¹
  rwa [pull_pair, mul_nonsing_inv _ (L.unit ht), transpose_one, Matrix.one_mul] at h

theorem sym_prod (ht : t ∈ L.W.span) :
    ((L.X t)ᵀ * L.C t + dt L.D t * (L.A t)⁻¹).IsSymm := by
  have h := sym_pull (L.tangent_D.sym _ ht) (L.A t)⁻¹
  rwa [Matrix.mul_add, Matrix.add_mul, pull_pair, pull_pair,
    mul_nonsing_inv _ (L.unit ht), transpose_one, Matrix.one_mul] at h

theorem X_cd (ht : t ∈ L.W.span) :
    HasRegularDerivAlongAt t 1 L.X (dt L.D t * (L.A t)⁻¹ - L.X t * L.C t) := by
  have i := (L.smooth_A.cdat t).matInv (L.nz (L.hw.span ht))
  have h := (L.smooth_D.cdat t).matMul i
  rw [Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc (L.A t)⁻¹, ← Matrix.mul_assoc] at h
  exact h

theorem skew_comm {X C Z : AsymptoticMatrix3} (h : C.IsSymm) (k : (Xᵀ * C + Z).IsSymm) :
    Z - X * C - (Z - X * C)ᵀ = C * (Xᵀ + X) - (Xᵀ + X) * C := by
  rw [Matrix.IsSymm, transpose_add, transpose_mul, transpose_transpose, h] at k
  have e : Zᵀ = Xᵀ * C + Z - C * X := eq_sub_of_add_eq' k
  rw [transpose_sub, transpose_mul, h, e, Matrix.mul_add, Matrix.add_mul]
  abel

theorem spin_deriv (β) :
    L.W.HasDt L.spin (fun t => L.C t * L.strain β t - L.strain β t * L.C t) := by
  intro t ht
  refine HasDerivAt.hasDerivWithinAt (HasRegularDerivAlongAt.hasDerivAt ?_)
  beta_reduce
  rw [strain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add _ (L.C t), Matrix.add_mul (L.C t), sub_sub_sub_cancel_right,
    ← skew_comm (L.sym_C ht) (L.sym_prod ht)]
  exact (L.X_cd ht).sub (L.X_cd ht).transpose

namespace Timing
variable {L} {β : 𝓡}

theorem strain_weak (e : L.Timing β) :
    Weak L.W (L.strain β) (exp (-L.W.δ + 500 * L.a.d)) := by
  have i := L.band_inv
  refine (((i.transpose.matMul_weak e.metric).matMul i).mono (by trop [L.budget])).congr ?_
  intro t ht
  simp only [dG, R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    dgram_pull _ (L.unit ht)]
  change _ = _ - _ • ((L.C t)ᵀ + L.C t)
  rw [L.sym_C ht]
  rfl

theorem spin_weak (e : L.Timing β)
    {φ} (p : Bump L.W φ 1) (m : intervalIntegral L.W.a L.W.b φ = 1) :
    Weak L.W (fun t => L.spin t - L.W.pair φ L.spin) (exp (-L.W.δ + 600 * L.a.d)) :=
  (((L.band_C.matMul_weak e.strain_weak).sub (e.strain_weak.matMul L.band_C)).center
    L.weak_spin.ni (L.spin_deriv β) p m).mono (by trop [L.budget])

end Timing

/-! ### Build generator -/

/-- Recovered infinitesimal rotation, by testing on a bump φ. -/
def J (φ : 𝓡 → 𝓡) : AsymptoticMatrix3 :=
  (2⁻¹ : 𝓡) • L.W.pair φ L.spin

theorem norm_J {φ} (p : Bump L.W φ 1) :
    ‖L.J φ‖ ≤ exp (4 * L.a.d) := by
  rw [J]
  trop [L.weak_spin.test p.test]

theorem skew_J {φ} (p : Bump L.W φ 1) : (L.J φ)ᵀ = -L.J φ := by
  rw [J, transpose_smul, ← smul_neg]
  have ht := Lin.transpose.pair_map p.ni L.weak_spin.ni
  have n := (Lin.smul_left (-1)).pair_map p.ni L.weak_spin.ni
  rw [← ht, ← neg_one_smul 𝓡 (L.W.pair _ _), ← n]
  simp only [spin, transpose_sub, transpose_transpose, neg_one_smul, neg_sub]

def encode (a : 𝓡) (X : AsymptoticMatrix3) (h β : 𝓡) : Generator :=
  ![a, X 2 1, X 0 2, X 1 0, h, β]

theorem encode_mat (a h β : 𝓡) {X : AsymptoticMatrix3} (s : Xᵀ = -X) :
    (encode a X h β).mat = a • 1 + X := by
  have sk (i j) : -X j i = X i j :=
    congrArg (fun M : AsymptoticMatrix3 => M j i) s.symm
  have z (i) : X i i = 0 := neg_eq_self.mp (sk i i)
  rw [Matrix.eta_fin_three (a • 1 + X)]
  simp [Generator.mat, encode, z, sk]

theorem encode_norm {a h β : 𝓡} {X : AsymptoticMatrix3} {m : ℝ}
    (ha : ‖a‖ ≤ m) (hx : ‖X‖ ≤ m) (hh : ‖h‖ ≤ m) (hb : ‖β‖ ≤ m) :
    ‖encode a X h β‖ ≤ m := by
  have e (i j) : ‖X i j‖ ≤ m := (Matrix.norm_entry_le_entrywise_sup_norm X).trans hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ha)).mpr (fun i => ?_)
  fin_cases i
  · exact ha
  · exact e 2 1
  · exact e 0 2
  · exact e 1 0
  · exact hh
  · exact hb

theorem assemble (β φ t) :
    (2⁻¹ : 𝓡) • (L.strain β t + (L.spin t - L.W.pair φ L.spin)) =
      L.X t - L.J φ - L.κ β t • L.C t := by
  rw [strain, spin, J]
  module

theorem recover :
    ∃ g : Generator, ‖g‖ ≤ exp (10^6 * L.a.d) ∧
      Weak L.W (fun t => jacobianWithin univ (L.m.Z L.v t) L.x - g.mat * L.A t -
        (L.r t + g.age t) • L.B t) (exp (-L.W.δ + 10^6 * L.a.d)) := by
  obtain ⟨β, e⟩ := L.timing
  obtain ⟨φ, p, m⟩ := L.W.mass
  let g := encode L.scale (L.J φ) (L.h L.x) β
  have mat : g.mat = L.scale • 1 + L.J φ := encode_mat _ _ _ (L.skew_J p)
  have age (t) : L.r t + g.age t = L.κ β t := (add_assoc _ _ _).symm
  refine ⟨g, encode_norm (L.scale_norm.trans (by trop [L.budget]))
    ((L.norm_J p).trans (by trop [L.budget])) (L.h_norm.trans (by trop [L.budget]))
    (e.size.trans (by trop [L.budget])), ?_⟩
  have w := (e.strain_weak.add (e.spin_weak p m)).lin (Lin.smul_left (2⁻¹ : 𝓡))
  refine ((w.matMul L.band_A).mono (by trop [L.budget])).congr ?_
  intro t ht
  beta_reduce
  rw [L.assemble, mat, age, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
    X, C, nonsing_inv_mul_cancel_right _ _ (L.unit ht),
    nonsing_inv_mul_cancel_right _ _ (L.unit ht),
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← sub_sub]
  rfl

end Label
end StableCascade.RotatingShear.Angle

namespace StableCascade.RotatingShear

open AsymptoticField MaterialKernel Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-- Read the angular signal at one aperture point. -/
public theorem angle [Scale] {a : Aperture} {m : Motion} {W : Window} {r : 𝓡 → 𝓡}
    {v : AsymptoticVector3 → AsymptoticVector3} {h : AsymptoticVector3 → 𝓡}
    (hc : Controls a m) (hw : WindowHyp a m W r) (hs : NullSignal a m v h)
    {x : AsymptoticVector3} (hx : x ∈ a.core) :
    ∃ g : Generator, ‖g‖ ≤ exp (10^6 * a.d) ∧
      Weak W (fun t => jacobianWithin univ (m.Z v t) x - g.mat * m.A t x -
        (r t + g.age t) • A' m t x) (exp (-W.δ + 10^6 * a.d)) := by
  obtain ⟨c, p⟩ := hw.scan
  exact Angle.Label.recover ⟨_, _, _, _, _, _, _, c, hc, hw, hs, hx, p⟩

end StableCascade.RotatingShear

end

end OAI.MathematicalPhysics.NavierStokes
