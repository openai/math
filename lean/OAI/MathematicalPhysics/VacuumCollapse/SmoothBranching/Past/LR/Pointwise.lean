module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.LegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Null
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Gauge improvement and wave sources

We implement the pointwise algebra used under a bootstrap assumption on
wave gradients. It is all tame (`Tiers`) -- conormal estimates, through
a lower order and then with a loss through top order.

* `Inputs`: hypotheses imposed at all points
* `Boot`: pointwise bootstrap data (for both tiers), before longitudinal
  improvement
* `Boot.star`, `Boot.grad_long`: gauge on the pure jet, and longitudinal
  gradient bound
* `Boot.coeff`: coefficient estimates needed for energy after longitudinal
  improvement
* `Boot.residual`: null structure up to the peak term
* `Boot.grad_potential`, `Boot.projected`: tools for finer post-bootstrap bounds
* `Full`: full pointwise hypotheses including longitudinal improvement
  and second wave family
* `Full.source`: wave bound before commutation, through top order
  (also for the second family)
* `Full.response_wave`, `Full.response_hardy`: commuted estimates

The key step of using the longitudinal gradient estimate (low orders)
to get the longitudinal improvement itself is **not** pointwise; this
radial integration is done separately later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter Topology Ultra PDE _root_.Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

attribute [local irreducible] Matrix.det
sb_fix_matrix

open Null Weights

local notation "M" => Mat 4 4

namespace Setup

variable (s : Setup)

/-- Conformal principal matrix for the energy argument. -/
def principal (p : V 4) := s.c p • s.A p

def perturb (p : V 4) := s.principal p - eta 4

/-- Pure jet polarization. -/
def T (p : V 4) : M := -pd 0 s.h p

def leading (p : V 4) := pureDir (η p) (s.T p)

/-- Error in single-direction approximation to dh. -/
def E (p : V 4) := grad s.h p - s.leading p

def star (p : V 4) : V 4 := gaugeDir (s.A p) (η p) (s.T p)

def ATA (p : V 4) : M := s.A p * s.T p * s.A p

/-- Interior point with regularity and equation hypotheses. An open condition. -/
structure Zone (N : ℕ) (p : V 4) : Prop extends Regular s N p where
  inside : Inside p
  factor : ContDiffAt ℝ 1 s.c p
  pos : 0 < s.c p

namespace Zone

variable {s} {p : V 4} {N : ℕ}
variable (h : s.Zone N p)
include h

lemma eventually : ∀ᶠ q in 𝓝 p, s.Zone N q := by
  have hne (k : ℕ) : (k : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := by simp
  filter_upwards [h.metric.eventually (hne _), h.reference.eventually (hne _),
    h.vacuum.eventually_nhds, h.inside.eventually, h.factor.eventually (by decide),
    h.factor.continuousAt.eventually (lt_mem_nhds h.pos)]
  exact fun _ a b c d e f => ⟨⟨a, b, c⟩, d, e, f⟩

lemma lower {k : ℕ} (hk : k ≤ N) : s.Zone k p := by
  have hle : (↑(k + 2) : WithTop ℕ∞) ≤ ↑(N + 2) := by exact_mod_cast Nat.add_le_add_right hk 2
  exact ⟨⟨h.metric.of_le hle, h.reference.of_le hle, h.vacuum⟩, h.inside, h.factor, h.pos⟩

lemma sol : Coord.IsMetricAt 2 s.g p := (h.lower (Nat.zero_le _)).metric
lemma ref : Coord.IsMetricAt 2 s.g₀ p := (h.lower (Nat.zero_le _)).reference

lemma cd_h : ContDiffAt ℝ ↑(N + 2 : ℕ) s.h p :=
  h.metric.contDiffAt.sub h.reference.contDiffAt

lemma cd_A : ContDiffAt ℝ ↑(N + 2 : ℕ) s.A p :=
  h.metric.contDiffAt.matrix_inv h.metric.det_ne

lemma cd_A₀ : ContDiffAt ℝ ↑(N + 2 : ℕ) s.A₀ p :=
  h.reference.contDiffAt.matrix_inv h.reference.det_ne

lemma cd_B : ContDiffAt ℝ ↑(N + 2 : ℕ) s.B p := h.cd_A.sub h.cd_A₀

lemma cd_long : ContDiffAt ℝ ↑(N + 2 : ℕ) s.long p :=
  h.cd_B.bil h.inside.cd_η h.inside.cd_η

lemma cd_principal : ContDiffAt ℝ 1 s.principal p :=
  h.factor.smul (h.cd_A.of_le (by exact_mod_cast (show 1 ≤ N + 2 by omega)))

lemma cd_h2 : ContDiffAt ℝ 2 s.h p := h.sol.contDiffAt.sub h.ref.contDiffAt

lemma diff_g : DifferentiableAt ℝ s.g p := h.sol.contDiffAt.differentiableAt (by decide)
lemma diff_g₀ : DifferentiableAt ℝ s.g₀ p := h.ref.contDiffAt.differentiableAt (by decide)
lemma diff_h : DifferentiableAt ℝ s.h p := h.diff_g.sub h.diff_g₀
lemma diff_A : DifferentiableAt ℝ s.A p := h.diff_g.matrix_inv h.metric.det_ne
lemma diff_A₀ : DifferentiableAt ℝ s.A₀ p := h.diff_g₀.matrix_inv h.reference.det_ne
lemma diff_B : DifferentiableAt ℝ s.B p := h.diff_A.sub h.diff_A₀
lemma diff_c : DifferentiableAt ℝ s.c p := h.factor.differentiableAt one_ne_zero

lemma symm_h : (s.h p).IsSymm := h.metric.isSymm.sub h.reference.isSymm
lemma symm_A : (s.A p).IsSymm := h.metric.isSymm.inv
lemma symm_A₀ : (s.A₀ p).IsSymm := h.reference.isSymm.inv
lemma symm_principal : (s.principal p).IsSymm := h.symm_A.smul _
lemma symm_T : (s.T p).IsSymm :=
  (pd_symm (h.eventually.mono fun _ hi => hi.symm_h) 0).neg

lemma grad_h : grad s.h p = grad s.g p - grad s.g₀ p :=
  funext fun _ => pd_sub h.diff_g h.diff_g₀

lemma pd_h (i : Fin 4) : pd i s.h p = pd i s.g p - pd i s.g₀ p :=
  pd_sub h.diff_g h.diff_g₀

lemma pd_A (i : Fin 4) : pd i s.A p = -(s.A p * pd i s.g p * s.A p) :=
  pd_matrix_inv h.diff_g h.metric.det_ne
lemma pd_A₀ (i : Fin 4) : pd i s.A₀ p = -(s.A₀ p * pd i s.g₀ p * s.A₀ p) :=
  pd_matrix_inv h.diff_g₀ h.reference.det_ne

lemma pd_B (i : Fin 4) : pd i s.B p = pd i s.A p - pd i s.A₀ p :=
  pd_sub h.diff_A h.diff_A₀

lemma star_eq : s.star p = gaugeB (s.A p) (s.leading p) :=
  (gauge_pure h.symm_A h.symm_T _).symm

lemma bilin_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : M →L[ℝ] (Fin 4 → M) →L[ℝ] F) :
    b (s.A p) (grad s.g p) - b (s.A₀ p) (grad s.g₀ p) =
      b (s.A p) (grad s.h p) + b (s.B p) (grad s.g₀ p) := by
  rw [h.grad_h, map_sub, B, map_sub, _root_.sub_apply]
  abel

end Zone

lemma inv_diff {a b : M} (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    a⁻¹ - b⁻¹ = -(a⁻¹ * (a - b) * b⁻¹) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),
    Matrix.mul_one, neg_sub]

lemma Zone.B_eq {s} {p : V 4} {N : ℕ} (h : Zone s N p) :
    s.B p = -(s.A p * s.h p * s.A₀ p) :=
  inv_diff h.metric.det_ne h.reference.det_ne

end Setup

variable {z : Params} {p : Hy (V 4)}

section
variable (s : Hy Setup) (x : Scale z p) (w : Tiers p)

/-- Tame bounds for inputs at a point. -/
structure Inputs : Prop where
  zone : Ev (s.Zone w.top p)
  gap : O x w rGap s.gap
  gradGap : O x w rGradGap (grad s.gap)
  dev₀ : O x w rτ (dev s.g₀)
  dg₀ : O x w (rτ / rt) (grad s.g₀)
  ddg₀ : O x w (rτ / rt ^ 2) (grad (grad s.g₀))
  factor : O x w rτ (fun q => s.c q - 1)
  dc : O x w (rτ / rt) (grad s.c)
  two : O x w rV (fun q => bil (s.conformalBackground q) (η q) (η q))
  one : O x w (slack * rroot) (fun q => s.conformalBackground q *ᵥ η q)
  defect : O x w rDefect s.defect
  lam : O x w (rτ / rt ^ 2) (fun _ => s.lam)

/-- Bounds coming from pointwise bootstrap and loss assumptions
(and low-order radial integration for the value bound), in addition
to those from inputs. -/
structure Boot : Prop extends Inputs s x w where
  val : O x w rU s.h
  dh : O x w rP (grad s.h)
  good (i : Fin 3) : O x w rR (X i s.h)

end

variable {s : Hy Setup} {x : Scale z p} {w : Tiers p}

namespace O

lemma zone_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : Rate} {f g : Hy (V 4 → F)} (hf : O x w r f) {N : ℕ} (h : Ev (s.Zone N p))
    (he : ∀ [UIdx] (q : V 4), s.Zone N q → g q = f q) : O x w r g :=
  hf.congr <| h.mono fun hi => hi.eventually.mono fun q => he q

lemma inv_metric {g : Hy (V 4 → M)} (hd : O x w rτ (dev g)) :
    O x w 1 (fun q => (g q)⁻¹) :=
  (hd.addBack (by decide)).comp (hd.near (by decide))
    (contDiffAt_matrix_inv (lorentz_eta 4).det_ne)

lemma pureDir {r : Rate} {T : Hy (V 4 → M)} (h : O x w r T) :
    O x w (1 * r) (fun q => pureDir (η q) (T q)) :=
  .pi fun i => (eta.apply i).smul h

lemma E {r : Rate} (h : ∀ i, O x w r (X i s.h)) : O x w r s.E := by
  apply pi
  intro i
  cases i using Fin.cases with
  | zero =>
    exact zero.congr_all fun q => by
      simp [Setup.E, Setup.leading, Setup.T, Null.pureDir, η, grad]
  | succ i =>
    exact (h i).congr_all fun q => by
      simp [Setup.E, Setup.leading, Setup.T, Null.pureDir, η, grad, X]

end O

namespace Inputs

variable (h : Inputs s x w)
include h

lemma reg_h : Reg (w.top + 2) s.h p :=
  h.zone.mono fun hi => hi.cd_h

lemma symm_A : Ev (∀ᶠ q in 𝓝 p, (s.A q).IsSymm) :=
  h.zone.mono fun hi => hi.eventually.mono fun _ hj => hj.symm_A

lemma c : O x w 1 s.c := h.factor.addBack (by decide)

lemma cinv : O x w 1 (fun q => (s.c q)⁻¹) :=
  h.c.comp (h.factor.near (by decide)) (contDiffAt_id.inv one_ne_zero)

lemma A₀ : O x w 1 s.A₀ := h.dev₀.inv_metric

lemma b₀ : O x w rτ s.b₀ :=
  ((h.A₀.matmul h.dev₀).matmul (.std (eta 4))).neg.zone_congr h.zone fun q hq => by
    have hh := Setup.inv_diff hq.reference.det_ne (lorentz_eta 4).det_ne
    rw [inv_eta] at hh
    exact hh

lemma pd_g₀ (i : Fin 4) : O x w (rτ / rt) (pd i s.g₀) := h.dg₀.apply i
lemma pd_A₀ (i : Fin 4) : O x w (rτ / rt) (pd i s.A₀) :=
  ((h.A₀.matmul (h.pd_g₀ i)).matmul h.A₀).neg.zone_congr h.zone fun _ hq => hq.pd_A₀ _

lemma long_b₀ : O x w rV (fun q => bil (s.b₀ q) (η q) (η q)) :=
  (h.cinv.mul (h.two.add (h.factor.mul .theta))).zone_congr h.zone fun q hq => by
    rw [Setup.b₀, Setup.conformalBackground, sub_bil, sub_bil, smul_bil, bil_eta]
    apply (eq_inv_mul_iff_mul_eq₀ hq.pos.ne').mpr
    rarith

end Inputs

/-- The sharper of R and (in Leg) the field-over-time bound. -/
def rThin : Rate := ⟨rR.wide, (rU / rt).leg⟩

attribute [local irreducible] O Scale.r

namespace Boot

variable (h : Boot s x w)
include h

lemma dev : O x w rτ (dev s.g) :=
  ((h.val.mono (by decide)).add h.dev₀).congr_all fun _ =>
    (sub_add_sub_cancel _ _ _).symm

lemma A : O x w 1 s.A := h.dev.inv_metric

lemma B : O x w rU s.B :=
  ((h.A.matmul h.val).matmul h.A₀).neg.zone_congr h.zone fun _ hq => hq.B_eq

lemma b : O x w rτ s.b :=
  ((h.B.mono (by decide)).add h.b₀).congr_all fun _ =>
    (sub_add_sub_cancel _ _ _).symm

lemma norm_pre : O x w rPre (fun q => bil (s.A q) (η q) (η q)) :=
  (((h.B.bil .eta .eta).mono (by decide)).add
    ((h.long_b₀.mono (by decide)).sub (O.theta.mono (by decide)))).congr_all fun _ => by
      rw [Setup.B, Setup.b₀, sub_bil, sub_bil, bil_eta]
      rarith

/-! ### Gauge improvement -/

lemma pd_h (i : Fin 4) : O x w rP (pd i s.h) := h.dh.apply i
lemma T : O x w rP s.T := (h.pd_h 0).neg
lemma leading : O x w rP s.leading := h.T.pureDir
lemma ATA : O x w rP s.ATA := ((h.A.matmul h.T).matmul h.A :)

lemma E : O x w rR s.E := .E h.good

lemma gauge_dh : O x w rThin (fun q => gaugeB (s.A q) (grad s.h q)) :=
  ((h.gap.mono (by decide)).sub
    ((h.B.bilinear gaugeB h.dg₀).mono (by decide))).zone_congr h.zone fun _ hq =>
      eq_sub_of_add_eq (hq.bilin_diff gaugeB).symm

lemma star : O x w rR s.star :=
  ((h.gauge_dh.mono (by decide)).sub (h.A.bilinear gaugeB h.E)).zone_congr h.zone
    fun _ hq => by rw [hq.star_eq, Setup.E, map_sub, sub_sub_cancel]

lemma star_crude : O x w rP s.star :=
  (h.A.bilinear gaugeB h.leading).zone_congr h.zone fun _ hq => hq.star_eq

lemma long_ATA : O x w rR (fun q => bil (s.ATA q) (η q) (η q)) :=
  ((h.A.bil .eta h.star).add
    ((((h.A.matmul h.T).trace.div_const 2).mul h.norm_pre).mono (by decide))).congr_all fun _ => by
      rw [Setup.star, gaugeDir, bil_sub_right, bil_smul_right, sub_add_cancel,
        Setup.ATA, bil, bil, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Approximation of the inverse-difference gradient. -/
lemma pred_B (i : Fin 4) :
    O x w rR (fun q => pd i s.B q + η q i • s.ATA q) := by
  have extra :=
    ((h.B.matmul (h.pd_g₀ i)).matmul h.A).add
      ((h.A₀.matmul (h.pd_g₀ i)).matmul h.B)
  refine (((h.A.matmul (h.E.apply i)).matmul h.A).add
    (extra.mono (by decide))).neg.zone_congr h.zone fun q hq => ?_
  rw [hq.pd_B, hq.pd_A, hq.pd_A₀, Setup.E, Pi.sub_apply, grad, hq.pd_h, Setup.leading, pureDir,
    Setup.ATA, Setup.B]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  abel

lemma long_pd_B (i : Fin 4) :
    O x w rR (fun q => bil (pd i s.B q) (η q) (η q)) :=
  (((h.pred_B i).bil .eta .eta).sub ((O.eta.apply i).mul h.long_ATA)).congr_all fun q => by
    rw [add_bil, smul_bil, add_sub_cancel_right]

lemma grad_long : O x w rR (grad s.long) :=
  .pi fun i =>
    (((h.long_pd_B i).add ((h.B.bil (.pd_η i) .eta).mono (by decide))).add
      ((h.B.bil .eta (.pd_η i)).mono (by decide))).zone_congr h.zone
        fun _ hq => pd_bil hq.diff_B hq.inside.diff_η hq.inside.diff_η

/-- Longitudinal metric gradient (used in Wide). -/
lemma long_pd_h (i : Fin 4) :
    O x w rR (fun q => bil (pd i s.h q) (s.A₀ q *ᵥ η q) (s.A₀ q *ᵥ η q)) := by
  have e := (h.A.matmul (h.E.apply i)).matmul h.A
  have extra :=
    ((h.B.matmul (h.pd_h i)).matmul h.A).add
      ((h.A₀.matmul (h.pd_h i)).matmul h.B)
  have core : O x w rR
      (fun q => s.A₀ q * pd i s.h q * s.A₀ q - η q i • s.ATA q) :=
    (e.sub (extra.mono (by decide))).congr_all fun q => by
      rw [Setup.E, Pi.sub_apply, grad, Setup.leading, pureDir, Setup.ATA, Setup.B]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
  refine ((core.bil .eta .eta).add ((O.eta.apply i).mul h.long_ATA)).zone_congr
    h.zone fun q hq => ?_
  rw [sub_bil, smul_bil, sub_add_cancel, bil, bil, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (dotProduct_comm _ _).trans (bil_comm hq.symm_A₀ _ _)

/-! ### Conformal coefficient bounds -/

lemma perturb : O x w rτ s.perturb :=
  (h.b.add (h.factor.smul h.A)).congr_all fun q => by
    rw [Setup.perturb, Setup.principal, Setup.b, sub_smul, one_smul]
    abel

lemma one_perturb (hm : z.mode = .leg) :
    O x w (slack * rroot) (fun q => s.perturb q *ᵥ η q) :=
  (h.one.add (((h.c.smul h.B).mv .eta).monoMode hm (by decide))).congr_all fun q => by
    rw [Setup.perturb, Setup.principal, Setup.conformalBackground, Setup.B, smul_sub]
    simp only [sub_mulVec]
    abel

lemma pred_principal (i : Fin 4) :
    O x w (rτ / rt)
      (fun q => pd i s.principal q + η q i • (s.c q • s.ATA q)) := by
  have extra := h.c.smul ((h.pd_A₀ i).add ((h.pred_B i).mono (by decide)))
  refine (((h.dc.apply i).smul h.A).add extra).zone_congr h.zone fun q hq => ?_
  unfold Setup.principal
  rw [pd_fun_smul hq.diff_c hq.diff_A, hq.pd_B, grad,
    smul_comm (η q i) (s.c q), ← add_assoc (pd i s.A₀ q), add_sub_cancel,
    smul_add, add_assoc]

lemma pd_principal (i : Fin 4) :
    O x w (rτ / rt / rroot) (pd i s.principal) :=
  (((h.pred_principal i).mono (by decide)).sub
    (((O.eta.apply i).smul (h.c.smul h.ATA)).mono (by decide))).congr_all
      fun _ => (add_sub_cancel_right _ _).symm

lemma long_pd_principal (i : Fin 4) :
    O x w (rτ / rt) (fun q => bil (pd i s.principal q) (η q) (η q)) :=
  (((h.pred_principal i).bil .eta .eta).sub
    (((O.eta.apply i).mul (h.c.mul h.long_ATA)).mono (by decide))).congr_all fun _ => by
      rw [add_bil, smul_bil, smul_bil, add_sub_cancel_right]

lemma div_principal :
    O x w (rτ / rt) (fun q => ∑ i, (pd i s.principal q *ᵥ η q) i) :=
  ((O.sum fun i => ((h.pred_principal i).mv .eta).apply i).sub
    ((h.c.mul h.long_ATA).mono (by decide))).congr_all fun q => by
      rw [← smul_bil, bil, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul,
          add_sub_cancel_right]

/-! ### After longitudinal improvement -/

variable (hl : O x w rV s.long)
include hl

lemma long_b : O x w rV (fun q => bil (s.b q) (η q) (η q)) :=
  (hl.add h.long_b₀).congr_all fun _ => by
    rw [Setup.long, Setup.B, Setup.b, Setup.b₀, ← add_bil, sub_add_sub_cancel]

lemma norm : O x w rθ (fun q => bil (s.A q) (η q) (η q)) :=
  (((h.long_b hl).mono (by decide)).sub .theta).congr_all fun _ => by
    rw [Setup.b, sub_bil, bil_eta, sub_neg_eq_add, add_sub_cancel_right]

lemma long_perturb : O x w rV (fun q => bil (s.perturb q) (η q) (η q)) :=
  (h.two.add (h.c.mul hl)).congr_all fun _ => by
    rw [Setup.long, Setup.perturb, Setup.principal, Setup.conformalBackground, Setup.B,
      sub_bil, smul_bil, sub_bil, smul_bil, sub_bil]
    rarith

end Boot

namespace Setup.Zone

variable {s : Setup} {N : ℕ} {p : V 4} (h : s.Zone N p)
include h

lemma diff_principal : DifferentiableAt ℝ s.principal p :=
  h.cd_principal.differentiableAt one_ne_zero

lemma diff_perturb : DifferentiableAt ℝ s.perturb p :=
  h.diff_principal.sub_const _

lemma scale_perturb : Z 0 s.perturb p = Z 0 s.principal p := by
  unfold perturb
  rw [Z_sub h.diff_principal (differentiableAt_const _), Z_const, sub_zero]

lemma scale_one : Z 0 (fun q => s.perturb q *ᵥ η q) p =
    Z 0 s.principal p *ᵥ η p := by
  have e := Z_bilinear (i := 0) mulVecB h.diff_perturb h.inside.diff_η
  rw [h.scale_perturb, h.inside.scale_η, map_zero, add_zero] at e
  exact e

lemma scale_long : Z 0 (fun q => bil (s.perturb q) (η q) (η q)) p =
    bil (Z 0 s.principal p) (η p) (η p) := by
  have e := Z_bilinear (i := 0) dotProductB h.inside.diff_η
    (h.diff_perturb.matrix_mulVec h.inside.diff_η)
  rw [h.scale_one, h.inside.scale_η, map_zero, _root_.zero_apply, zero_add] at e
  exact e

end Setup.Zone

lemma O.low_match {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Rate} {d : Hy ℝ} {f : Hy (V 4 → F)}
    (hf : O x w a f) (hm : Match x b d) (he : a ≤ b) : J w.lo d f p :=
  hf.low.mono ((x.models a).compare hm he)

theorem Boot.coeff (h : Boot s x w) (hk : 1 ≤ w.lo) (hl : O x w rV s.long) :
    Energy.Coeff z.mode (z.σ (t p)) p s.principal := by
  have js := (h.perturb.low_match x.gain (by decide)).of_le hk
  have jt := ((h.long_perturb hl).low_match (x.gain.mul x.theta) (by decide)).of_le hk
  have jo hm := ((h.one_perturb hm).low_match (x.gain.mul x.root) (by decide)).of_le hk
  have md := x.gain.div x.time
  refine ⟨⟨js.val x.good, jt.real x.good, fun hm => (jo hm).val x.good⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ((js.Z x.good 0).val x.good).congr
      (h.zone.mono fun hi => congrArg _ hi.scale_perturb) (.of_forall fun {_} => rfl)
  · exact ((jt.Z x.good 0).real x.good).congr
      (h.zone.mono fun hi => hi.scale_long) (.of_forall fun {_} => rfl)
  · intro hm
    exact (((jo hm).Z x.good 0).val x.good).congr
      (h.zone.mono fun hi => congrArg _ hi.scale_one) (.of_forall fun {_} => rfl)
  · intro i
    exact (x.root.1.mul (h.pd_principal i).val).trans
      ((x.mul _ _).compare md (by decide))
  · exact fun i => ((h.long_pd_principal i).low_match md (by decide)).real x.good
  · exact (h.div_principal.low_match md (by decide)).real x.good

/-! ### Finer gauge estimate at low orders in Leg

We take advantage of better bounds for the pure-jet error, using a
slightly different potential than the corrected quantity itself:
the background gauge symbol evaluated on a fake gradient.
-/

namespace Setup

def fake (s : Setup) (p : V 4) := pureDir (η p) (s.h p)

def potential (s : Setup) (p : V 4) := gaugeB (s.A₀ p) (s.fake p)

namespace Zone

variable {s : Setup} {N : ℕ} {p : V 4} (h : s.Zone N p)
include h

lemma cd_fake : ContDiffAt ℝ ↑(N + 2 : ℕ) s.fake p :=
  contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp h.inside.cd_η i).smul h.cd_h

lemma diff_fake : DifferentiableAt ℝ s.fake p :=
  h.cd_fake.differentiableAt (by simp)

lemma cd_potential : ContDiffAt ℝ ↑(N + 2 : ℕ) s.potential p :=
  gauge_bilin.contDiffAt_comp h.cd_A₀ h.cd_fake

lemma potential_eq : s.potential p = gaugeDir (s.A₀ p) (η p) (s.h p) :=
  gauge_pure h.symm_A₀ h.symm_h _

lemma pd_fake (i j : Fin 4) :
    pd i s.fake p j =
      pd i η p j • s.h p + η p j • pd i s.h p := by
  rw [← pd_apply h.diff_fake, ← pd_apply h.inside.diff_η]
  exact pd_fun_smul (differentiableAt_pi.mp h.inside.diff_η j) h.diff_h

end Zone

end Setup

/-- Rate for finer longitudinal bound in Leg. -/
def rFine := rσ⁻¹ ^ 42 * rq / rt ^ 2

namespace Boot

variable (h : Boot s x w) (hm : z.mode = .leg)
include h

lemma fake : O x w rU s.fake := h.val.pureDir

lemma fake_diff (hx : ∀ i, O x w (rU / rt) (X i s.h)) (i : Fin 4) :
    O x w (rU / rt) (fun q => pd i s.fake q - η q i • grad s.h q) := by
  have e := O.E hx
  apply O.pi
  intro j
  refine ((((O.pd_η i).apply j).smul h.val).add
    (((O.eta.apply j).smul (e.apply i)).sub
      ((O.eta.apply i).smul (e.apply j)))).zone_congr h.zone fun q hq => ?_
  rw [Pi.sub_apply, Pi.smul_apply, hq.pd_fake]
  simp only [Setup.E, Pi.sub_apply, Setup.leading, pureDir, grad, smul_sub]
  rw [smul_comm (η q i) (η q j)]
  abel

include hm

lemma gauge_bg :
    O x w (slack * rFine / rq) (fun q => gaugeB (s.A₀ q) (grad s.h q)) :=
  ((h.gauge_dh.monoMode hm (by decide)).sub
    ((h.B.bilinear gaugeB h.dh).monoMode hm (by decide))).congr_all fun _ => by
      rw [Setup.B, map_sub, _root_.sub_apply, sub_sub_cancel]

lemma grad_potential (hx : ∀ i, O x w (rU / rt) (X i s.h)) :
    O x w (slack * rFine / rq) (grad s.potential) :=
  .pi fun i =>
    ((((h.pd_A₀ i).bilinear gaugeB h.fake).monoMode hm (by decide)).add
      (((h.A₀.bilinear gaugeB (h.fake_diff hx i)).monoMode hm (by decide)).add
        ((O.eta.apply i).smul (h.gauge_bg hm)))).zone_congr h.zone fun _ hq => by
          rw [map_sub, map_smul, sub_add_cancel]
          exact pd_bilinear gaugeB hq.diff_A₀ hq.diff_fake

lemma corrected (hp : O x w rFine s.potential) :
    O x w rFine s.corrected :=
  (h.A.mv hp).neg.add
    ((((h.B.matmul h.val).trace.div_const 2).smul (h.A.mv .eta)).monoMode hm (by decide))
    |>.zone_congr h.zone fun q hq => by
      rw [hq.potential_eq, gaugeDir, Setup.B, Matrix.sub_mul, trace_sub, sub_div, sub_smul,
        Setup.corrected, hq.B_eq, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_sub, mulVec_smul]
      abel

lemma long_fine (hp : O x w rFine s.potential) (hl : O x w rV s.long) :
    O x w rFine s.long :=
  (O.eta.dot (h.corrected hm hp)).sub
    ((((h.A.matmul h.val).trace.div_const 2).mul (h.norm hl)).monoMode hm (by decide))
    |>.congr_all fun _ => by
      rw [Setup.corrected, Setup.long, bil, bil, dotProduct_add,
        dotProduct_smul, smul_eq_mul, add_sub_cancel_right]

end Boot

/-! ## Wave reduction and residual estimate -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma sub_wave (A B : M) (f : V 4 → F) (p : V 4) :
    wavePrincipal (A - B) f p = wavePrincipal A f p - wavePrincipal B f p := by
  simp only [wavePrincipal, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma smul_wave (a : ℝ) (A : M) (f : V 4 → F) (p : V 4) :
    wavePrincipal (a • A) f p = a • wavePrincipal A f p := by
  simp only [wavePrincipal, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

end

namespace Setup

variable (s : Setup)

def wave (p : V 4) := wavePrincipal (s.A p) s.h p

def quadDiff (p : V 4) :=
  quad (s.A p) (grad s.g p) - quad (s.A₀ p) (grad s.g₀ p)

/-- Potentially exceptional nonlinearity. -/
def peak (p : V 4) :=
  form (s.A p) (s.T p) • vecMulVec (η p) (η p)

def gapGrad (p : V 4) := Ein.symGrad (grad s.gap p)

namespace Zone

variable {s} {N : ℕ} {p : V 4} (h : s.Zone N p)
include h

lemma gapGrad_eq :
    s.gapGrad p = Ein.symGrad (grad (H s.g) p) - Ein.symGrad (grad (H s.g₀) p) := by
  rw [gapGrad, ← Ein.symGrad_linear.map_sub]
  exact congrArg _ (funext fun _ => pd_sub
    ((cd_H (k := 1) h.sol).differentiableAt one_ne_zero)
    ((cd_H (k := 1) h.ref).differentiableAt one_ne_zero))

lemma wave_eq :
    s.wave p = s.quadDiff p +
      (2 : ℝ) • (s.gapGrad p + s.defect p - s.lam • s.h p) -
      wavePrincipal (s.B p) s.g₀ p := by
  rw [wave, B, sub_wave, quadDiff, h.gapGrad_eq, defect]
  unfold Setup.h
  rw [wavePrincipal_sub _ h.sol.contDiffAt h.ref.contDiffAt, A, A₀,
      reduction h.sol, reduction h.ref, h.vacuum.self_of_nhds]
  simp only [smul_sub, smul_add]
  abel

end Zone
end Setup

/-- Subtract a background square and a leading square. The field difference
has rate P, approximated by the leading piece with error R. -/
lemma square_diff {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F →L[ℝ] F →L[ℝ] G)
    (a b c : Hy (V 4 → F))
    (hb : O x w (rτ / rt) b) (hc : O x w rP c)
    (hd : O x w rP (fun q => a q - b q))
    (he : O x w rR (fun q => a q - b q - c q)) :
    O x w rErr (fun q => B (a q) (a q) - B (b q) (b q) - B (c q) (c q)) := by
  refine ((((hb.bilinear B hd).add (hd.bilinear B hb)).mono (by decide)).add
    (((he.bilinear B hd).add (hc.bilinear B he)).mono (by decide))).congr_all fun q => ?_
  simp only [map_sub, _root_.sub_apply]
  abel

namespace Boot

variable (h : Boot s x w)
include h

attribute [local irreducible] pairB polarB quad

lemma quadDiff_leading :
    O x w rErr (fun q => s.quadDiff q - quad (s.A q) (s.leading q)) := by
  unfold Setup.quadDiff
  rw [show quad = _ from funext fun _ => funext fun _ => quad_eq _ _]
  have bg := h.B.bilinear pairB h.dg₀
  refine square_diff polarB
    (fun q => pairB (s.A q) (grad s.g q))
    (fun q => pairB (s.A₀ q) (grad s.g₀ q))
    (fun q => pairB (s.A q) (s.leading q))
    (h.A₀.bilinear pairB h.dg₀)
    (h.A.bilinear pairB h.leading)
    ?_ ?_
  · exact ((h.A.bilinear pairB h.dh).add (bg.mono (by decide))).zone_congr h.zone
      fun _ hq => hq.bilin_diff pairB
  · refine ((h.A.bilinear pairB h.E).add (bg.mono (by decide))).zone_congr h.zone
      fun _ hq => ?_
    rw [hq.bilin_diff pairB, Setup.E, map_sub, add_sub_right_comm]

lemma leading_peak :
    O x w rErr (fun q => quad (s.A q) (s.leading q) - s.peak q) := by
  have e := h.star.outer h.star_crude
  have c := h.norm_pre.smul ((h.T.matmul h.A).matmul h.T)
  have d := (h.A.bil .eta h.star).smul h.T
  refine (((e.neg.mono (by decide)).add (c.mono (by decide))).add
    (d.mono (by decide))).zone_congr h.zone fun q hq => ?_
  rw [Setup.leading, quad_pure hq.symm_A hq.symm_T, Setup.peak, Setup.star]
  abel

lemma wave_ref :
    O x w (rU * (rτ / rt ^ 2)) (fun q => wavePrincipal (s.B q) s.g₀ q) := by
  refine O.sum fun i => O.sum fun j => (h.B.entry i j).smul ?_
  refine ((h.ddg₀.apply i).apply j).zone_congr h.zone fun q hq => ?_
  exact pd_apply
    ((hq.ref.contDiffAt.grad (k := 1) le_rfl).differentiableAt one_ne_zero) j

/-- Price of the wave source less the gauge term, defect term
and potential weak-null growth term. -/
lemma residual :
    O x w rErr (fun q =>
      s.wave q - s.peak q - (2 : ℝ) • (s.gapGrad q + s.defect q)) :=
  (((h.quadDiff_leading.add h.leading_peak).sub
    (((h.lam.smul h.val).csmul 2).mono (by decide))).sub
    (h.wave_ref.mono (by decide))).zone_congr h.zone fun _ hq => by
      rw [hq.wave_eq, smul_sub]
      abel

lemma gapGrad : O x w rGradGap s.gapGrad :=
  .matrix fun i j =>
    (((h.gradGap.apply i).apply j).add ((h.gradGap.apply j).apply i)).div_const 2
      |>.congr_all fun _ => Ein.symGrad_apply ..

lemma less_peak :
    O x w rGradGap (fun q => s.wave q - s.peak q) :=
  ((h.residual.mono (by decide)).add
    ((h.gapGrad.add (h.defect.mono (by decide))).csmul 2)).congr_all fun _ =>
      (sub_add_cancel _ _).symm

end Boot

/-! ### Flat projected wave in Leg -/

lemma Setup.bil_peak (s : Setup) (q : V 4) (i : Fin 3) (v : V 4) :
    bil (s.peak q) (tangent i q) v = 0 := by
  rw [peak, smul_bil, bil_vecMulVec, dotProduct_comm _ (tangent i q),
    tangent_dot, zero_mul, mul_zero]

lemma Setup.bil_gapGrad (s : Setup) (q : V 4) (i j : Fin 3) :
    bil (s.gapGrad q) (tangent i q) (tangent j q) =
      (tangent i q ⬝ᵥ X j s.gap q + tangent j q ⬝ᵥ X i s.gap q) / 2 := by
  simp only [tangent_eq, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  simp only [bil, mulVec, add_dotProduct, smul_dotProduct, single_dotProduct, dotProduct_single,
    gapGrad, Ein.symGrad_apply, X, Pi.add_apply, Pi.smul_apply, grad, smul_eq_mul]
  rarith

def rProj := rb / rt ^ 2

theorem Boot.projected (h : Boot s x w) (hm : z.mode = .leg)
    (hl : O x w rV s.long) {k : ℕ} (hk : k + 1 ≤ w.lo) (i j : Fin 3) :
    J k (x.r rProj)
      (fun q => bil (wavePrincipal (eta 4) s.h q) (tangent i q) (tangent j q)) p := by
  let d := Tiers.flat x.good k
  have hk' : d.top ≤ w.lo := Nat.le_of_succ_le hk
  -- Subtract the perturbative part of the operator.
  have pert : O x d rProj (fun q => wavePrincipal (s.b q) s.h q) := by
    have hb := (h.long_b hl).low.mono ((x.models rτ).mul x.theta).2
    have hh := j_wavePrincipal x.good (h.b.low.of_le hk') (hb.of_le hk')
      (h.reg_h.of_le (by omega)) (h.dh.low.of_le hk)
    exact (O.of_match ((x.time.inv.mul (x.models _)).mul (x.models _)) hh).monoMode hm (by decide)
  -- Gauge derivatives with two tangent slots have extra decay.
  have tg a : O x d (rt⁻¹ * rGap) (X a s.gap) :=
    .of_match (x.time.inv.mul (x.models _)) ((h.gap.low.of_le hk).X x.good a)
  have gg : O x d rProj (fun q => bil (s.gapGrad q) (tangent i q) (tangent j q)) :=
    ((((O.tangent i).dot (tg j)).add ((O.tangent j).dot (tg i))).div_const 2).monoMode hm
      (by decide) |>.congr_all fun _ => Setup.bil_gapGrad ..
  have main : O x d rProj (fun q => s.wave q - s.peak q - (2 : ℝ) • s.gapGrad q) := by
    refine (O.of_j (((h.residual.monoMode hm (by decide)).add
      ((h.defect.csmul 2).monoMode hm (by decide))).low.of_le hk')).congr_all fun _ => ?_
    rw [smul_add, ← sub_sub, sub_add_cancel]
  refine ((((main.sub pert).bil (.tangent i) (.tangent j)).add
    (gg.csmul 2)).congr_all fun q => ?_).low
  rw [Setup.wave, Setup.b, sub_wave, sub_bil, sub_bil, sub_bil, Setup.bil_peak, smul_bil,
    sub_bil, smul_eq_mul]
  rarith

/-! ## Scalar waves

Use two families of scalar wave unknowns. One family omits
the worst conormal-squared component. -/

abbrev Waves := (Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 4)
abbrev Hardys := Option (Fin 4 × Fin 4)

/-- Projection on the first index. -/
def row (i : Fin 3) (j : Fin 4) (q : V 4) (a : M) :=
  a i.succ j + normal i q * a 0 j

lemma row_bil (i : Fin 3) (j : Fin 4) (q : V 4) (a : M) :
    row i j q a = bil a (tangent i q) (Pi.single j 1) := by
  simp [row, tangent_eq, bil, add_dotProduct, smul_dotProduct, normal]

namespace Setup

def u (s : Setup) (i j : Fin 4) (q : V 4) := s.h q i j

def v (s : Setup) (i : Fin 3) (j : Fin 4) (q : V 4) :=
  row i j q (s.h q)

def field (s : Setup) : Waves → V 4 → ℝ
  | .inl (i, j) => s.u i j
  | .inr (i, j) => s.v i j

def hardy (s : Setup) : Hardys → V 4 → ℝ
  | some (i, j) => s.u i j
  | none => s.long

namespace Zone

variable {s : Setup} {N : ℕ} {p : V 4} (h : s.Zone N p)
include h

lemma cd_u (i j : Fin 4) : ContDiffAt ℝ ↑(N + 2 : ℕ) (s.u i j) p :=
  h.cd_h.matrix_elem i j

lemma cd_u2 (i j : Fin 4) : ContDiffAt ℝ 2 (s.u i j) p :=
  h.cd_h2.matrix_elem i j

lemma cd_v (i : Fin 3) (j : Fin 4) : ContDiffAt ℝ ↑(N + 2 : ℕ) (s.v i j) p :=
  (h.cd_u _ _).add ((h.inside.cd_normal _).mul (h.cd_u _ _))

lemma cd_field : ∀ a, ContDiffAt ℝ ↑(N + 2 : ℕ) (s.field a) p
  | .inl (_, _) => h.cd_u _ _
  | .inr (_, _) => h.cd_v _ _

lemma cd_hardy : ∀ a, ContDiffAt ℝ ↑(N + 2 : ℕ) (s.hardy a) p
  | some (_, _) => h.cd_u _ _
  | none => h.cd_long

lemma pd_u (a i j : Fin 4) :
    pd a (s.u i j) p = pd a s.h p i j :=
  pd_matrix_elem h.diff_h i j

lemma X_u (a : Fin 3) (i j : Fin 4) :
    X a (s.u i j) p = X a s.h p i j := by
  rw [X, X, h.pd_u, h.pd_u]; rfl

lemma pd_v (a : Fin 4) (i : Fin 3) (j : Fin 4) :
    pd a (s.v i j) p =
      row i j p (pd a s.h p) + pd a (normal i) p * s.u 0 j p := by
  have hd l := (h.cd_u2 l j).differentiableAt (by decide)
  have hn := (h.inside.cd_normal i).differentiableAt one_ne_zero
  change pd a (fun q => s.u _ _ q + normal i q * s.u _ _ q) p = _
  rw [pd_fun_add (hd _) (hn.fun_mul (hd _)), pd_fun_mul hn (hd _), h.pd_u, h.pd_u, row]
  abel

lemma wave_u (i j : Fin 4) :
    wavePrincipal (s.A p) (s.u i j) p = s.wave p i j := by
  unfold u wave
  simpa only [entryL_apply] using
    wavePrincipal_clm (s.A p) (entryL i j) h.cd_h2

lemma wave_v (i : Fin 3) (j : Fin 4) :
    wavePrincipal (s.A p) (s.v i j) p =
      row i j p (s.wave p) +
      2 * bil (s.A p) (grad (normal i) p) (grad (s.u 0 j) p) +
      wavePrincipal (s.A p) (normal i) p * s.u 0 j p := by
  have hn : ContDiffAt ℝ 2 (normal i) p := h.inside.cd_normal i
  change wavePrincipal _ (fun q => s.u _ _ q + normal i q • s.u _ _ q) p = _
  rw [wavePrincipal_add _ (h.cd_u2 _ _) (hn.fun_smul (h.cd_u2 _ _)),
    wavePrincipal_smul _ h.symm_A hn (h.cd_u2 _ _), h.wave_u, h.wave_u, ← grad_dot,
    row, bil_comm h.symm_A, bil]
  simp only [smul_eq_mul, add_assoc]

end Zone

end Setup

def dRate : Waves → Rate
  | .inl _ => rP
  | .inr _ => rD

def eRate : Hardys → Rate
  | some _ => rU
  | none => rV

lemma O.row {r : Rate} {f : Hy (V 4 → M)} (hf : O x w r f) (i : Fin 3) (j : Fin 4) :
    O x w r (fun q => row i j q (f q)) :=
  (hf.entry _ _).add
    (by
      unfold O
      exact ((O.normal i).tame.mono x.one.2).mul_one_left (hf.entry 0 j).tame)

lemma O.sq {r : Rate} {f : Hy (V 4 → ℝ)} (hf : O x w r f) :
    O x w (r * r) (fun q => f q ^ 2) :=
  (hf.mul hf).congr_all fun _ => pow_two _

lemma O.form {A T : Hy (V 4 → M)} (hA : O x w 1 A) (hT : O x w rD T) :
    O x w (rD ^ 2) (fun q => form (A q) (T q)) := by
  have h := hA.matmul hT
  exact (((h.matmul hA).matmul hT).trace.neg.div_const 2).add (h.trace.sq.div_const 4)

/-- Full pointwise bounds (both wave families and after longitudinal improvement). -/
structure Full (s : Hy Setup) (x : Scale z p) (w : Tiers p) : Prop extends Boot s x w where
  der (a : Waves) : O x w (dRate a) (grad (s.field a))
  long : O x w rV s.long

namespace Full

variable (h : Full s x w)
include h

/-! ### The exceptional scalar -/

lemma row_T (i : Fin 3) (j : Fin 4) :
    O x w rD (fun q => row i j q (s.T q)) := by
  have pdv : O x w rD (pd 0 (s.v i j)) := (h.der (.inr (i, j))).apply 0
  have pn : O x w rt⁻¹ (pd 0 (normal i)) := (O.grad_normal i).apply 0
  have pu : O x w rU (s.u 0 j) := h.val.entry 0 j
  refine (((pn.mul pu).mono (by decide)).sub pdv).zone_congr h.zone fun q hq => ?_
  rw [hq.pd_v, Setup.T, row, row, Matrix.neg_apply, Matrix.neg_apply]
  rarith

/-- Control all but a conormal-square polarization. -/
lemma projected_T :
    O x w rD (fun q => s.T q - (s.T q 0 0) • vecMulVec (η q) (η q)) := by
  have zero (j : Fin 4) : O x w rD (fun q => s.T q 0 j + s.T q 0 0 * η q j) := by
    cases j using Fin.cases with
    | zero => exact O.zero.congr_all fun _ => by simp [η]
    | succ j =>
      exact (h.row_T j 0).zone_congr h.zone fun q hq => by
        rw [hq.symm_T.apply j.succ 0, row, mul_comm]
        rfl
  apply O.matrix
  intro i j
  cases i using Fin.cases with
  | zero => exact (zero j).congr_all fun _ => by simp [η, vecMulVec_apply]
  | succ i =>
    refine ((h.row_T i j).sub ((O.normal i).mul (zero j))).congr_all fun q => ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, η, tx_succ, row, normal]
    rarith

lemma form :
    O x w (slack * rP / rt) (fun q => form (s.A q) (s.T q)) := by
  have f := h.A.form h.projected_T
  have r := h.T.entry 0 0
  have err₁ := r.mul (h.A.bil .eta h.star)
  have err₂ := (r.mul h.norm_pre).sq.div_const 4
  refine (((f.mono (by decide)).add (err₂.mono (by decide))).sub
    (err₁.mono (by decide))).congr_all fun _ => ?_
  rw [form_sub, Setup.star, sub_add_cancel, add_sub_cancel_right]

lemma wave : O x w (slack * rP / rt) s.wave :=
  ((h.less_peak.mono (by decide)).add (h.form.smul (O.eta.outer .eta))).congr_all
    fun _ => (sub_add_cancel _ _).symm

end Full

namespace Boot

variable (h : Boot s x w)
include h

lemma u (i j : Fin 4) : O x w rU (s.u i j) := h.val.entry i j

lemma grad_u_err (i j : Fin 4) :
    O x w rR (fun q => grad (s.u i j) q - s.T q i j • η q) :=
  .pi fun a => ((h.E.apply a).entry i j).zone_congr h.zone fun q hq => by
    rw [Pi.sub_apply, Pi.smul_apply, grad, hq.pd_u, Setup.E, Pi.sub_apply, Matrix.sub_apply,
      grad, Setup.leading, pureDir, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Cross term from commuting the projection: the leading pure piece
is paired with η, which is flat-orthogonal to gradients of n. -/
lemma cross (i : Fin 3) (j : Fin 4) :
    O x w (slack * rD / rt)
      (fun q => bil (s.A q) (grad (normal i) q) (grad (s.u 0 j) q)) :=
  ((h.A.bil (.grad_normal i) (h.grad_u_err 0 j)).mono (by decide)).add
    (((h.T.entry 0 j).mul (h.b.bil (.grad_normal i) .eta)).mono (by decide))
  |>.congr_inside fun q hq => by
    rw [bil_sub_right, bil_smul_right, Setup.b, sub_bil, hq.orth, sub_zero, sub_add_cancel]

lemma row_wave (i : Fin 3) (j : Fin 4) :
    O x w (slack * rD / rt) (fun q => row i j q (s.wave q)) :=
  ((h.less_peak.row i j).mono (by decide)).congr_all fun q => by
    rw [row_bil, row_bil, sub_bil, Setup.bil_peak, sub_zero]

lemma wave_v (i : Fin 3) (j : Fin 4) :
    O x w (slack * rD / rt) (fun q => wavePrincipal (s.A q) (s.v i j) q) :=
  (((h.row_wave i j).add ((h.cross i j).csmul 2)).add
    (((h.A.wave_normal h.symm_A i).mul (h.u 0 j)).mono (by decide))).zone_congr h.zone
      fun _ hq => hq.wave_v i j

end Boot

namespace Full

variable (h : Full s x w)
include h

lemma source : ∀ a, O x w (rt⁻¹ * slack * dRate a)
    (fun q => wavePrincipal (s.A q) (s.field a) q)
  | .inl (i, j) =>
      (h.wave.entry i j).zone_congr h.zone fun _ hq => hq.wave_u i j
  | .inr (i, j) => h.wave_v i j

lemma hardy : ∀ b, O x w (slack * eRate b / rq) (grad (s.hardy b))
  | some (i, j) =>
      (show O x w rP (grad (s.u i j)) from h.der (.inl (i, j))).mono
        (show rP ≤ slack * rU / rq by decide)
  | none => h.grad_long.mono (show rR ≤ slack * rV / rq by decide)

/-- Wave bound through commutations, for the conformal operator. -/
theorem response_wave (a : Waves) (I : List (Fin 4)) (hk : I.length ≤ w.top) :
    wavePrincipal (s.principal p) (Zpow I (s.field a)) p ≲
      w.loss * (z.σ (t p)) ^ 3 * (z.cost (dRate a)).val p / t p := by
  have hd : Reg (w.top + 2) (s.field a) p := h.zone.mono fun hi => hi.cd_field _
  have cost := x.cost (dRate a)
  have hb := h.b.tame.mono ((x.models _).compare x.gain (by decide))
  have hl := (h.long_b h.long).tame.mono
    ((x.models _).compare (x.gain.mul x.theta) (by decide))
  have hs := (h.source a).high.mono
    (Bound.rfl.mul ((x.time.inv.mul x.gain).mul cost).2)
  have hh := j_commuted (k := 0) (A := s.A) hb hl hd
    ((h.der a).tame.mono cost.2) hs I ((Nat.zero_add _).trans_le hk)
  exact ((h.c.real.trans x.one.2).mul (hh.real x.good)).congr
    (.of_forall fun {_} => (smul_wave ..).symm)
    (.of_forall fun {_} => by rw [div_eq_mul_inv]; rarith)

theorem response_hardy (b : Hardys) (I : List (Fin 4)) (hk : I.length ≤ w.top)
    (a : Fin 4) :
    pd a (Zpow I (s.hardy b)) p ≲
      w.loss * (z.σ (t p)) ^ 3 * (z.cost (eRate b)).val p / Q p := by
  have hd : Reg (w.top + 2) (s.hardy b) p := h.zone.mono fun hi => hi.cd_hardy _
  have m := (x.gain.mul (x.cost (eRate b))).div x.q
  have hh := (h.hardy b).high.grad_real x.good (hd.of_le (by omega)) I hk a
  simpa only [← mul_div_assoc, ← mul_assoc] using hh.trans (Bound.rfl.mul m.2)

end Full

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
