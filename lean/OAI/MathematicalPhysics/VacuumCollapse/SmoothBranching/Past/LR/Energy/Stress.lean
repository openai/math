module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Set.Finite.List

/-!
# Interior wave energy: pointwise current estimates

Flux signs, coercivity and divergence. See Currents.
We use the fluxes themselves, rather than separate comparable quadratics,
for both slice density and bulk dissipation.

* `divg_current`: core divergence formula for the wave current
  before weights. Twist is u/t or 0, with gradient expressed through
  D; multiplier Y has scalar derivative, the scalar expressed through
  its time component.
* `flux_eq`, `Frame.flux`: the square completion for positivity
  gives both coercivity estimates. We analyze the metric quadratic form
  on the covectors annihilating Y; the form there is positive with
  precise control of the degeneracy in the ν component (`annih`).
  Another important sign is `tilt`: a lower bound for the ratio
  of ν-flux to time flux, needed since the dQ flux need not be positive.
* `wave_sign`, `hardy_sign`: contributions from derivatives of weights.
* `Wave.balance`, `Hardy.balance`: divergence with dissipation
  plus error. `Level` is the suite of bounds tied to that dissipation
  for waves. We also prove flux estimates at the wall (sector boundary),
  at the edge of the ball and initially.
* `Active`: total current K at a point with suitable estimates. The
  dissipation controls the error in the divergence. This closes because
  we can take the loss in `High` to be given by the dissipation itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith TensorRing.Gen Ultra.Grow

open _root_.Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open scoped _root_.ContDiff

def divg (U : V 4 → V 4) (p : V 4) : ℝ := ∑ i, pd i U p i

lemma divg_smul {p : V 4} {w : V 4 → ℝ} {U : V 4 → V 4}
    (hw : DifferentiableAt ℝ w p) (hU : DifferentiableAt ℝ U p) :
    divg (fun x => w x • U x) p = grad w p ⬝ᵥ U p + w p * divg U p := by
  simp only [divg, pd_fun_smul hw hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

def dt : V 4 := Pi.single 0 1

/-- Covector `(1,-x/t)`. -/
def ν (p : V 4) := -η p

@[simp] lemma dt_zero : dt 0 = 1 := Pi.single_eq_same _ _
@[simp] lemma ν_zero (p : V 4) : ν p 0 = 1 := neg_neg _
lemma ν_succ (p : V 4) (i : Fin 3) : ν p i.succ = -n p i := by rw [ν, η, Pi.neg_apply, tx_succ]

@[simp] lemma dt_dot (x : V 4) : dt ⬝ᵥ x = x 0 := by simp [dt]

/-- Negative stress-energy current with potential `2 c²`. -/
def stress (Y : V 4) (A : Mat 4 4) (v : V 4) (c : ℝ) :=
  (c*c + (1/2 : ℝ) • bil A v v) • Y - (v ⬝ᵥ Y) • (A *ᵥ v)

/-- Multiplier. -/
def Y : Mode → V 4 → V 4
  | .wide => fun _ => dt
  | .leg => id

def q : Mode → V 4 → ℝ
  | .wide => fun _ => 1
  | .leg => Q

def twist : Mode → (V 4 → ℝ) → V 4 → ℝ
  | .wide => fun _ _ => 0
  | .leg => fun u p => u p / t p

def D (m : Mode) (u : V 4 → ℝ) (p : V 4) :=
  grad u p + twist m u p • dt

def current (m : Mode) (A : V 4 → Mat 4 4) (u : V 4 → ℝ) (p : V 4) :=
  stress (Y m p) (A p) (D m u p) (twist m u p)

/-! ## Divergence formula -/

section

variable (m : Mode) {p : V 4} {u : V 4 → ℝ} {A : V 4 → Mat 4 4}

lemma cd_grad (hu : ContDiffAt ℝ 2 u p) : ContDiffAt ℝ 1 (grad u) p :=
  contDiffAt_pi.mpr fun i => hu.pd i (by norm_num)

lemma cd_Y : ContDiffAt ℝ 1 (Y m) p := by
  cases m
  · exact contDiffAt_const
  · exact contDiffAt_id

lemma cd_twist (hp : Inside p) (hu : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 1 (twist m u) p := by
  cases m
  · exact contDiffAt_const
  · exact (hu.of_le (by norm_num)).div cd_t hp.t_pos.ne'

lemma cd_D (hp : Inside p) (hu : ContDiffAt ℝ 2 u p) :
    ContDiffAt ℝ 1 (D m u) p :=
  (cd_grad hu).add ((cd_twist m hp hu).smul contDiffAt_const)

lemma cd_current (hp : Inside p) (hu : ContDiffAt ℝ 2 u p) (hA : ContDiffAt ℝ 1 A p) :
    ContDiffAt ℝ 1 (current m A u) p := by
  have hd := cd_D m hp hu
  have hc := cd_twist m hp hu
  have hr := hA.matrix_mulVec hd
  exact (((hc.mul hc).add (contDiffAt_const.mul (hd.dotProduct hr))).smul (cd_Y m)).sub
    ((hd.dotProduct (cd_Y m)).smul hr)

def factor : Mode → V 4 → ℝ
  | .wide => fun _ => 0
  | .leg => fun p => (t p)⁻¹

lemma pd_twist (hp : Inside p) (hu : ContDiffAt ℝ 2 u p) (i : Fin 4) :
    pd i (twist m u) p = factor m p * (D m u p i - 2 * twist m u p * dt i) := by
  cases m
  · simp [twist, factor, pd_const]
  · have he : (fun x => t x * twist .leg u x) =ᶠ[𝓝 p] u :=
      hp.eventually.mono fun x hx => mul_div_cancel₀ _ hx.t_pos.ne'
    have hd := he.pd_eq (i := i)
    rw [pd_fun_mul diff_t ((cd_twist _ hp hu).differentiableAt (by simp))] at hd
    have : pd i t p = dt i := by rw [pd_t, dt, Pi.single_apply]; simp [eq_comm]
    rw [this] at hd
    rw [D, Pi.add_apply, grad, Pi.smul_apply, smul_eq_mul, ← hd, factor,
      ← mul_right_inj' hp.t_pos.ne', ← mul_assoc, mul_inv_cancel₀ hp.t_pos.ne']
    ring

lemma pd_D (hp : Inside p) (hu : ContDiffAt ℝ 2 u p) (i j : Fin 4) :
    pd i (D m u) p j = pd i (pd j u) p + pd i (twist m u) p * dt j := by
  have hg := (cd_grad hu).differentiableAt (by simp)
  have hc := (cd_twist m hp hu).differentiableAt (by simp)
  unfold D
  rw [pd_fun_add hg (hc.fun_smul (differentiableAt_const _)),
    pd_fun_smul hc (differentiableAt_const _), pd_const, smul_zero, add_zero, Pi.add_apply,
    ← pd_apply hg]
  rfl

lemma pd_Y (hp : Inside p) (i j : Fin 4) :
    pd i (Y m) p j = factor m p * Y m p 0 * if i = j then 1 else 0 := by
  cases m
  · simp [Y, factor, pd_const]
  · rw [factor, Y, show id p 0 = t p from rfl, inv_mul_cancel₀ hp.t_pos.ne', pd_id]
    simp [Pi.single_apply, eq_comm]

def drag (A : V 4 → Mat 4 4) (p v : V 4) :=
  ∑ i, (pd i A p *ᵥ v) i

def changeA (A : V 4 → Mat 4 4) (p : V 4) :=
  ∑ i, Y m p i • pd i A p

lemma divg_current (hp : Inside p) (hu : ContDiffAt ℝ 2 u p)
    (hA : DifferentiableAt ℝ A p) (hs : (A p).IsSymm) :
    divg (current m A u) p =
      -(wavePrincipal (A p) u p + drag A p (D m u p) -
        2 * factor m p * twist m u p * (A p 0 0 + 1)) * (D m u p ⬝ᵥ Y m p) +
      bil (changeA m A p) (D m u p) (D m u p) / 2 := by
  have hd := (cd_D m hp hu).differentiableAt (by simp)
  have hc := (cd_twist m hp hu).differentiableAt (by simp)
  have hy := (cd_Y (p := p) m).differentiableAt (by simp)
  have hr := hA.matrix_mulVec hd
  have hc' := hc.fun_mul hc
  have hb := (hd.dotProduct hr).fun_const_smul (1/2 : ℝ)
  have h := hc'.fun_add hb
  unfold divg current stress drag wavePrincipal changeA bil
  simp only [pd_fun_sub (h.fun_smul hy) ((hd.dotProduct hy).fun_smul hr),
    pd_fun_smul h hy, pd_fun_smul (hd.dotProduct hy) hr, pd_fun_add hc' hb,
    pd_fun_const_smul, pd_dotProduct hd hr, pd_dotProduct hd hy, pd_matrix_mulVec hA hd,
    pd_fun_mul hc hc]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, pd_D m hp hu, pd_twist m hp hu, pd_Y m hp, dt, Pi.single_apply, ↓reduceIte]
  tensor_ring! [hs.apply, pd_comm hu]

end

/-! ## Stress algebra -/

@[simp] lemma dot_dt (x : V 4) : x ⬝ᵥ dt = x 0 := (dotProduct_comm ..).trans (dt_dot _)

def rest (p v : V 4) := v - v 0 • ν p

@[simp] lemma rest_zero (p v : V 4) : rest p v 0 = 0 := by simp [rest]

section
variable {p : V 4} {m : Mode} {A : Mat 4 4}

lemma q_pos (hp : Inside p) (m : Mode) : 0 < q m p := by
  cases m
  · exact zero_lt_one
  · exact hp.Q_pos

lemma time_Y (hp : Inside p) (m : Mode) : 0 < Y m p 0 := by
  cases m
  · simp [Y]
  · exact hp.t_pos

lemma smul_L (hp : Inside p) : t p • L p = p := by
  rw [L, ← tx_smul, smul_n hp.t_pos.ne', mul_one]
  apply t_sp_ext <;> simp

lemma ν_L (p : V 4) : ν p ⬝ᵥ L p = θ p := by
  simp [dotProduct, Fin.sum_univ_succ, ν_succ, L, θ, sub_eq_add_neg]

lemma ν_Y (hp : Inside p) (m : Mode) : ν p ⬝ᵥ Y m p = q m p := by
  cases m
  · simp [Y, q]
  · change ν p ⬝ᵥ p = Q p
    rw [← t_mul_θ, ← ν_L, ← smul_eq_mul, ← dotProduct_smul, smul_L hp]

lemma bil_quad (hs : A.IsSymm) (v w : V 4) (a : ℝ) :
    bil A (v + a • w) (v + a • w) =
      bil A v v + 2 * a * bil A v w + a^2 * bil A w w := by
  simp only [bil, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply]
  tensor_ring [hs.apply]

lemma bil_sub_quad (hs : A.IsSymm) (v w : V 4) (a : ℝ) :
    bil A (v - a • w) (v - a • w) =
      bil A v v - 2 * a * bil A v w + a^2 * bil A w w := by
  rw [sub_eq_add_neg, ← neg_smul, bil_quad hs]
  ring

lemma bil_comm (hs : A.IsSymm) (v w : V 4) : bil A v w = bil A w v := by
  rw [bil, dotProduct_mulVec, dotProduct_comm, bil]
  conv_lhs => rw [← hs.eq, vecMul_transpose]

lemma bil_dev (A : Mat 4 4) (v w : V 4) :
    bil (A - eta 4) v w = bil A v w - bil (eta 4) v w := by
  rw [bil, sub_mulVec, dotProduct_sub]; rfl

lemma eta_symm : (eta 4).IsSymm := isSymm_diagonal _

lemma bil_dt (v : V 4) : bil (eta 4) v dt = -v 0 := by
  rw [bil_comm eta_symm, bil, dt_dot, eta, mulVec_diagonal]
  simp

lemma eta_ν (p : V 4) : eta 4 *ᵥ ν p = -L p := by
  funext i
  rw [eta, mulVec_diagonal]
  cases i using Fin.cases <;> simp [L, ν_succ]

lemma bil_ν (p : V 4) : bil (eta 4) (ν p) (ν p) = -θ p := by
  rw [bil, eta_ν, dotProduct_neg, ν_L]

lemma bil_rest (hs : A.IsSymm) (p v : V 4) :
    bil A v v =
      bil A (rest p v) (rest p v) + 2 * v 0 * bil A (rest p v) (ν p) +
      v 0 ^ 2 * bil A (ν p) (ν p) := by
  rw [← bil_quad hs, rest, sub_add_cancel]

lemma annih_flat (hp : Inside p) (v : V 4) (hv : v ⬝ᵥ Y m p = 0) :
    bil (eta 4) v v = rad (rest p v)^2 + v 0 ^ 2 * θ p := by
  have he : eta 4 *ᵥ rest p v = rest p v := by
    funext i
    rw [eta, mulVec_diagonal]
    cases i using Fin.cases <;> simp
  rw [rad_sq, ← show bil (eta 4) (rest p v) (rest p v) = rest p v ⬝ᵥ rest p v by rw [bil, he],
    rest, bil_sub_quad eta_symm, bil_ν]
  cases m
  · rw [Y, dot_dt] at hv; rw [hv]; ring
  · have hv' : v ⬝ᵥ L p = 0 :=
      (mul_eq_zero.mp (by
        rw [← smul_eq_mul, ← dotProduct_smul, smul_L hp]
        exact hv)).resolve_left hp.t_pos.ne'
    rw [show bil (eta 4) v (ν p) = 0 by rw [bil, eta_ν, dotProduct_neg, hv', neg_zero]]
    ring

lemma flux_eq (hs : A.IsSymm) (y v N : V 4) (c : ℝ)
    {s r : ℝ} (hr : N ⬝ᵥ y = r) (hv : v ⬝ᵥ y = r * s) :
    N ⬝ᵥ stress y A v c =
      r * (c^2 + 1/2 * (bil A (v - s • N) (v - s • N) + s^2 * (-bil A N N))) := by
  rw [stress, dotProduct_sub, dotProduct_smul, dotProduct_smul, hv, hr, bil_sub_quad hs,
    bil_comm hs v N]
  unfold bil
  simp only [smul_eq_mul]
  ring

lemma pos_pair (hs : A.IsSymm) {y : V 4} (hy : 0 < y 0)
    (ha : ∀ v : V 4, v ⬝ᵥ y = 0 → 0 ≤ bil A v v)
    (dt_time : bil A dt dt < 0)
    {N : V 4} (hn : bil A N N < 0) (ho : bil A N dt ≤ 0) : 0 < N ⬝ᵥ y := by
  by_contra! h
  let a := -(N ⬝ᵥ y) / y 0
  have haa : 0 ≤ a := div_nonneg (neg_nonneg.mpr h) hy.le
  have hg := ha (N + a • dt) (by
    rw [add_dotProduct, smul_dotProduct, dt_dot, smul_eq_mul, div_mul_cancel₀ _ hy.ne',
      add_neg_cancel])
  rw [bil_quad hs] at hg
  rarith [hg, hn, mul_nonpos_of_nonneg_of_nonpos haa ho,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) dt_time.le]

end

/-! ## Basic estimates -/

variable {m : Mode} {p : Hy (V 4)} {z : Hy ℝ}

section

variable {ι : Type} [Fintype ι]

lemma b_apply (x : Hy (ι → ℝ)) (i : ι) : x i ≲ ‖x‖ := by
  ugrow [show Ev (|x i| ≤ ‖x‖) from .of_forall (norm_le_pi_norm x i)]

lemma b_pi {x : Hy (ι → ℝ)} (h : ∀ i, x i ≲ z) : ‖x‖ ≲ z := by
  have hs : (∑ i, |x i|) ≲ z := .sum fun i _ => by ugrow [h i]
  have he : Ev (‖x‖ ≤ ∑ i, |x i|) := .of_forall
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
  ugrow [hs, he]

lemma b_dot (x y : Hy (ι → ℝ)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ :=
  .sum fun i _ => (b_apply x i).mul (b_apply y i)

lemma b_entry (A : Hy (Mat 4 4)) (i j : Fin 4) : A i j ≲ ‖A‖ := by
  ugrow [show Ev (|A i j| ≤ ‖A‖) from .of_forall A.norm_entry_le_entrywise_sup_norm]

lemma b_mv (A : Hy (Mat 4 4)) (v : Hy (V 4)) : ‖A *ᵥ v‖ ≲ ‖A‖ * ‖v‖ :=
  b_pi fun i => Bound.sum (s := Finset.univ) fun j _ => (b_entry A i j).mul (b_apply v j)

end

lemma b_bil (A : Hy (Mat 4 4)) (v w : Hy (V 4)) :
    bil A v w ≲ ‖v‖ * (‖A‖ * ‖w‖) :=
  (b_dot ..).trans ((Bound.refl _).mul (b_mv ..))

lemma b_rad (v : Hy (V 4)) : rad v ≐ ‖v‖ := by
  ugrow [show Ev (‖v‖ ≤ rad v) from .of_forall (norm_le_rad _),
    show Ev (rad v ≤ √(4 : ℕ) * ‖v‖) from .of_forall (rad_le _)]

lemma b_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v w : Hy E}
    {a : Hy ℝ} (h : Ev (u = v + a • w)) : ‖u‖ ≲ ‖v‖ + |a| * ‖w‖ := by
  have : Ev (‖u‖ ≤ ‖v‖ + |a| * ‖w‖) := h.mono fun he => by
    rw [he, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_add_le ..
  ugrow [this]

lemma b_ν (hp : Good p) : ‖ν p‖ ≲ 1 := by
  simp only [ν, norm_neg]; exact (hp.j_η (k := 0)).val hp

lemma b_v (hp : Good p) (v : Hy (V 4)) : ‖v‖ ≲ |v 0| + ‖rest p v‖ := by
  refine (b_split (show Ev (v = rest p v + v 0 • ν p) from
    .of_forall (sub_add_cancel ..).symm)).trans ?_
  ugrow [b_ν hp]

lemma quad_bound {A : Hy (Mat 4 4)} (hs : Ev (A.IsSymm)) (p v : Hy (V 4)) :
    bil A v v ≲
      ‖A‖ * ‖rest p v‖^2 + |v 0| * ‖rest p v‖ * ‖A *ᵥ ν p‖ +
      v 0 ^ 2 * |bil A (ν p) (ν p)| := by
  have he := hs.mono fun h => bil_rest h p v
  have : bil A (rest p v) (ν p) ≲ ‖rest p v‖ * ‖A *ᵥ ν p‖ := b_dot ..
  ugrow [b_bil A (rest p v) (rest p v), this, he]

variable {A : Hy (Mat 4 4)}

lemma bil_ν_eq (A : Mat 4 4) (p : V 4) : bil A (ν p) (ν p) = bil A (η p) (η p) := by
  simp [ν, bil, mulVec_neg]

lemma Small.two' (h : Small m z p A) : bil A (ν p) (ν p) ≲ z^3 * θ p := by
  simp only [bil_ν_eq]; exact h.two

def sqn (p v : V 4) := ‖rest p v‖ ^ 2 + θ p * v 0 ^ 2

lemma Small.quad (h : Small m z p A) (hs : Ev (A.IsSymm)) (hp : Good p)
    (v : Hy (V 4)) (hv : m = .wide → Ev (v 0 = 0)) :
    bil A v v ≲ z^3 * sqn p v := by
  unfold sqn
  refine (quad_bound hs p v).trans ?_
  have cross : |v 0| * ‖A *ᵥ ν p‖ ≲ z^3 * (|v 0| * √(θ p)) := by
    cases m
    · ugrow [hv rfl]
    · simp only [ν, mulVec_neg, norm_neg]; ugrow [h.one rfl]
  ugrow [cross, h.two', h.size, hp.θ_pos]

/-- Local metric hypotheses needed for flux coercivity. -/
structure Frame (m : Mode) (z : Hy ℝ) (p : Hy (V 4)) (A : Hy (Mat 4 4)) : Prop where
  good : Good p
  symm : Ev (A.IsSymm)
  val : Small m z p (A - eta 4)
  pos : Ev (0 < z)
  small : z ≺ 1

namespace Frame

variable (h : Frame m z p A)
include h

lemma bd : ‖A‖ ≲ 1 := by
  have : Ev (‖A‖ ≤ ‖A - eta 4‖ + ‖eta 4‖) := .of_forall (norm_le_norm_sub_add ..)
  ugrow [this, h.val.size, h.small]

lemma diff (v w : Hy (V 4)) (hv : ‖v‖ ≲ 1) (hw : ‖w‖ ≲ 1) :
    bil A v w - bil (eta 4) v w ≲ z^3 := by
  simp only [← bil_dev]
  exact (b_bil ..).trans (by ugrow [hv, hw, h.val.size])

lemma time : Ev (bil A dt dt < 0) ∧ (-bil A dt dt) ≐ 1 := by
  have hd := h.diff dt dt (by ugrow []) (by ugrow [])
  simp only [bil_dt, dt_zero] at hd
  ugrow [hd, h.small]

lemma normal : Ev (bil A (ν p) (ν p) < 0) ∧ (-bil A (ν p) (ν p)) ≐ θ p := by
  have hd := h.val.two'
  simp only [bil_dev, bil_ν] at hd
  ugrow [hd, h.small, h.good.θ_pos]

lemma annih (v : Hy (V 4)) (hv : Ev (v ⬝ᵥ Y m p = 0)) :
    Ev (0 ≤ bil A v v) ∧ bil A v v ≐ sqn p v := by
  have hd := h.val.quad (h.symm.mono fun hs => hs.sub eta_symm) h.good v
    (by rintro rfl; simpa only [Y, dot_dt] using hv)
  simp only [bil_dev] at hd
  have he := (hv.and h.good.ev).mono fun h' => annih_flat h'.2 v h'.1
  unfold sqn at *
  ugrow [he, b_rad (rest p v), h.good.θ_pos, h.small, hd]

lemma flux (v N : Hy (V 4)) (c : Hy ℝ) (hn : Ev (bil A N N < 0))
    {s r : Hy ℝ} (hr : Ev (0 < r)) (hr' : Ev (N ⬝ᵥ Y m p = r)) (hv : Ev (v ⬝ᵥ Y m p = r*s)) :
    Ev (0 ≤ N ⬝ᵥ stress (Y m p) A v c) ∧
    N ⬝ᵥ stress (Y m p) A v c ≐ r * (c^2 + sqn p (v - s • N) + s^2 * (-bil A N N)) := by
  have ha := h.annih (v - s • N) (by
    filter_upwards [hv, hr'] with _ he hr
    rw [sub_dotProduct, he, smul_dotProduct, hr, smul_eq_mul, mul_comm, sub_self])
  have hsq : Ev (0 ≤ sqn p (v - s • N)) := by
    unfold sqn; ugrow [h.good.θ_pos]
  have he := (h.symm.and (hr'.and hv)).mono fun h' => flux_eq h'.1 _ v N c h'.2.1 h'.2.2
  ugrow [ha, hsq, he, hr, hn]

lemma positive (v N : Hy (V 4)) (c : Hy ℝ) (hn : Ev (bil A N N < 0))
    (hr : Ev (0 < N ⬝ᵥ Y m p)) : Ev (0 ≤ N ⬝ᵥ stress (Y m p) A v c) :=
  (h.flux v N c hn hr (.of_forall rfl)
    (hr.mono fun h' => (mul_div_cancel₀ _ h'.ne').symm)).1

lemma wall_flux (v n : Hy (V 4)) (c : Hy ℝ) (hn : Ev (outflow A n)) :
    Ev (n ⬝ᵥ stress (Y m p) A v c ≤ 0) := by
  suffices hg : Ev (0 ≤ (-n) ⬝ᵥ stress (Y m p) A v c) from by simpa using hg
  have ht : Ev (bil A (-n) (-n) < 0) := hn.mono fun h' => by
    simpa [bil, mulVec_neg] using h'.1
  apply h.positive v (-n) c ht
  have ha : Ev (∀ v, v ⬝ᵥ Y m p = 0 → 0 ≤ bil A v v) :=
    ev_forall.mpr fun v => ev_imp.mpr fun hv => (h.annih v hv).1
  filter_upwards [h.symm, h.good.ev, h.time.1, ht, hn, ha] with _ hs hp hd ht hn ha
  refine pos_pair hs (time_Y hp _) ha hd ht ?_
  rw [bil, neg_dotProduct, neg_nonpos, ← bil, bil_comm hs]
  exact hn.2.le

lemma tilt_time :
    Ev (bil A (ν p - ((1-z^2)/2 * θ p) • dt) (ν p - ((1-z^2)/2 * θ p) • dt) < 0) := by
  have hd := h.diff (ν p) dt (b_ν h.good) (by ugrow [])
  simp only [bil_dt, ν_zero] at hd
  have hs := h.val.two'
  simp only [bil_dev, bil_ν] at hs
  have he : Ev ((bil A (ν p) (ν p) - -θ p) - (1-z^2)*θ p*(bil A (ν p) dt - -1)
      < z^2 * θ p) := by ugrow [hd, hs, h.small, h.pos, h.good.θ_pos]
  filter_upwards [h.symm, he, h.time.1] with _ hs he ht
  rw [bil_sub_quad hs]
  exact add_neg_of_neg_of_nonpos (by rarith [he])
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le)

lemma tilt (v : Hy (V 4)) (c : Hy ℝ) :
    Ev (((1-z^2)/2 * θ p) * stress (Y m p) A v c 0 ≤ ν p ⬝ᵥ stress (Y m p) A v c) := by
  have ht : Ev (0 < (ν p - ((1-z^2)/2 * θ p) • dt) ⬝ᵥ Y m p) := by
    refine h.good.ev.mono fun hp => ?_
    rw [sub_dotProduct, ν_Y hp, smul_dotProduct, dt_dot, smul_eq_mul]
    cases m
    · simp only [Y, dt_zero, q]
      rarith [θ_le p, mul_nonneg (sq_nonneg z) hp.θ_pos.le]
    · change 0 < Q p - ((1-z^2)/2 * θ p) * t p
      rw [mul_assoc, mul_comm (θ p), t_mul_θ]
      rarith [hp.Q_pos, mul_nonneg (sq_nonneg z) hp.Q_pos.le]
  simpa only [sub_dotProduct, smul_dotProduct, dt_dot, smul_eq_mul, sub_nonneg] using
    h.positive v _ c h.tilt_time ht

lemma positive_time (v : Hy (V 4)) (c : Hy ℝ) :
    Ev (0 ≤ stress (Y m p) A v c 0) := by
  simpa using h.positive v dt c h.time.1
    (h.good.ev.mono fun hp => by rw [dt_dot]; exact time_Y hp m)

lemma slice_coercive (v : Hy (V 4)) (c : Hy ℝ) :
    q m p * (‖v‖^2 + c^2) ≲ stress (Y m p) A v c 0 := by
  let s : Hy ℝ := (v ⬝ᵥ Y m p) / Y m p 0
  let w : Hy (V 4) := v - s • dt
  have ht := h.good.ev.mono fun hp => time_Y hp m
  have hf := h.flux v dt c h.time.1 ht (.of_forall (dt_dot _))
    (s := s) (ht.mono fun hp => (mul_div_cancel₀ _ hp.ne').symm)
  simp only [dt_dot] at hf
  have qle : q m p ≲ Y m p 0 := by
    cases m
    · simp only [q, Y, dt_zero]; exact .refl _
    · exact h.good.Q_bound
  have aux : q m p * w 0 ^ 2 ≲ Y m p 0 * (θ p * w 0 ^ 2) := by
    cases m
    · have : Ev (w 0 = 0) := .of_forall (by intro; simp [w, s, Y])
      ugrow [this]
    · ugrow [show Ev (Y .leg p 0 * θ p = q .leg p) from .of_forall (t_mul_θ _)]
  unfold sqn at hf
  have hw := b_split (show Ev (v = w + s • dt) from .of_forall (sub_add_cancel ..).symm)
  ugrow [hw, b_v h.good w, h.good.θ_pos, aux, qle, hf, h.time]

lemma bulk (v : Hy (V 4)) (c : Hy ℝ) :
    Ev (0 ≤ ν p ⬝ᵥ stress (Y m p) A v c) ∧
    ν p ⬝ᵥ stress (Y m p) A v c ≐
      q m p * (c^2 + sqn p v + θ p * ((v ⬝ᵥ Y m p) / q m p)^2) := by
  let s : Hy ℝ := (v ⬝ᵥ Y m p) / q m p
  have ht := h.good.ev.mono fun hp => q_pos hp m
  have hf := h.flux v (ν p) c h.normal.1 ht (h.good.ev.mono fun hp => ν_Y hp m)
    (s := s) (ht.mono fun hp => (mul_div_cancel₀ _ hp.ne').symm)
  have he : ∀ (p v : V 4) (s : ℝ), rest p (v - s • ν p) = rest p v := by
    intro p v s
    simp only [rest, Pi.sub_apply, Pi.smul_apply, ν_zero, smul_eq_mul, mul_one, sub_smul]
    abel
  simp only [sqn, he, Pi.sub_apply, Pi.smul_apply, ν_zero, smul_eq_mul, mul_one] at hf
  unfold sqn
  unfold s at hf
  ugrow [hf, h.normal, h.good.θ_pos]

lemma tilt_bound (v : Hy (V 4)) (c : Hy ℝ) :
    θ p * stress (Y m p) A v c 0 ≲ ν p ⬝ᵥ stress (Y m p) A v c := by
  ugrow [h.good.θ_pos, h.small, h.positive_time v c, h.tilt v c]

lemma wide_upper (v : Hy (V 4)) (c : Hy ℝ) :
    stress dt A v c 0 ≲ ‖v‖^2 + c^2 := by
  simp only [stress, Pi.sub_apply, Pi.smul_apply, dot_dt, smul_eq_mul, dt_zero]
  ugrow [h.bd, b_bil A v v, b_mv A v, b_apply v 0, b_apply (A *ᵥ v) 0]

end Frame

/-! ## Weights -/

lemma grad_dot (f : V 4 → ℝ) (p v : V 4) :
    grad f p ⬝ᵥ v = fderiv ℝ f p v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

section
variable {p : V 4}

lemma grad_Q (hp : Inside p) :
    grad Q p = (2:ℝ) • ν p - θ p • dt := by
  funext i
  rw [grad, hp.pd_Q, ν, pd_t]
  simp [dt, Pi.single_apply, eq_comm]

lemma dot_Q (hp : Inside p) (v : V 4) :
    grad Q p ⬝ᵥ v = 2 * (ν p ⬝ᵥ v) - θ p * v 0 := by
  rw [grad_Q hp, sub_dotProduct, smul_dotProduct, smul_dotProduct, dt_dot]
  rfl

namespace Cost
variable (w : Cost)

lemma cd (hp : Inside p) : ContDiffAt ℝ 1 w.val p :=
  (contDiffAt_const.mul (cd_t.rpow_const_of_ne hp.t_pos.ne')).mul
    (hp.cd_Q.rpow_const_of_ne hp.Q_pos.ne')

lemma val_pos (hp : Inside p) (hc : 0 < w.c) : 0 < w.val p :=
  mul_pos (mul_pos hc (Real.rpow_pos_of_pos hp.t_pos _)) (Real.rpow_pos_of_pos hp.Q_pos _)

lemma slope (hp : Inside p) (v : V 4) :
    grad w.val p ⬝ᵥ v =
      w.val p * (w.α / t p * v 0 + w.β / Q p * (grad Q p ⬝ᵥ v)) := by
  rw [grad_dot, grad_dot]
  have hq := hp.cd_Q (m := 1) |>.differentiableAt (by simp)
  unfold val atPair
  rw [(((diff_t (p := p)).hasFDerivAt.rpow_const (p := w.α)
    (.inl hp.t_pos.ne')).const_mul w.c |>.fun_mul
    (hq.hasFDerivAt.rpow_const (p := w.β) (.inl hp.Q_pos.ne'))).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_t, show t v = v 0 from rfl, Real.rpow_sub hp.Q_pos, Real.rpow_sub hp.t_pos,
    Real.rpow_one]
  ring

end Cost
end

def volWt (p : V 4) := (t p ^ 3 * Q p)⁻¹

lemma volWt_pos {p : V 4} (hp : Inside p) : 0 < volWt p :=
  inv_pos.mpr (mul_pos (pow_pos hp.t_pos _) hp.Q_pos)

def timeExp (w : Cost) := 2 + 2 * w.α
def normalExp (m : Mode) (w : Cost) :=
  (if m = .leg then 2 else 1) + 2 * w.β

def waveWt (m : Mode) (w : Cost) : Cost :=
  ⟨(w.c ^ 2)⁻¹, -timeExp w, -normalExp m w⟩

def hardyWt (w : Cost) : Cost :=
  ⟨(w.c ^ 2)⁻¹, -(3 + 2 * w.α), -(2 * w.β)⟩

section
variable {p : V 4}

lemma hardyWt_eq (hp : Inside p) (w : Cost) :
    (hardyWt w).val p = volWt p * Q p / w.val p ^ 2 := by
  rw [volWt, mul_inv, mul_assoc, inv_mul_cancel₀ hp.Q_pos.ne', mul_one]
  simp only [Cost.val, Cost.atPair, hardyWt, Real.rpow_neg hp.t_pos.le,
    Real.rpow_neg hp.Q_pos.le, Real.rpow_add hp.t_pos,
    two_mul, Real.rpow_add hp.Q_pos]
  norm_num
  ring

lemma waveWt_eq (hp : Inside p) (m : Mode) (w : Cost) :
    (waveWt m w).val p = t p * volWt p / (q m p * w.val p ^ 2) := by
  rw [volWt, mul_inv, ← mul_assoc,
    show t p * (t p ^ 3)⁻¹ = (t p ^ 2)⁻¹ by field_simp [hp.t_pos]]
  simp only [Cost.val, Cost.atPair, waveWt, timeExp, normalExp,
    Real.rpow_neg hp.t_pos.le, Real.rpow_neg hp.Q_pos.le, two_mul,
    Real.rpow_add hp.t_pos, Real.rpow_add hp.Q_pos]
  cases m <;> norm_num [q, show Mode.wide ≠ Mode.leg by decide] <;> ring

private lemma slope_sign {T Q θ Z B J V a b : ℝ} (ht : 0 < T) (hq : 0 < Q) (he : T*θ = Q)
    (hz : 0 < Z) (hz' : Z ≤ 1/4) (ha : 2*Z ≤ a) (hb : 2*Z ≤ b) (hb' : b ≤ 2)
    (hw : 0 ≤ B) (hj : 0 ≤ J) (htilt : (1-Z^2)/2 * θ * J ≤ V) :
    B * (-a/T * J + -b/Q * (2*V - θ*J)) + Z/T * (B*J) + Z*((B*V)/Q) ≤ 0 := by
  have haux : (-a + Z + b) - (2*b-Z)*(1-Z^2)/2 ≤ 0 := by
    rarith [ha, mul_le_mul_of_nonneg_right hb' (sq_nonneg Z),
      mul_le_mul_of_nonneg_right hz' hz.le, mul_nonneg (sq_nonneg Z) hz.le]
  have hθ : 0 ≤ θ := nonneg_of_mul_nonneg_right (by rw [he]; exact hq.le) ht
  have hc : (-a+Z+b)*θ*J - (2*b-Z)*V ≤ 0 := by
    rarith [mul_nonpos_of_nonpos_of_nonneg haux (mul_nonneg hθ hj),
      mul_le_mul_of_nonneg_left htilt (show 0 ≤ 2*b-Z by rarith [hb,hz])]
  have hc' := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hw hq.le) hc
  have hd (x : ℝ) : x/T = x*θ/Q := (div_eq_div_iff ht.ne' hq.ne').mpr (by rw [← he]; ring)
  rw [hd, hd Z]
  rarith [hc']

lemma wave_sign (hp : Inside p) {m : Mode} {w : Cost} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/4)
    (hw : w.WaveOk m z) {v : V 4} (hv : 0 ≤ v 0) (htilt : (1-z^2)/2 * θ p * v 0 ≤ ν p ⬝ᵥ v) :
    let B := (waveWt m w).val
    grad B p ⬝ᵥ v + z / t p * (B p • v) 0 + z * ((ν p ⬝ᵥ (B p • v)) / Q p) ≤ 0 := by
  dsimp only
  rw [Cost.slope _ hp, dot_Q hp, dotProduct_smul]
  exact slope_sign hp.t_pos hp.Q_pos (t_mul_θ _) hz hz' hw.t_range.1 hw.Q_range.1
    hw.Q_range.2 (((waveWt m w).val_pos hp (inv_pos.mpr (pow_pos hw.pos 2))).le) hv htilt

def radial (p : V 4) := -(tx 0 (n p))

lemma radial_eq (p : V 4) : radial p = ν p - dt := by
  funext i
  cases i using Fin.cases
  · simp [radial]
  · simp [radial, ν_succ, dt]

lemma radial_time (p : V 4) : radial p 0 = 0 := neg_zero

lemma dot_radial (hp : Inside p) : grad Q p ⬝ᵥ radial p = 2 * (1 - θ p) := by
  rw [dot_Q hp, radial_time, mul_zero, sub_zero]
  simp [dotProduct, Fin.sum_univ_succ, radial, θ, ν_succ]

lemma cd_radial (hp : Inside p) : ContDiffAt ℝ 1 radial p :=
  (contDiffAt_const.tx hp.cd_n).neg

lemma divg_radial (hp : Inside p) : divg radial p = -3 / t p := by
  unfold divg radial
  simp only [pd_fun_neg, pd_tx (differentiableAt_const 0) hp.diff_n, pd_const]
  rw [Fin.sum_univ_succ]
  simp [pd, hp.fderiv_n, sp_single_succ, t]
  ring

lemma hardy_sign (hp : Inside p) {w : Cost} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/4)
    (hw : w.HardyOk z) :
    let B := (hardyWt w).val
    grad B p ⬝ᵥ radial p + B p * divg radial p + z * (B p / Q p) ≤ 0 := by
  intro B
  have hB : 0 < B p := (hardyWt w).val_pos hp (inv_pos.mpr (pow_pos hw.pos 2))
  have h : -(2*w.β) * (2*(1-θ p)) - 3*θ p + z ≤ 0 := by
    rarith [mul_le_mul_of_nonneg_right hw.Q_lower (sub_nonneg.mpr (θ_le p)),
      mul_le_mul_of_nonneg_right hz' hp.θ_pos.le, hz, hp.θ_pos]
  unfold B
  rw [Cost.slope _ hp, radial_time, mul_zero, zero_add, dot_radial hp, divg_radial hp,
    show -3/t p = -3*θ p/Q p from
      (div_eq_div_iff hp.t_pos.ne' hp.Q_pos.ne').mpr (by rw [← t_mul_θ]; ring)]
  change B p * (-(2*w.β) / _ * _) + _ + _ ≤ _
  rarith [mul_nonpos_of_nonneg_of_nonpos (div_pos hB hp.Q_pos).le h]

end

/-! ## Current packets

The dissipation `bulk` already includes volume weight, i.e. it denotes
`ω D` in the notation of the note.
-/

structure Packet where
  field : V 4 → V 4
  bulk : V 4 → ℝ
  err : V 4 → ℝ

def wavePacket (m : Mode) (A : V 4 → Mat 4 4) (w : Cost) (u : V 4 → ℝ) : Packet :=
  let B := (waveWt m w).val
  let C := current m A u
  let f := fun p => B p • C p
  ⟨f, fun p => (ν p ⬝ᵥ f p) / Q p, fun p => B p * divg C p⟩

def hardyPacket (w : Cost) (u : V 4 → ℝ) : Packet :=
  let B := (hardyWt w).val
  ⟨fun p => (u p * u p) • (B p • radial p),
    fun p => u p ^ 2 * (B p / Q p),
    fun p => 2 * u p * B p * (grad u p ⬝ᵥ radial p)⟩

structure Balance (P : Packet) (p : V 4) (z : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 P.field p
  slice : 0 ≤ P.field p 0
  bulk : 0 ≤ P.bulk p
  div : divg P.field p + z / t p * P.field p 0 + z * P.bulk p ≤ P.err p

structure Base (z : Hy ℝ) (p : Hy (V 4)) : Prop where
  good : Good p
  pos : Ev (0 < z)
  small : z ≺ 1

lemma Base.quarter (h : Base z p) : Ev (z ≤ 1/4) := by ugrow [h.small]
lemma Base.vol (h : Base z p) : Ev (0 < volWt p) := h.good.ev.mono fun hp => volWt_pos hp

lemma Base.geo (h : Base z p) :
    Ev (0 < t p) ∧ Ev (0 < Q p) ∧ Ev (0 < θ p) ∧ θ p ≲ 1 ∧ t p * θ p ≐ Q p :=
  ⟨h.good.t_pos, h.good.Q_pos, h.good.θ_pos, h.good.θ_bound,
    by ugrow [show Ev (t p * θ p = Q p) from .of_forall (t_mul_θ _)]⟩

lemma b_radial (hp : Good p) : ‖radial p‖ ≲ 1 := by
  refine (b_split (show Ev (radial p = ν p + (-1:ℝ) • dt) from
    .of_forall (by intro; rw [radial_eq, neg_one_smul]; rfl))).trans ?_
  ugrow [b_ν hp]

variable {A : Hy (V 4 → Mat 4 4)} {w : Hy Cost} {u : Hy (V 4 → ℝ)} {l : Hy ℝ}

structure Site (m : Mode) (z : Hy ℝ) (p : Hy (V 4)) (A : Hy (V 4 → Mat 4 4)) :
    Prop extends Base z p where
  coeff : Coeff m z p A
  symm : Ev (∀ᶠ y in 𝓝 p, (A y).IsSymm)
  smooth : Ev (ContDiffAt ℝ 1 A p)

lemma Site.frame (h : Site m z p A) : Frame m z p (A p) :=
  ⟨h.good,h.symm.mono fun h' => h'.self_of_nhds,h.coeff.val,h.pos,h.small⟩

structure Wave (m : Mode) (z : Hy ℝ) (p : Hy (V 4)) (A : Hy (V 4 → Mat 4 4))
    (w : Hy Cost) (u : Hy (V 4 → ℝ)) : Prop extends Site m z p A where
  cost : Ev (w.WaveOk m z)
  reg : Ev (ContDiffAt ℝ 2 u p)

structure Hardy (z : Hy ℝ) (p : Hy (V 4)) (w : Hy Cost) (u : Hy (V 4 → ℝ)) :
    Prop extends Base z p where
  cost : Ev (w.HardyOk z)
  reg : Ev (ContDiffAt ℝ 1 u p)

lemma hardy_zero (w : Cost) (u : V 4 → ℝ) (p : V 4) : (hardyPacket w u).field p 0 = 0 := by
  simp [hardyPacket, radial_time]

namespace Hardy

variable (h : Hardy z p w u)
include h

lemma wt_pos : Ev (0 < (hardyWt w).val p) := by
  filter_upwards [h.cost,h.good.ev] with _ hc hp
  exact (hardyWt w).val_pos hp (inv_pos.mpr (pow_pos hc.pos _))

lemma balance : Ev (Balance (hardyPacket w u) p z) := by
  filter_upwards [h.cost,h.good.ev,h.reg,h.pos,h.quarter,h.wt_pos]
    with _ hc hp hu hz hz' hb
  have hg := (hardyWt w).cd hp
  have hr := cd_radial hp
  refine ⟨(hu.mul hu).smul (hg.smul hr), (hardy_zero ..).ge,
    mul_nonneg (sq_nonneg _) (div_nonneg hb.le hp.Q_pos.le), ?_⟩
  rw [hardy_zero, mul_zero, add_zero]
  simp only [hardyPacket]
  have dg := hg.differentiableAt (by simp)
  have dr := hr.differentiableAt (by simp)
  have du := hu.differentiableAt (by simp)
  rw [divg_smul (du.fun_mul du) (dg.fun_smul dr), divg_smul dg dr, dotProduct_smul,
    grad_dot (fun p => u p * u p), fderiv_fun_mul du du]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ← grad_dot]
  have hs := hardy_sign hp hz hz' hc
  dsimp only at hs
  rarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u p)) hs]

lemma wall {N : Hy (V 4)} (hN : Ev (N ⬝ᵥ radial p ≤ 0)) :
    Ev (N ⬝ᵥ (hardyPacket w u).field p ≤ 0) := by
  filter_upwards [hN,h.wt_pos] with _ hn hb
  simp only [hardyPacket, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos hb.le hn)

lemma wt :
    Ev (0 < w.val p) ∧ (hardyWt w).val p ≐ volWt p * Q p / w.val p ^ 2 := by
  exact ⟨(h.good.ev.and h.cost).mono fun h' => w.val_pos h'.1 h'.2.pos,
    by ugrow [h.good.ev.mono fun hp => hardyWt_eq hp w]⟩

lemma value (hl : (hardyPacket w u).bulk p ≲ volWt p * l^2) :
    u p ≲ l * w.val p := by
  simp only [hardyPacket] at hl
  ugrow [hl, h.vol, h.wt, h.good.Q_pos]

lemma err (hl : (hardyPacket w u).bulk p ≲ volWt p * l^2)
    (hs : ∀ i, pd i u p ≲ l * z^3 * w.val p / Q p) :
    (hardyPacket w u).err p ≲ z^3 * volWt p * l^2 := by
  have hg : ‖grad u p‖ ≲ l * z^3 * w.val p / Q p := b_pi hs
  simp only [hardyPacket]
  ugrow [hg, h.wt, h.value hl, b_dot (grad u p) (radial p), b_radial h.good]

lemma edge (hd : u p ≲ z^3 * w.val p) :
    grad Q p ⬝ᵥ (hardyPacket w u).field p ≲ z^6 * volWt p * Q p := by
  simp only [hardyPacket, dotProduct_smul, smul_eq_mul]
  ugrow [h.wt, hd, h.good.ev.mono (fun hp => dot_radial hp), h.good.θ_bound]

end Hardy

namespace Wave

variable (h : Wave m z p A w u)
include h

lemma qp : Ev (0 < q m p) := h.good.ev.mono fun hp => q_pos hp _

lemma wt_pos : Ev (0 < (waveWt m w).val p) := by
  filter_upwards [h.cost,h.good.ev] with _ hc hp
  exact (waveWt m w).val_pos hp (inv_pos.mpr (pow_pos hc.pos _))

lemma wt :
    Ev (0 < w.val p) ∧
    (waveWt m w).val p ≐ t p * volWt p / (q m p * w.val p ^ 2) :=
  ⟨(h.good.ev.and h.cost).mono fun h' => w.val_pos h'.1 h'.2.pos,
    by ugrow [h.good.ev.mono fun hp => waveWt_eq hp m w]⟩

lemma head : Ev (0 ≤ current m A u p 0) := h.frame.positive_time ..

lemma tilt : Ev (((1-z^2)/2 * θ p) * current m A u p 0 ≤ ν p ⬝ᵥ current m A u p) :=
  h.frame.tilt ..

lemma flux_pos : Ev (0 ≤ ν p ⬝ᵥ current m A u p) :=
  (h.frame.bulk ..).1

lemma balance : Ev (Balance (wavePacket m A w u) p z) := by
  filter_upwards [h.reg,h.smooth,h.cost,h.good.ev,h.pos,h.quarter,
    h.wt_pos,h.head,h.tilt,h.flux_pos] with _ hu ha hc hp hz hz' hb hh ht hf
  have hg := (waveWt m w).cd hp
  have hr := cd_current m hp hu ha
  refine ⟨hg.smul hr, mul_nonneg hb.le hh, div_nonneg ?_ hp.Q_pos.le, ?_⟩
  · rw [dotProduct_smul]
    exact mul_nonneg hb.le hf
  · simp only [wavePacket]
    rw [divg_smul (hg.differentiableAt (by simp)) (hr.differentiableAt (by simp)),
      add_comm (grad _ p ⬝ᵥ _), add_assoc, add_assoc, add_le_iff_nonpos_right, ← add_assoc]
    exact wave_sign hp hz hz' hc hh ht

lemma wall {N : Hy (V 4)} (hN : Ev (outflow (A p) N)) :
    Ev (N ⬝ᵥ (wavePacket m A w u).field p ≤ 0) := by
  have hc : Ev (N ⬝ᵥ current m A u p ≤ 0) := h.frame.wall_flux _ _ _ hN
  filter_upwards [hc,h.wt_pos] with _ hc hb
  rw [wavePacket, dotProduct_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hb.le hc

omit h in
lemma b_grad : ‖grad u p‖ ≲ ‖D m u p‖ + |twist m u p| := by
  refine (b_split (show Ev (grad u p = D m u p + (-twist m u p) • dt)
    from .of_forall (by intro; rw [D, neg_smul, add_neg_cancel_right]))).trans ?_
  ugrow []

lemma slice :
    t p * volWt p * (‖grad u p‖ / w.val p)^2 ≲ (wavePacket m A w u).field p 0 := by
  simp only [wavePacket, Pi.smul_apply, smul_eq_mul, current]
  ugrow [h.frame.slice_coercive (D m u p) (twist m u p),
    b_grad (u := u) (m := m) (p := p), h.wt, h.qp]

end Wave

/-- Whole suite of controls in the bulk. -/
structure Level (m : Mode) (p : Hy (V 4)) (u : Hy (V 4 → ℝ)) (a : Hy ℝ) : Prop where
  clock : D m u p 0 ≲ a
  side : ‖rest p (D m u p)‖ ≲ √(θ p) * a
  val : twist m u p ≲ √(θ p) * a
  scale : D m u p ⬝ᵥ Y m p ≲ q m p * a

lemma rest_succ (m : Mode) (u : V 4 → ℝ) (p : V 4) (i : Fin 3) :
    rest p (D m u p) i.succ = X i u p + twist m u p * n p i := by
  simp [rest, ν_succ, D, grad, dt, X]
  ring

lemma Level.gradient {a : Hy ℝ} (h : Level m p u a) (hp : Good p) :
    ‖grad u p‖ ≲ a := by
  refine (Wave.b_grad (m := m)).trans ?_
  ugrow [h.side, h.val, h.clock, b_v hp (D m u p), hp.θ_bound]

lemma Level.good_der {a : Hy ℝ} (h : Level m p u a) (hp : Good p) (i : Fin 3) :
    X i u p ≲ √(θ p) * a := by
  have he : Ev (rest p (D m u p) i.succ = X i u p + twist m u p * n p i) :=
    .of_forall (rest_succ ..)
  ugrow [he, b_apply (rest p (D m u p)) i.succ, h.side, h.val, b_apply (n p) i, hp.n_bound]

def size (m : Mode) (p : V 4) (u : V 4 → ℝ) :=
  twist m u p ^ 2 + sqn p (D m u p) +
    θ p * ((D m u p ⬝ᵥ Y m p) / q m p)^2

lemma level_iff {a : Hy ℝ} (hp : Good p) :
    Level m p u a ↔ size m p u ≲ θ p * a^2 := by
  have hq := hp.ev.mono fun hp => q_pos hp m
  have ht := hp.θ_pos
  unfold size sqn
  constructor
  · rintro ⟨hc,hs,hv,hy⟩; ugrow [hc,hs,hv,hy,hq,ht]
  · intro h
    constructor <;> ugrow [h,hq,ht]

lemma Wave.flux_size (h : Wave m z p A w u) :
    ν p ⬝ᵥ current m A u p ≐ q m p * size m p u :=
  (h.frame.bulk ..).2

lemma Wave.level (h : Wave m z p A w u) :
    (wavePacket m A w u).bulk p ≲ volWt p * l^2 ↔ Level m p u (l * w.val p) := by
  rw [level_iff h.good]
  simp only [wavePacket, dotProduct_smul, smul_eq_mul]
  constructor <;> intro h' <;> ugrow [h', h.flux_size, h.wt, h.qp, h.geo, h.vol]

variable {d : Hy ℝ}

lemma D_scale (p : V 4) (u : V 4 → ℝ) :
    D .leg u p ⬝ᵥ Y .leg p = Z 0 u p + twist .leg u p * t p := by
  rw [D, add_dotProduct, grad_dot, smul_dotProduct, dt_dot]; rfl

lemma WaveData.level (hd : WaveData m z p d u) (hp : Good p)
    (he : m = .leg ∨ Ev (nearEdge p)) : Level m p u (z^3 * d) := by
  have hr : t p * θ p ≐ Q p := by ugrow [show Ev (t p * θ p = Q p) from .of_forall (t_mul_θ _)]
  have hv : twist m u p ≲ θ p * (z^3 * d) := by
    cases m
    · simp only [twist]; ugrow []
    · simp only [twist]
      ugrow [hr, hd.val rfl]
  have hc : D m u p 0 ≲ z^3 * d := by
    simp only [D, Pi.add_apply, Pi.smul_apply, dt_zero, smul_eq_mul, grad]
    ugrow [hd.der 0, hv, hp.θ_bound]
  have hv' : twist m u p ≲ √(θ p) * (z^3 * d) := by ugrow [hv,hp.θ_pos,hp.θ_bound]
  refine ⟨hc,b_pi ?_,hv',?_⟩
  · intro i; cases i using Fin.cases
    · simp only [rest_zero]; ugrow []
    · rename_i i
      simp only [rest_succ]
      ugrow [hd.good he i,hv',hp.n_bound,b_apply (n p) i]
  · cases m
    · simpa only [Y, q, dot_dt, one_mul] using hc
    · simp only [D_scale, q]; ugrow [hd.scale rfl, hr, hv]

lemma Wave.tilt_bd (h : Wave m z p A w u) :
    θ p * (wavePacket m A w u).field p 0 ≲ (wavePacket m A w u).bulk p * Q p := by
  have ht := h.frame.tilt_bound (D m u p) (twist m u p)
  simp only [wavePacket, Pi.smul_apply, dotProduct_smul, smul_eq_mul, current]
  ugrow [ht,h.good.Q_pos]

lemma Wave.edge (h : Wave m z p A w u) (he : Ev (nearEdge p))
    (hd : WaveData m z p (w.val p) u) :
    grad Q p ⬝ᵥ (wavePacket m A w u).field p ≲ z^6 * volWt p * Q p := by
  have hb := h.level.mpr (hd.level h.good (.inr he))
  let P : Hy Packet := wavePacket m A w u
  have hf : (ν p ⬝ᵥ P.field p) / Q p ≲ volWt p * (z^3)^2 := hb
  ugrow [hb,hf,h.good.Q_pos,h.tilt_bd,h.good.ev.mono fun hp => dot_Q hp (P.field p)]

lemma Wave.initial (h : Wave m z p A w u) (hd : WaveData m z p (w.val p) u) :
    (wavePacket m A w u).field p 0 ≲ z^6 * volWt p * t p := by
  cases m
  · have hs := h.frame.wide_upper (grad u p) 0
    have hw := h.wt
    have hg : ‖grad u p‖ ≲ z^3 * w.val p := b_pi hd.der
    simp only [q] at hw
    simp only [wavePacket, Pi.smul_apply, smul_eq_mul, current, Y, D, twist, zero_smul, add_zero]
    ugrow [hw,hg,hs]
  · ugrow [h.level.mpr (hd.level h.good (.inl rfl)),h.tilt_bd,h.geo]

/-! ## Error estimate in wave packet divergence -/

namespace Site

variable (h : Site m z p A)
include h

lemma entry : A p 0 0 + 1 ≲ z^3 := by
  have he := (b_entry (A p - eta 4) 0 0).trans h.coeff.val.size
  simpa [eta] using he

lemma drag_est {v : Hy (V 4)} (hv : v 0 ≲ d) (hr : ‖rest p v‖ ≲ √(θ p) * d) :
    drag A p v ≲ z^3 * d / t p := by
  have he : Ev (drag A p (rest p v) = drag A p v + v 0 * drag A p (η p)) := .of_forall (by
    intro
    simp only [rest, ν, smul_neg, sub_neg_eq_add, drag, mulVec_add, mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum])
  have hd : drag A p (η p) ≲ z^3 / t p := h.coeff.div_est
  have hj : drag A p (rest p v) ≲ z^3 * d / t p := by
    unfold drag
    refine .sum fun i _ => ((b_apply _ i).trans (b_mv ..)).trans ?_
    ugrow [h.coeff.der i,hr]
  ugrow [he,hv,hd,hj]

lemma pd_symm (i : Fin 4) : Ev ((pd i A p).IsSymm) := by
  filter_upwards [h.symm,h.smooth] with _ hs hc
  have he : (fun p => (A p)ᵀ) =ᶠ[𝓝 p] A := hs
  have hd := he.pd_eq (i := i)
  rw [pd_matrix_transpose (hc.differentiableAt (by simp))] at hd
  exact hd

lemma change_est {v : Hy (V 4)} (hv : v 0 ≲ d) (hr : ‖rest p v‖ ≲ √(θ p) * d) :
    bil (changeA m A p) v v ≲ z^3 * (q m p / t p) * d^2 := by
  cases m
  · simp only [changeA, Y, dt, q, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine (quad_bound (h.pd_symm 0) p v).trans ?_
    simp only [bil_ν_eq]
    ugrow [h.coeff.der 0,h.coeff.two 0,hv,hr,h.geo,
      b_mv (pd 0 A p) (ν p), b_ν h.good]
  · have hs : Ev ((changeA .leg A p).IsSymm) := by
      refine (eventually_all.mpr h.pd_symm).mono fun _ h' => ?_
      unfold Matrix.IsSymm changeA
      rw [transpose_sum]
      exact Finset.sum_congr rfl fun i _ => (h' i).smul _
    simp only [changeA, Y, id_eq, ← fderiv_apply_eq_sum_pd, q] at hs ⊢
    change bil (Z 0 A p) v v ≲ _
    refine (h.coeff.scale.quad hs h.good v (by simp)).trans ?_
    unfold sqn
    ugrow [hr,hv,h.geo]

end Site

lemma Wave.divg_bound (h : Wave m z p A w u) (hl : Level m p u d)
    (hs : wavePrincipal (A p) u p ≲ z^3 * d / t p) :
    divg (current m A u) p ≲ z^3 * (q m p / t p) * d^2 := by
  have he := (((h.good.ev.and h.reg).and h.smooth).and h.frame.symm).mono fun h' =>
    divg_current m h'.1.1.1 h'.1.1.2 (h'.1.2.differentiableAt (by simp)) h'.2
  have hf : factor m p ≲ (t p)⁻¹ := by cases m <;> simp only [factor] <;> ugrow []
  have ha : 2 * factor m p * twist m u p * (A p 0 0 + 1) ≲ z^3 * d / t p := by
    ugrow [hf,hl.val,h.good.θ_bound,h.entry]
  ugrow [ha,he,hs,h.drag_est hl.clock hl.side,hl.scale,h.change_est hl.clock hl.side]

lemma Wave.err (h : Wave m z p A w u) (hl : Level m p u (l * w.val p))
    (hs : wavePrincipal (A p) u p ≲ l * z^3 * w.val p / t p) :
    (wavePacket m A w u).err p ≲ z^3 * volWt p * l^2 := by
  have hg := h.divg_bound hl (by ugrow [hs])
  simp only [wavePacket]
  ugrow [hg,h.wt]

/-! ## Total current -/

section
variable {ι : Type} [Fintype ι]

lemma divg_sum (K : ι → V 4 → V 4) {p : V 4} (h : ∀ i, DifferentiableAt ℝ (K i) p) :
    divg (fun q => ∑ i, K i q) p = ∑ i, divg (K i) p := by
  simp only [divg, pd_fun_sum (fun i _ => h i), Finset.sum_apply]
  rw [Finset.sum_comm]

def total (P : ι → Packet) : Packet where
  field p := ∑ i, (P i).field p
  bulk p := ∑ i, (P i).bulk p
  err p := ∑ i, (P i).err p

lemma balance_total {P : ι → Packet} {p : V 4} {z : ℝ} (h : ∀ i, Balance (P i) p z) :
    Balance (total P) p z := by
  unfold total
  constructor <;> dsimp only
  · exact ContDiffAt.sum fun i _ => (h i).smooth
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => (h i).slice
  · exact Finset.sum_nonneg fun i _ => (h i).bulk
  · rw [Finset.sum_apply, divg_sum _ (fun i => (h i).smooth.differentiableAt (by simp)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).div

end

def Word (N : ℕ) := {I : List (Fin 4) // I.length ≤ N}

instance (N : ℕ) : Finite (Word N) := (List.finite_length_le ..).to_subtype

instance (N : ℕ) : Fintype (Word N) := Fintype.ofFinite _

abbrev Slot (ι ρ : Type) (N : ℕ) := (ι ⊕ ρ) × Word N

variable {ι ρ : Type} {N : ℕ}

def packet (m : Mode) (s : System ι ρ) (N : ℕ) : Slot ι ρ N → Packet
  | (.inl i,I) => wavePacket m s.A (s.waveCost i) (Zpow I.1 (s.wave i))
  | (.inr i,I) => hardyPacket (s.hardyCost i) (Zpow I.1 (s.hardy i))

lemma Regular.reg_word {s : System ι ρ} {p : V 4} (h : Regular s N p) (i : ι)
    (I : List (Fin 4)) (hI : I.length ≤ N) : ContDiffAt ℝ 2 (Zpow I (s.wave i)) p := by
  simpa using cd_Zpow (l := 2) (h.wave i) I (by omega)

def systemTotal [Fintype ι] [Fintype ρ] (m : Mode) (s : System ι ρ) (N : ℕ) :=
  total (packet m s N)

def K [Fintype ι] [Fintype ρ] (m : Mode) (s : System ι ρ) (N : ℕ) :=
  (systemTotal m s N).field

structure Active (m : Mode) (s : Hy (System ι ρ)) (N : ℕ) (p : Hy (V 4)) : Prop where
  valid : Valid s N m
  here : Ev (s.slab.here p)
  response : Response s N m p

def System.rate (s : System ι ρ) (p : V 4) := s.σ (t p)

namespace Active

variable {s : Hy (System ι ρ)} (h : Active m s N p)
include h

lemma regular : Ev (Regular s N p) :=
  (h.valid.regular.and h.here).mono fun g => g.1 p g.2

lemma site : Site m (s.rate p) p s.A where
  good := h.here.mono fun hp => hp.1.inside
  pos := (h.valid.weights.and h.here).mono fun g => (g.1 _ g.2.1.1).1
  small := (h.valid.small (h.here.mono fun hp => hp.1.1)).1
  coeff := h.response.coeff
  symm := h.regular.mono fun g => g.symm
  smooth := h.regular.mono fun g => g.coeff

lemma wave (i : ι) (I : Word N) :
    Wave m (s.rate p) p s.A (s.waveCost i) (Zpow I.1 (s.wave i)) :=
  ⟨h.site,(h.valid.weights.and h.here).mono (fun g => (g.1 _ g.2.1.1).2.1 i),
    h.regular.mono fun g => g.reg_word _ _ I.2⟩

lemma hardy (i : ρ) (I : Word N) :
    Hardy (s.rate p) p (s.hardyCost i) (Zpow I.1 (s.hardy i)) :=
  ⟨h.site.toBase,(h.valid.weights.and h.here).mono (fun g => (g.1 _ g.2.1.1).2.2 i),
    h.regular.mono fun g => by
      simpa using cd_Zpow (l := 1) (g.hardy i) I.1 (by have := I.2; omega)⟩

variable [Fintype ι] [Fintype ρ]

lemma all_balanced : Ev (∀ i, Balance (packet m s N i) p (s.rate p)) := by
  refine eventually_all.mpr ?_
  rintro ⟨(i|i),I⟩
  · exact (h.wave i I).balance
  · exact (h.hardy i I).balance

lemma balance : Ev (Balance (systemTotal m s N) p (s.rate p)) :=
  h.all_balanced.mono fun g => balance_total g

lemma smooth : Ev (ContDiffAt ℝ 1 (K m s N) p) := h.balance.mono fun g => g.smooth

lemma slice : Ev (0 ≤ K m s N p 0) := h.balance.mono fun g => g.slice

lemma slice_wave (i : ι) (I : List (Fin 4)) (hI : I.length ≤ N) :
    t p * volWt p * (‖grad (Zpow I (s.wave i)) p‖ / s.d i p)^2 ≲ K m s N p 0 := by
  let j : Slot ι ρ N := (.inl i, ⟨I,hI⟩)
  have : (packet m s N j).field p 0 ≲ K m s N p 0 :=
    .of_le (h.all_balanced.mono fun g => (g j).slice)
      (h.all_balanced.mono fun g => by
        simp only [K, systemTotal, total, Finset.sum_apply]
        exact Finset.single_le_sum (fun i _ => (g i).slice) (Finset.mem_univ j))
  exact (h.wave i ⟨I,hI⟩).slice.trans this

lemma initial (he : Ev (t p = s.slab.a)) :
    K m s N p 0 ≲ (s.rate p)^6 * volWt p * t p := by
  simp only [K, systemTotal, total, Finset.sum_apply]
  refine .sum ?_
  rintro ⟨(i|i),I⟩ -
  · exact (h.wave i I).initial (h.valid.wave h.here (he.mono fun g => .inl g) _ _ I.2)
  · simp only [packet, hardy_zero]
    exact .zero

lemma edge (he : Ev (nearEdge p)) :
    grad Q p ⬝ᵥ K m s N p ≲ (s.rate p)^6 * volWt p * Q p := by
  simp only [K, systemTotal, total, dotProduct_sum]
  refine .sum ?_
  rintro ⟨(i|i),I⟩ -
  · exact (h.wave i I).edge he (h.valid.wave h.here (he.mono fun g => .inr g) _ _ I.2)
  · exact (h.hardy i I).edge (h.valid.hardy h.here he _ _ I.2)

lemma wall (hw : Ev (s.slab.φ p ≤ 1)) : Ev (grad s.slab.φ p ⬝ᵥ K m s N p ≤ 0) := by
  suffices g : Ev (∀ i, grad s.slab.φ p ⬝ᵥ (packet m s N i).field p ≤ 0) by
    simp only [K, systemTotal, total, dotProduct_sum]
    exact g.mono fun hg => Finset.sum_nonpos fun i _ => hg i
  refine eventually_all.mpr ?_
  rintro ⟨(i|i),I⟩
  · exact (h.wave i I).wall (((h.valid.wall.and h.here).and hw).mono fun g =>
      g.1.1 p g.1.2 g.2)
  · apply (h.hardy i I).wall
    obtain ⟨c,hc,he⟩ := h.valid.sector.lower
    filter_upwards [he,h.here,hw] with _ he hp hw
    rw [radial, dotProduct_neg, neg_nonpos]
    exact nonneg_of_mul_nonneg_right (hc.le.trans (he p hp hw)) hp.1.inside.Q_pos

lemma err_aux (hl : Ev (1 ≤ l)) (hb : (systemTotal m s N).bulk p ≲ volWt p * l^2) :
    (systemTotal m s N).err p ≲ (s.rate p)^3 * volWt p * l^2 := by
  have he (j : Slot ι ρ N) : (packet m s N j).bulk p ≲ volWt p * l^2 :=
    Bound.trans (.of_le (h.all_balanced.mono fun g => (g j).bulk)
      (h.all_balanced.mono fun g =>
        Finset.single_le_sum (fun i _ => (g i).bulk) (Finset.mem_univ j)))
      hb
  have hw i I := (h.wave i I).level.mp (he (.inl i,I))
  have high : High s N p l := by
    refine ⟨hl,fun i I hi a => ?_,fun i I hi a => ?_,fun i I hi => ?_⟩
    · exact (b_apply _ a).trans ((hw i ⟨I,hi⟩).gradient h.site.good)
    · exact ((hw i ⟨I,hi⟩).good_der h.site.good a).trans (by unfold System.d; ugrow [])
    · exact (h.hardy i ⟨I,hi⟩).value (he (.inr i, ⟨I,hi⟩))
  refine Bound.sum (s := Finset.univ) ?_
  rintro ⟨(i|i),I⟩ -
  · exact (h.wave i I).err (hw i I) (h.response.wave high i I.1 I.2)
  · exact (h.hardy i I).err (he (.inr i,I)) (h.response.hardy high i I.1 I.2)

lemma err :
    (systemTotal m s N).err p ≲ (s.rate p)^3 * (volWt p + (systemTotal m s N).bulk p) := by
  have hv := h.site.vol
  have hb := h.balance.mono fun g => g.bulk
  refine (h.err_aux (l := √(1 + (systemTotal m s N).bulk p / volWt p)) ?_ ?_).trans ?_
  · ugrow [hv,hb]
  · ugrow [hv,hb]
  · ugrow [hv,hb]

/-- The positive part of the damped divergence is small enough
to integrate. -/
lemma divergence :
    max 0 (divg (K m s N) p + s.rate p / t p * K m s N p 0) ≲
      (s.rate p)^3 * volWt p := by
  rcases ev_or.mp (.of_forall (le_total (divg (K m s N) p + s.rate p / t p * K m s N p 0) 0))
    with hd|hd
  · have := hd.mono fun h' => max_eq_left h'
    ugrow [this]
  · have he := hd.mono fun h' => max_eq_right h'
    have hh := h.balance.mono fun g => g.div
    unfold K at *
    ugrow [hd,he,hh,h.err,h.site.pos,h.site.vol,h.site.small,h.balance.mono fun g => g.bulk]

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Energy
