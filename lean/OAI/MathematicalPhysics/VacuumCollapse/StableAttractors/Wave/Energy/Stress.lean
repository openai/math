module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Stress tensor multiplier

The common algebra behind our local energy and our torus-scale energy. We use
the time conormal multiplier: with `h = p.ell` (the *negative* inverse metric
of our normalized geometry) and `T = h dt`, and a first jet `y = (z, β)`, the current is
`T z² + 2 β(T) h β - T h(β,β)`.
It's future causal and the time component is positive definite in `y`. This file gives
coercivity and bounds, and the pointwise stress identity, applicable even to "fake"
jets (independent velocity).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stress

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Est PD Price TensRing

/-- Jet slots: value or first derivative (time slot = independent velocity). -/
abbrev Key := Option (Fin 4)

abbrev Form := Key → Key → ℝ

def form (k : Form) (y z : Key → ℝ) : ℝ :=
  ∑ a, ∑ b, k a b * y a * z b

def T (p : WP) : X 4 := fun μ => p.ell μ 0

/-- Current components are bilinear forms in the jet inputs. -/
def K (p : WP) (μ : Fin 4) : Form
  | none, none => T p μ
  | some α, some β => T p α * p.ell μ β + T p β * p.ell μ α - T p μ * p.ell α β
  | none, some _ => 0
  | some _, none => 0

/-- Current for one real field. -/
def J (p : WP) (y : Key → ℝ) : X 4 := fun μ => form (K p μ) y y

/-- Covector part of the jet. -/
def β (y : Key → ℝ) : X 4 := y ∘ some

/-- Normal velocity = covector applied to the multiplier. -/
def mom (p : WP) (y : Key → ℝ) : ℝ := T p ⬝ᵥ β y

variable (p : WP)

theorem ell₀₀ : p.ell 0 0 = 1 := rfl

theorem ell₀ (i : Fin 3) : p.ell 0 i.succ = -p.d i := rfl

theorem ell₁ (i : Fin 3) : p.ell i.succ 0 = -p.d i := rfl

theorem ell₂ (i j : Fin 3) : p.ell i.succ j.succ = -p.c i j := rfl

theorem T₀ : T p 0 = 1 := ell₀₀ p

theorem T₁ (i : Fin 3) : T p i.succ = -p.d i := ell₁ p i

variable (y z : Key → ℝ)

theorem form_K (μ : Fin 4) :
    form (K p μ) y z = T p μ * y none * z none +
      ∑ α, ∑ b,
        (T p α * p.ell μ b + T p b * p.ell μ α - T p μ * p.ell α b) * β y α * β z b := by
  simp only [form, K, Fintype.sum_option, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, β, Function.comp_apply]

theorem J_eq (μ : Fin 4) :
    J p y μ = T p μ * (y none) ^ 2 +
      2 * mom p y * p.ell.mv (β y) μ -
      T p μ * p.ell.bil (β y) (β y) := by
  rw [J, form_K]
  unfold mom dotProduct Mat.mv Mat.bil
  tens_ring

theorem mv_zero : p.ell.mv (β y) 0 = mom p y := by
  simp only [mom, Mat.mv, dotProduct, Fin.sum_univ_succ, T₀, T₁, ell₀, ell₀₀]

/-- Sum-of-squares formula. -/
theorem density :
    J p y 0 = (y none) ^ 2 + mom p y ^ 2 + p.quad (β y).tail := by
  rw [J_eq, T₀, p.bil_ell, ← p.mv_zero, mv_zero]
  ring

theorem J_vec :
    J p y = ((y none) ^ 2 - p.ell.bil (β y) (β y)) • T p +
      (2 * mom p y) • p.ell.mv (β y) := by
  funext μ
  rw [J_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

variable {p} {g : Mat 4}

theorem bil_ell (hg : g.IsMetric) (hi : g.inv = -p.ell) (x v : X 4) :
    g.bil x (p.ell.mv v) = -(x ⬝ᵥ v) := by
  rw [← neg_eq_iff_eq_neg.mpr hi, Mat.neg_mv, Mat.bil_neg_right,
    hg.bil_inv_mv_right]

theorem bil_T (hg : g.IsMetric) (hi : g.inv = -p.ell) (x : X 4) :
    g.bil x (T p) = -x 0 := by
  have : T p = p.ell.mv dtCov := by
    funext μ
    change p.ell μ 0 = p.ell μ ⬝ᵥ dtCov
    simp [dtCov]
  rw [this, bil_ell hg hi]
  simp [dtCov]

theorem timelike (hg : g.IsMetric) (hi : g.inv = -p.ell) :
    Timelike g dtCov (T p) := by
  constructor
  · rw [bil_T hg hi, T₀]; exact neg_one_lt_zero
  · simp [dtCov, T₀]

/-- Manifest causality. -/
theorem bil_J (hg : g.IsMetric) (hi : g.inv = -p.ell) :
    g.bil (J p y) (J p y) = -((y none) ^ 2 - p.ell.bil (β y) (β y)) ^ 2 -
      4 * mom p y ^ 2 * (y none) ^ 2 := by
  have h : p.ell.mv (β y) ⬝ᵥ β y = p.ell.bil (β y) (β y) := by
    rw [dotProduct_comm, Mat.bil_eq_dot]
  rw [J_vec]
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right]
  simp only [bil_T hg hi, bil_ell hg hi, T₀, mv_zero, h, smul_eq_mul]
  unfold mom
  ring

theorem density_nonneg (hp : p.Good) : 0 ≤ J p y 0 := by
  rw [density]
  exact add_nonneg (by positivity) (hp.quad_nonneg _)

theorem future (hp : p.Good) (hg : g.IsMetric) (hi : g.inv = -p.ell) :
    Future g dtCov (J p y) := by
  constructor
  · rw [bil_J y hg hi]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans (by positivity))
  · simpa [dtCov] using density_nonneg y hp

theorem K_symm (hp : p.Good) (μ : Fin 4) (a b : Key) : K p μ a b = K p μ b a := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · rename_i α β
    simp only [K]
    rw [add_comm, hp.ell_symm α β]

theorem form_symm (hp : p.Good) (μ : Fin 4) :
    form (K p μ) y z = form (K p μ) z y := by
  unfold form
  tens_ring [K_symm hp μ]

/-- Principal cancellation. Think of d as putative derivatives of the jet, with
the zeroth derivative here meaning derivative in the time direction. -/
theorem contraction (hp : p.Good) (d : Fin 4 → Key → ℝ)
    (hd : ∀ μ, d μ none = β y μ)
    (hs : ∀ μ ν, β (d μ) ν = β (d ν) μ) :
    ∑ μ, form (K p μ) y (d μ) =
      mom p y * (y none + ∑ μ, ∑ ν, p.ell μ ν * β (d μ) ν) := by
  simp only [form_K, hd]
  unfold mom dotProduct
  tens_ring [hs, hp.ell_symm]

/-! ## Bounds -/

theorem sum_bound {ι : Type} [Fintype ι] {f : ι → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ Fintype.card ι * a := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun i _ => h i)).trans ?_)
  simp

theorem abs_key (a : Key) : |y a| ≤ ‖y‖ := norm_le_pi_norm y a

theorem form_bound {k : Form} {m : ℝ} (hk : ∀ a b, |k a b| ≤ m) :
    |form k y z| ≤ 25 * m * ‖y‖ * ‖z‖ := by
  have hb (a b : Key) : |k a b * y a * z b| ≤ m * ‖y‖ * ‖z‖ := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg ?_ (abs_key ..) (abs_nonneg _) (norm_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg (hk ..) (abs_key ..) (abs_nonneg _) (norm_nonneg _)
  refine (sum_bound (fun a => sum_bound (hb a))).trans ?_
  have : Fintype.card Key = 5 := by simp [Key]
  rw [this]
  price only []

variable {m : ℝ}

theorem abs_c (hp : ‖p‖ ≤ m) (i j : Fin 3) : |p.c i j| ≤ m :=
  (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (le_trans (le_max_left ..) hp))

theorem abs_d (hp : ‖p‖ ≤ m) (i : Fin 3) : |p.d i| ≤ m :=
  (norm_le_pi_norm _ i).trans (le_trans (le_max_right ..) hp)

theorem abs_ell (hm : 1 ≤ m) (hp : ‖p‖ ≤ m) (μ ν : Fin 4) :
    |p.ell μ ν| ≤ m := by
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · rwa [ell₀₀, abs_one]
  · rw [ell₀, abs_neg]; exact abs_d hp _
  · rw [ell₁, abs_neg]; exact abs_d hp _
  · rw [ell₂, abs_neg]; exact abs_c hp _ _

theorem abs_T (hm : 1 ≤ m) (hp : ‖p‖ ≤ m) (μ : Fin 4) :
    |T p μ| ≤ m := abs_ell hm hp μ 0

theorem abs_K (hm : 1 ≤ m) (hp : ‖p‖ ≤ m) (μ : Fin 4) (a b : Key) :
    |K p μ a b| ≤ 3 * m ^ 2 := by
  cases a <;> cases b
  · exact (abs_T hm hp μ).trans (by price only [hm])
  · simp only [K, abs_zero]; positivity
  · simp only [K, abs_zero]; positivity
  · simp only [K]
    rename_i α β
    price only [abs_ell hm hp μ α, abs_ell hm hp μ β, abs_ell hm hp α β,
      abs_T hm hp α, abs_T hm hp β, abs_T hm hp μ]

theorem abs_J (hm : 1 ≤ m) (hp : ‖p‖ ≤ m) (μ : Fin 4) :
    |J p y μ| ≤ 75 * m ^ 2 * ‖y‖ ^ 2 := by
  refine (form_bound y y (abs_K hm hp μ)).trans ?_
  price only []

theorem abs_mom (hm : 1 ≤ m) (hp : ‖p‖ ≤ m) :
    |mom p y| ≤ 4 * (m * ‖y‖) := by
  have h (μ : Fin 4) : |T p μ * β y μ| ≤ m * ‖y‖ := by
    change |T p μ * y (some μ)| ≤ _
    price only [abs_T hm hp μ, abs_key y (some μ)]
  simpa [mom, dotProduct] using sum_bound h

theorem time_diff (hm : 1 ≤ m) (hp : ‖p‖ ≤ m) :
    |mom p y - β y 0| ≤ 3 * (m * ‖(β y).tail‖) := by
  unfold mom dotProduct
  rw [Fin.sum_univ_succ, T₀, one_mul, add_sub_cancel_left]
  have h (i : Fin 3) : |T p i.succ * β y i.succ| ≤ m * ‖(β y).tail‖ := by
    have hb : |β y i.succ| ≤ ‖(β y).tail‖ := norm_le_pi_norm (β y).tail i
    price only [abs_T hm hp i.succ, hb]
  simpa using sum_bound h

/-- Coercivity of the density. We use generous polynomial bounds. -/
theorem coercive (hg : p.Good) (hm : 1 ≤ m) (hp : ‖p‖ ≤ m)
    (hq : ∀ ξ, ‖ξ‖ ^ 2 ≤ m * p.quad ξ) :
    ‖y‖ ^ 2 ≤ 20 * m ^ 3 * J p y 0 := by
  obtain ⟨a, ha⟩ := Finite.exists_max (fun a => ‖y a‖)
  have hmax : ‖y‖ ≤ |y a| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ha
  refine (show ‖y‖ ^ 2 ≤ (y a) ^ 2 by price only [hmax]).trans ?_
  have hquad := hg.quad_nonneg (β y).tail
  have ht : ‖(β y).tail‖ ^ 2 ≤ m * J p y 0 := by
    price only [hq (β y).tail, density p y, hm]
  have h0 := density_nonneg y hg
  cases a with
  | none => price only [density p y, hquad, hm, h0]
  | some μ =>
    change (β y μ) ^ 2 ≤ _
    cases μ using Fin.cases with
    | zero =>
      have hi : (mom p y - β y 0) ^ 2 ≤ 9 * m ^ 3 * J p y 0 := by
        price only [time_diff y hm hp, ht]
      have hmom : (mom p y) ^ 2 ≤ m ^ 3 * J p y 0 := by
        price only [density p y, hm, h0, hquad]
      price! only [hi, hmom, sq_nonneg (2 * mom p y - β y 0)]
    | succ i =>
      have hb : |β y i.succ| ≤ ‖(β y).tail‖ := norm_le_pi_norm (β y).tail i
      price only [hb, ht, hm, h0]

/-! ## First derivatives -/

variable {n : ℕ} {x : X n} {i : Fin n}
variable {P : X n → WP} {Y : X n → Key → ℝ}

theorem cAt_ell (h : CAt 1 P x) (μ ν : Fin 4) :
    CAt 1 (fun x => (P x).ell μ ν) x :=
  CAt.pi_iff.mp (CAt.pi_iff.mp (((WP.cAt_ell _).lower le_top).chain h) μ) ν

theorem abs_pd_ell (h : CAt 1 P x) (hp : ‖pd i P x‖ ≤ m) (μ ν : Fin 4) :
    |pd i (fun x => (P x).ell μ ν) x| ≤ m := by
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · simp only [ell₀₀]
    pdiff
    rw [abs_zero]; exact (norm_nonneg _).trans hp
  · simp only [ell₀, WP.d]
    pdiff
    rw [abs_neg]; exact abs_d hp _
  · simp only [ell₁, WP.d]
    pdiff
    rw [abs_neg]; exact abs_d hp _
  · simp only [ell₂, WP.c]
    pdiff
    rw [abs_neg]; exact abs_c hp _ _

theorem cAt_T (h : CAt 1 P x) : CAt 1 (fun x => T (P x)) x := by
  unfold T
  est [cAt_ell h]

theorem cAt_K (h : CAt 1 P x) (μ : Fin 4) (a b : Key) :
    CAt 1 (fun x => K (P x) μ a b) x := by
  cases a <;> cases b
  · exact cAt_ell h μ 0
  · simp only [K]; est
  · simp only [K]; est
  · simp only [K, T]
    est [cAt_ell h]

theorem cAt_J (h : CAt 1 P x) (hy : CAt 1 Y x) :
    CAt 1 (fun x => J (P x) (Y x)) x := by
  unfold J form
  est [cAt_K h]

theorem abs_pd_K (h : CAt 1 P x) (hm : 1 ≤ m)
    (h₁ : ‖P x‖ ≤ m) (h₂ : ‖pd i P x‖ ≤ m)
    (μ : Fin 4) (a b : Key) :
    |pd i (fun x => K (P x) μ a b) x| ≤ 6 * m ^ 2 := by
  cases a <;> cases b
  · exact (abs_pd_ell h h₂ μ 0).trans (by price only [hm])
  · simp only [K]; pdiff; rw [abs_zero]; positivity
  · simp only [K]; pdiff; rw [abs_zero]; positivity
  · simp only [K, T]
    rename_i α β
    have d (a b) := (cAt_ell h a b).diff1
    have dm (a b c) := (d a 0).fun_mul (d b c)
    have f (a b c : Fin 4) :
        |pd i (fun x => (P x).ell a 0 * (P x).ell b c) x| ≤ 2 * m ^ 2 := by
      rw [pd_mul _ (d ..) (d ..)]
      price! only [abs_pd_ell h h₂ a 0, abs_pd_ell h h₂ b c,
        abs_ell hm h₁ a 0, abs_ell hm h₁ b c]
    rw [pd_sub _ ((dm ..).fun_add (dm ..)) (dm ..), pd_add _ (dm ..) (dm ..)]
    price! only [f α μ β, f β μ α, f μ α β]

theorem pd_form {k : X n → Form} (i : Fin n)
    (hk : CAt 1 k x) (hy : CAt 1 Y x) :
    pd i (fun x => form (k x) (Y x) (Y x)) x =
      form (pd i k x) (Y x) (Y x) +
      form (k x) (pd i Y x) (Y x) + form (k x) (Y x) (pd i Y x) := by
  unfold form
  pdiff
  tens_ring

theorem pd_J (h : CAt 1 P x) (hg : (P x).Good)
    (hy : CAt 1 Y x) (i : Fin n) (μ : Fin 4) :
    pd i (fun x => J (P x) (Y x) μ) x =
      form (pd i (fun x => K (P x) μ) x) (Y x) (Y x) +
      2 * form (K (P x) μ) (Y x) (pd i Y x) := by
  unfold J
  have hk : CAt 1 (fun x => K (P x) μ) x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => cAt_K h μ a b
  rw [pd_form _ hk hy, form_symm (pd i Y x) _ hg]
  ring

/-- The differentiated current, modulo terms with a differentiated coefficient. -/
theorem pd_J_bound (h : CAt 1 P x) (hg : (P x).Good) (hy : CAt 1 Y x)
    (hm : 1 ≤ m) (h₁ : ‖P x‖ ≤ m) (h₂ : ‖pd i P x‖ ≤ m) (μ : Fin 4) :
    |pd i (fun x => J (P x) (Y x) μ) x - 2 * form (K (P x) μ) (Y x) (pd i Y x)|
      ≤ 150 * m ^ 2 * ‖Y x‖ ^ 2 := by
  have ha (a : Key) : CAt 1 (fun x => K (P x) μ a) x :=
    contDiffAt_pi.mpr fun b => cAt_K h μ a b
  have hk : CAt 1 (fun x => K (P x) μ) x := contDiffAt_pi.mpr ha
  rw [pd_J h hg hy, add_sub_cancel_right]
  refine (form_bound (m := 6 * m ^ 2) _ _ ?_).trans (by price only [])
  intro a b
  rw [← pd_apply i hk.diff1 a, ← pd_apply i (ha a).diff1 b]
  exact abs_pd_K h hm h₁ h₂ ..

theorem form_sub (k : Form) (v : Key → ℝ) :
    form k y (z - v) = form k y z - form k y v := by
  simp only [form, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-! ## Spatial stress identity

For vector-valued fields we apply the scalar current after a linear functional.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (A : E →L[ℝ] ℝ)

def proj (v : Key → E) : Key → ℝ := A ∘ v

theorem proj_bound (ha : ‖A‖ ≤ 1) (v : Key → E) : ‖proj A v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k =>
    (A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (norm_le_pi_norm v k))

theorem proj_sub (z w : Key → E) : proj A (z - w) = proj A z - proj A w :=
  funext fun _ => A.map_sub ..

variable {f : X n → Key → E}

theorem cAt_proj (hf : CAt 1 f x) : CAt 1 (fun x => proj A (f x)) x := by
  change CAt 1 (fun x k => A (f x k)) x
  est

theorem pd_proj (i : Fin n) (hf : CAt 1 f x) :
    pd i (fun x => proj A (f x)) x = proj A (pd i f x) := by
  change pd i (fun x k => A (f x k)) x = _
  pdiff
  rfl

variable {x : X 3} {d : YData E}

/-- The expected time derivative of the jet. -/
def kick (p : WP) (d : YData E) (x : X 3) : Key → E
  | none => d.2 x
  | some μ => Fin.cases (p.spatial d x) (fun i => pd i d.2 x) μ

/-- Derivatives of the jet, assuming time evolution by the principal operator.
This array satisfies the symmetry and trace relations of second derivatives
of an exact solution—even though we only assume spatial slice data. -/
private def model (p : WP) (d : YData E) (x : X 3) : Fin 4 → Key → E :=
  Fin.cons (kick p d x) (fun i => pd i d.jet x)

section
variable (h₁ : CAt 2 d.1 x) (h₂ : CAt 1 d.2 x)
include h₁ h₂

theorem cAt_spatial_jet : CAt 1 d.jet x := by
  apply contDiffAt_pi.mpr
  intro k
  cases k with
  | none => exact h₁.lower (by decide)
  | some μ =>
    cases μ using Fin.cases with
    | zero => exact h₂
    | succ i =>
      simp only [YData.jet, Fin.cases_succ]
      exact h₁.pd i (by decide)

private theorem model_none (μ : Fin 4) :
    model p d x μ none = d.jet x (some μ) := by
  cases μ using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [model, Fin.cons_succ, ← pd_apply i (cAt_spatial_jet h₁ h₂).diff1 none]
    simp [YData.jet]

private theorem model_i0 (i : Fin 3) :
    model p d x i.succ (some 0) = pd i d.2 x := by
  rw [model, Fin.cons_succ, ← pd_apply i (cAt_spatial_jet h₁ h₂).diff1]
  rfl

private theorem model_ij (i j : Fin 3) :
    model p d x i.succ (some j.succ) = pds [i, j] d.1 x := by
  rw [model, Fin.cons_succ, ← pd_apply i (cAt_spatial_jet h₁ h₂).diff1]
  simp [YData.jet, pds]

omit h₁ h₂ in
private theorem model_0i (i : Fin 3) :
    model p d x 0 (some i.succ) = pd i d.2 x := by
  simp [model, kick]

private theorem model_symm (μ ν : Fin 4) :
    model p d x μ (some ν) = model p d x ν (some μ) := by
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · rfl
  · rw [model_0i, model_i0 h₁ h₂]
  · rw [model_i0 h₁ h₂, model_0i]
  · rw [model_ij h₁ h₂, model_ij h₁ h₂]
    exact pd_comm _ _ h₁

private theorem model_trace :
    ∑ μ, ∑ ν, p.ell μ ν * A (model p d x μ (some ν)) = 0 := by
  have he : model p d x 0 (some 0) = p.spatial d x := rfl
  simp only [Fin.sum_univ_succ (n := 3), he, model_0i, model_i0 h₁ h₂,
    model_ij h₁ h₂, ell₀₀, ell₀, ell₁, ell₂]
  simp only [WP.spatial, map_add, map_sum, map_smul, smul_eq_mul]
  tens_ring

private theorem spatial_eq (hg : p.Good) :
    let W := fun x => proj A (d.jet x)
    form (K p 0) (W x) (proj A (kick p d x)) +
      ∑ i : Fin 3, form (K p i.succ) (W x) (pd i W x) =
        mom p (W x) * W x none := by
  have e := contraction (proj A (d.jet x)) hg (fun μ => proj A (model p d x μ))
    (fun μ => congrArg A (model_none h₁ h₂ μ)) (fun μ ν => congrArg A (model_symm h₁ h₂ μ ν))
  have htrace :
      ∑ μ, ∑ ν, p.ell μ ν * β (proj A (model p d x μ)) ν = 0 :=
    model_trace A h₁ h₂
  rw [htrace, add_zero, Fin.sum_univ_succ] at e
  simpa only [model, Fin.cons_zero, Fin.cons_succ, pd_proj A _ (cAt_spatial_jet h₁ h₂)] using e

end

/-- Spatial divergence of the projected current, modulo the expected time term. -/
theorem spatial {P : X 3 → WP}
    (h₁ : CAt 2 d.1 x) (h₂ : CAt 1 d.2 x) (h : CAt 1 P x) (hg : (P x).Good)
    (hm : 1 ≤ m) (hp : ‖P x‖ ≤ m) (hp' : ∀ i, ‖pd i P x‖ ≤ m) :
    let W := fun x => proj A (d.jet x)
    let div := ∑ i : Fin 3, pd i (fun x => J (P x) (W x) i.succ) x
    |div + 2 * form (K (P x) 0) (W x) (proj A (kick (P x) d x))|
      ≤ 500 * m ^ 2 * ‖W x‖ ^ 2 := by
  intro W
  have hw : CAt 1 W x := cAt_proj A (cAt_spatial_jet h₁ h₂)
  have hs := sum_bound (fun i => pd_J_bound h hg hw hm hp (hp' i) i.succ)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.card_fin] at hs
  have hmis : |mom (P x) (W x) * W x none| ≤ 4 * m ^ 2 * ‖W x‖ ^ 2 := by
    price only [abs_mom (W x) hm hp, abs_key (W x) none, hm]
  dsimp only
  have he := spatial_eq A h₁ h₂ hg
  price! only [hs, hmis, he]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stress
