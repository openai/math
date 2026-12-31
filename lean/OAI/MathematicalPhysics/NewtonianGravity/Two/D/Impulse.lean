module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Scripts
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Impulse

open Force Symp Metric Set Filter
open scoped Topology ContDiff ComplexConjugate

/-! ## Statement -/

@[expose] public section

/-- Normal perturbation with coefficient function `b` and direction `a`. -/
def signal (b : Plane → ℝ) (a : ℂ) (z : Space) : ℂ :=
  z.2 + b z.1 • (a * conj z.2)

/-- Leading Hamiltonian. -/
def H (b : Plane → ℝ) (a : ℂ) (z : Space) : ℝ :=
  b z.1 * Q a z.2

def box (y : Plane) (r L : ℝ) : Set Space :=
  closedBall y r ×ˢ closedBall 0 L

/-- One impulse lemma. For fixed radii (planar working neighborhood
radius `r`, normal size `L`) we get uniform constants.
`δ` bounds the signal size, `η` the error in the normal component.

Note: in use `f` includes scaling **both** outputs of the step by
the same potentially huge factor to have exact symplecticity.
-/
def Spec : Prop :=
  ∀ (k : ℕ) (r L : ℝ), 0 < r → 0 < L →
    ∃ (C : ℝ), 0 < C ∧ ∃ (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ (δ η : ℝ), 0 < η → η ≤ δ → δ ≤ δ₀ →
      ∀ (y : Plane) (b : Plane → ℝ) (a : ℂ), ‖a‖ = 1 →
      (∀ x ∈ closedBall y (2 * r), CBound (k + 2) b x δ) →
      ∀ (f : Space → Space),
        (∀ x ∈ closedBall y (2 * r), (f (x, 0)).2 = 0) →
        (∀ z ∈ box y (2 * r) (2 * L),
          ContDiffAt ℝ ω f z ∧
          Preserves form form (fderiv ℝ f z) ∧
          CBound (k + 2) (Prod.snd ∘ f - signal b a) z η) →
        ∃ J : Space → Space, ∀ z ∈ box y r L,
          f z = ((f ((J z).1, 0)).1, (J z).2) ∧
          CBound k (J - (id + vh (H b a))) z (C * (δ ^ 2 + η)) ∧
          CBound (k + 1) (vh (H b a)) z (C * δ)

end

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

/-! ## Symplectic calculation -/

open ContinuousLinearMap (map_zero₂ map_add₂ map_sub₂ map_smul₂)

def up : ℂ →L[ℝ] Space :=
  ContinuousLinearMap.inr _ _ _

def area : Bil ℂ := pull form up

lemma form_up_apply (n : ℂ) (z : Space) :
    form (up n) z = n.re * z.2.im - z.2.re * n.im := by
  rw [form_apply, show (up n).1 = 0 from rfl, map_zero₂, zero_add]
  rfl

lemma area_apply (m n : ℂ) : area m n = m.re * n.im - n.re * m.im :=
  form_up_apply m (up n)

lemma form_up (n : ℂ) (z : Space) : form (up n) z = area n z.2 :=
  (form_up_apply n z).trans (area_apply ..).symm

open ContinuousLinearMap (compL)

/-- Velocity for Hamiltonian `-area n (N z)`, at an argument where
the derivative of `N` is the second input. -/
def P : ℂ →L[ℝ] (Space →L[ℝ] ℂ) →L[ℝ] Space :=
  compL ℝ _ _ _ form.inverse ∘L compL ℝ Space ℂ ℝ ∘L (-area)

lemma form_P (n : ℂ) (A : Space →L[ℝ] ℂ) (z : Space) :
    form (P n A) z = -area n (A z) := by
  change form (form.inverse ((-area n) ∘L A)) z = _
  rw [isSymp_form.apply_inverse]
  rfl

variable {f : Space → Space}

def N (f : Space → Space) : Space → ℂ := Prod.snd ∘ f

def dev (f : Space → Space) (z : Space) : ℂ := N f z - z.2

/-- This is `P n (fderiv ℝ (N f) z)`, written as a normal translation
plus a small velocity. -/
lemma lift_translation {z : Space} (hf : DifferentiableAt ℝ f z)
    (hp : Preserves form form (fderiv ℝ f z)) (n : ℂ) :
    fderiv ℝ f z (P n (fderiv ℝ (dev f) z) - up n) = -up n := by
  have hs := (hp.isInvertible isSymp_form).surjective
  have hd (h : Space) : fderiv ℝ (dev f) z h = (fderiv ℝ f z h).2 - h.2 := by
    rw [(show HasFDerivAt (dev f) _ z from hf.hasFDerivAt.snd.sub hasFDerivAt_snd).fderiv]
    rfl
  apply isSymp_form.ext_right
  intro v
  obtain ⟨h, rfl⟩ := hs v
  rw [hp]
  vector [form_P n (fderiv ℝ (dev f) z) h, hd h, form_up n h, form_up n (fderiv ℝ f z h)]

def antiL (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a ∘L Complex.conjCLE.toContinuousLinearMap

lemma antiL_bound {a : ℂ} (ha : ‖a‖ = 1) : ‖antiL a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun n => ?_
  change ‖a * conj n‖ ≤ _
  rw [norm_mul, ha, RCLike.norm_conj]

lemma area_anti (m n a : ℂ) :
    area m (antiL a n) = -area (antiL a m) n := by
  rw [area_apply, area_apply]
  have eq (z : ℂ) : antiL a z = a * conj z := rfl
  vector [eq m, eq n]

lemma Q_area (a n : ℂ) : Q a n = area (antiL a n) n / 2 := by
  rw [Q_det, area_apply]
  rfl

variable {a : ℂ} {b : Plane → ℝ}

def lead (b : Plane → ℝ) (a : ℂ) (z : Space) := b z.1 • antiL a z.2

lemma d_lead {z : Space} (hb : DifferentiableAt ℝ b z.1) (a : ℂ) (h : Space) :
    fderiv ℝ (lead b a) z h =
      (fderiv ℝ b z.1 h.1) • antiL a z.2 + b z.1 • antiL a h.2 := by
  have hh := Dx.id z h
  exact (((Dx.fderiv hb _).comp hh.fst).smul (hh.snd.clm_comp (antiL a))).eq

lemma d_H {z : Space} (hb : DifferentiableAt ℝ b z.1) (a : ℂ) (h : Space) :
    fderiv ℝ (H b a) z h =
      (fderiv ℝ b z.1 h.1) * Q a z.2 + b z.1 * area (antiL a z.2) h.2 := by
  rw [area_apply]
  have hh := Dx.id z h
  exact (((Dx.fderiv hb _).comp hh.fst).mul ((dx_Q a _ _).comp hh.snd)).eq

/-- Line toward the plane. -/
def ray (t : ℝ) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.fst ..).prod ((1 - t) • ContinuousLinearMap.snd ..)

lemma ray_fst (t : ℝ) (z : Space) : (ray t z).1 = z.1 := rfl
lemma ray_snd (t : ℝ) (z : Space) : (ray t z).2 = (1 - t) • z.2 := rfl

lemma ray_snd_norm {t : ℝ} (ht : t ∈ Icc 0 1) (z : Space) : ‖(ray t z).2‖ ≤ ‖z.2‖ := by
  rw [ray_snd, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)

lemma ray_bound {t : ℝ} (ht : t ∈ Icc 0 1) : ‖ray t‖ ≤ 1 := by
  refine (ray t).opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul]
  exact max_le_max le_rfl (ray_snd_norm ht z)

/-- The key identity: integrating the leading signal along the line
recovers precisely the Hamiltonian vector field, including its planar
part. We give a pointwise version, with a mean-zero term. -/
lemma reaction {z : Space} (hb : DifferentiableAt ℝ b z.1) (a : ℂ) (t : ℝ) :
    P z.2 (fderiv ℝ (lead b a) (ray t z)) =
      vh (H b a) z + (2 * t - 1) • (up (lead b a z) - vh (H b a) z) := by
  refine isSymp_form.ext_right fun h => ?_
  rw [form_P, map_add₂, map_smul₂, map_sub₂,
    form_vh, form_up, d_H hb, Q_area, d_lead (z := ray t z) hb, ray_fst, ray_snd]
  simp only [lead, map_smul, smul_apply, map_add, smul_eq_mul]
  rw [area_anti z.2, area_anti z.2]
  ring

lemma reaction_half {z : Space} (hb : DifferentiableAt ℝ b z.1) (a : ℂ) :
    vh (H b a) z = P z.2 (fderiv ℝ (lead b a) (ray (1 / 2) z)) := by
  rw [reaction hb, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, zero_smul, add_zero]

/-! ## The lifting equation and its bounds -/

def velocity (f : Space → Space) (p : Space × Space) : Space :=
  P (N f p.1) (fderiv ℝ (dev f) p.2) - up (dev f p.1)

/-- ODE for deviation from the ray, while pulling back a normal
translation. First spatial argument: initial point; second: deviation. -/
def Y (f : Space → Space) (p : ℝ × Space × Space) : Space :=
  velocity f (p.2.1, ray p.1 p.2.1 + p.2.2)

def mean (f : Space → Space) (b : Plane → ℝ) (a : ℂ) (z : Space) :=
  vh (H b a) z - up (dev f z)

def tilt (b : Plane → ℝ) (a : ℂ) (z : Space) :=
  up (lead b a z) - vh (H b a) z

structure Ready (f : Space → Space) (b : Plane → ℝ) (a : ℂ) (k : ℕ)
    (y : Plane) (r L M Δ η : ℝ) : Prop where
  rpos : 0 < r
  Lpos : 0 < L
  small : Δ < 1
  smooth : ∀ z ∈ box y (2 * r) (2 * L), DifferentiableAt ℝ f z
  preserves : ∀ z ∈ box y (2 * r) (2 * L), Preserves form form (fderiv ℝ f z)
  plane : ∀ x ∈ closedBall y (2 * r), (f (x, 0)).2 = 0
  b_reg : ∀ x ∈ closedBall y (2 * r), ∀ᶠ w in 𝓝 x, DifferentiableAt ℝ b w
  snd_bound : ∀ z ∈ box y (2 * r) (2 * L), CBound k Prod.snd z M
  N_bound : ∀ z ∈ box y (2 * r) (2 * L), CBound k (N f) z M
  lead_bound : ∀ z ∈ box y (2 * r) (2 * L), CBound (k + 1) (lead b a) z Δ
  dev_bound : ∀ z ∈ box y (2 * r) (2 * L), CBound (k + 1) (dev f) z Δ
  err_bound : ∀ z ∈ box y (2 * r) (2 * L), CBound (k + 1) (dev f - lead b a) z η

variable {k : ℕ} {y : Plane} {r L M Δ η : ℝ}

lemma ray_mem {z : Space} (hz : z ∈ box y r L) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ray t z ∈ box y r L :=
  ⟨hz.1, mem_closedBall_zero_iff.mpr
    ((ray_snd_norm ht z).trans (mem_closedBall_zero_iff.mp hz.2))⟩

lemma add_mem {z : Space} (hz : z ∈ box y r L) {w : Space} (hw : ‖w‖ ≤ min r L) :
    z + w ∈ box y (2 * r) (2 * L) := by
  have h₁ : ‖w.1‖ ≤ r := (norm_fst_le w).trans (le_min_iff.mp hw).1
  have h₂ : ‖w.2‖ ≤ L := (norm_snd_le w).trans (le_min_iff.mp hw).2
  rw [two_mul, two_mul]
  constructor
  · exact (dist_triangle _ z.1 _).trans <|
      add_le_add ((dist_eq_norm _ _).trans_le (by rwa [Prod.fst_add, add_sub_cancel_left])) hz.1
  · exact mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans
      (add_le_add (mem_closedBall_zero_iff.mp hz.2) h₂))

section
set_option maxSynthPendingDepth 4

def coef (k : ℕ) := 2 ^ k * ‖P‖

lemma coef_nonneg (k : ℕ) : 0 ≤ coef k :=
  mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : E → ℂ}

lemma up_bound (hn : CBound k n x M) : CBound k (fun w => up (n w)) x M :=
  (CBound.zero.prodMk hn).mono (max_le hn.nonneg le_rfl)

lemma P_bound {A : E → Space →L[ℝ] ℂ} (hn : CBound k n x M) (hA : CBound k A x Δ) :
    CBound k (fun w => P (n w) (A w)) x (coef k * M * Δ) :=
  hn.bilin P hA

end

namespace Ready
variable (h : Ready f b a k y r L M Δ η) {z : Space}
include h

lemma enlarge (hz : z ∈ box y r L) : z ∈ box y (2 * r) (2 * L) := by
  rw [two_mul, two_mul]
  exact ⟨closedBall_subset_closedBall (le_add_of_nonneg_right h.rpos.le) hz.1,
    closedBall_subset_closedBall (le_add_of_nonneg_right h.Lpos.le) hz.2⟩

lemma b_diff (hz : z ∈ box y (2 * r) (2 * L)) :
    ∀ᶠ w : Space in 𝓝 z, DifferentiableAt ℝ b w.1 :=
  continuous_fst.continuousAt.eventually (h.b_reg _ hz.1)

lemma vh_bound (hz : z ∈ box y (2 * r) (2 * L)) :
    CBound k (vh (H b a)) z (coef k * M * Δ) := by
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact (P_bound (h.snd_bound _ hz)
    ((h.lead_bound _ (ray_mem hz ht)).fderiv.comp_clm (ray_bound ht))).congr
    ((h.b_diff hz).mono fun _ hw => reaction_half hw a)

lemma velocity_bound (hz : z ∈ box y (2 * r) (2 * L)) {u : Space} (hu : u ∈ box y (2 * r) (2 * L)) :
    CBound k (velocity f) (z, u) (coef k * M * Δ + Δ) := by
  have hf : ‖ContinuousLinearMap.fst ℝ Space Space‖ ≤ 1 :=
    ContinuousLinearMap.norm_fst_le ..
  have hs : ‖ContinuousLinearMap.snd ℝ Space Space‖ ≤ 1 :=
    ContinuousLinearMap.norm_snd_le ..
  have h₁ := (h.dev_bound _ hz).of_le (Nat.le_succ k)
  exact (P_bound
    ((h.N_bound _ hz).comp_clm (z := (z, u)) hf)
    ((h.dev_bound _ hu).fderiv.comp_clm (z := (z, u)) hs)).sub
    (up_bound (h₁.comp_clm (z := (z, u)) hf))

lemma Y_bound (hz : z ∈ box y r L) {w : Space} (hw : ‖w‖ ≤ min r L)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ k (Y f) (t, z, w) ∧
    CBound k (fun p => Y f (t, p)) (z, w) (k.factorial * (coef k * M * Δ + Δ) * 2 ^ k) := by
  have h₁ := h.velocity_bound (h.enlarge hz) (add_mem (ray_mem hz ht) hw)
  constructor
  · refine h₁.1.comp (t, z, w) (f := fun p => (p.2.1, ray p.1 p.2.1 + p.2.2)) ?_
    have hi : ContDiffAt ℝ k (fun p => p) (t, z, w) := contDiffAt_id
    exact hi.snd.fst.prodMk ((hi.snd.fst.fst.prodMk
      (((contDiffAt_const (c := (1 : ℝ))).sub hi.fst).smul hi.snd.fst.snd)).add hi.snd.snd)
  let g (p : Space × Space) := (p.1, ray t p.1 + p.2)
  have hg : CBound k (fun p => g p - g (z, w)) (z, w) 2 := by
    have hi := CBound.sub_id (k := k) (x := (z, w))
    have hr := (hi.fst.clm (ray t)).mono (N := 1) (by rw [mul_one]; exact ray_bound ht)
    refine ((hi.fst.prodMk (hr.add hi.snd)).mono (by norm_num)).congr ?_
    refine Eventually.of_forall fun p => Prod.ext rfl ?_
    change ray t p.1 + p.2 - (ray t z + w) = ray t (p.1 - z) + (p.2 - w)
    rw [map_sub, add_sub_add_comm]
  exact (h₁.comp' (f := g) hg).mono (by rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2)])

lemma mean_reg (hz : z ∈ box y (2 * r) (2 * L)) : ContDiffAt ℝ k (mean f b a) z :=
  ((h.vh_bound hz).sub (up_bound ((h.dev_bound _ hz).of_le (Nat.le_succ k)))).1

lemma tilt_reg (hz : z ∈ box y (2 * r) (2 * L)) : ContDiffAt ℝ k (tilt b a) z :=
  ((up_bound ((h.lead_bound _ hz).of_le (Nat.le_succ k))).sub (h.vh_bound hz)).1

lemma residual (hz : z ∈ box y (2 * r) (2 * L)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    CBound k (fun w => Y f (t, w, 0) - (mean f b a w + (2 * t - 1) • tilt b a w))
      z (coef k * Δ * Δ + coef k * M * η) := by
  have hu := ray_mem hz ht
  have h₁ := P_bound ((h.dev_bound _ hz).of_le (Nat.le_succ k))
    ((h.dev_bound _ hu).fderiv.comp_clm (ray_bound ht))
  have h₂ := P_bound (h.snd_bound _ hz)
    ((h.err_bound _ hu).fderiv.comp_clm (ray_bound ht))
  refine (h₁.add h₂).congr ?_
  have ev {g : Space → ℂ} (hg : CBound (k + 1) g (ray t z) Δ) :
      ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g (ray t w) :=
    (ray t).continuous.continuousAt.eventually
      ((hg.1.eventually (by simp)).mono fun _ h' => h'.differentiableAt (by simp))
  filter_upwards [ev (h.dev_bound _ hu), ev (h.lead_bound _ hu), h.b_diff hz] with w hd hb hx
  simp only [Y, velocity, mean, tilt, add_zero]
  rw [fderiv_sub hd hb, show N f w = dev f w + w.2 from (sub_add_cancel ..).symm]
  vector [reaction hx a t]

/-! ## The lift recovers an exact planar output -/

lemma hits_plane (hz : z ∈ box y (2 * r) (2 * L)) (hz' : N f z = 0) : z.2 = 0 := by
  have hp : (z.1, (0 : ℂ)) ∈ box y (2 * r) (2 * L) :=
    ⟨hz.1, mem_closedBall_self (mul_nonneg (by norm_num) h.Lpos.le)⟩
  have hp' : N f (z.1, 0) = 0 := h.plane _ hz.1
  have hc : Convex ℝ (box y (2 * r) (2 * L)) :=
    (convex_closedBall ..).prod (convex_closedBall ..)
  have ht := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hu => (h.dev_bound _ hu).1.differentiableAt (by simp))
    (fun _ hu => (h.dev_bound _ hu).norm_fderiv_le (by omega))
    hp hz
  simp only [dev, hz', hp', sub_zero, zero_sub, norm_neg,
    Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
    max_eq_right (norm_nonneg _)] at ht
  by_contra hn
  exact not_lt_of_ge ht (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h.small)

end Ready

lemma end_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    {b : ℝ} (dg : ∀ t ∈ uIcc 0 b, HasDerivAt g 0 t) : g b = g 0 := by
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ ht => (dg _ ht).hasDerivWithinAt) (fun _ _ => norm_zero.le)
    left_mem_uIcc right_mem_uIcc
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

lemma ray_deriv (z : Space) (t : ℝ) :
    HasDerivAt (fun s => ray s z) (-up z.2) t := by
  have hz := ((hasDerivAt_id' t).const_sub 1).smul_const z.2
  rw [neg_one_smul] at hz
  rw [← map_neg]
  exact (hasDerivAt_const t z.1).prodMk hz

def kick (f : Space → Space) (z w : Space) : Space := z + up (dev f z) + w

lemma Ready.exact_step (h : Ready f b a k y r L M Δ η)
    {z : Space} (hz : z ∈ box y r L) {w : ℝ → Space}
    (hw : w 0 = 0)
    (dw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ min r L ∧ HasDerivAt w (Y f (t, z, w t)) t) :
    f z = ((f ((kick f z (w 1)).1, 0)).1, (kick f z (w 1)).2) := by
  let u (t : ℝ) := ray t z + w t
  have hu {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : u t ∈ box y (2 * r) (2 * L) :=
    add_mem (ray_mem hz ht) (dw t ht).1
  have dg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (u s) + s • up (N f z)) 0 t := by
    have d₁ := (ray_deriv z t).add (dw t ht).2
    have d₂ := (hasDerivAt_id' t).smul_const (up (N f z))
    simp only [Y, velocity, dev] at d₁
    rw [map_sub, add_comm (-up _), ← sub_eq_add_neg, sub_sub, sub_add_cancel] at d₁
    have hs := h.smooth _ (hu ht)
    have dh := (hs.hasFDerivAt.comp_hasDerivAt t (f := u) d₁).add d₂
    rw [lift_translation hs (h.preserves _ (hu ht)), one_smul, neg_add_cancel] at dh
    exact dh
  have hu0 : u 0 = z := by
    simp only [u, hw, add_zero]
    exact Prod.ext rfl (by rw [ray_snd, sub_zero, one_smul])
  have hf : f (u 1) + up (N f z) = f z := by
    simpa only [hu0, zero_smul, one_smul, add_zero] using end_eq (b := 1) (fun t ht => dg t
      (uIcc_of_le (zero_le_one' ℝ) ▸ ht))
  have hn : N f (u 1) = 0 := by
    apply add_right_cancel (b := N f z)
    rw [zero_add]
    exact congrArg Prod.snd hf
  have hp := h.hits_plane (hu (right_mem_Icc.mpr zero_le_one)) hn
  apply Prod.ext
  · have he : ((kick f z (w 1)).1, (0 : ℂ)) = u 1 := by
      refine Prod.ext ?_ hp.symm
      change z.1 + 0 + (w 1).1 = z.1 + (w 1).1
      rw [add_zero]
    rw [he, ← hf]
    exact add_zero _
  · have hw₂ : (w 1).2 = 0 := by
      simpa only [u, Prod.snd_add, ray_snd, sub_self, zero_smul, zero_add] using hp
    change N f z = z.2 + (N f z - z.2) + (w 1).2
    rw [hw₂, add_zero, add_sub_cancel]

/-! ## Collecting bounds -/

lemma ready (hr : 0 < r) (hL : 0 < L)
    {δ : ℝ} (hδ : 0 ≤ δ) (hη : η ≤ δ)
    {A : ℝ} (hA : max 1 (2 * L) ≤ A)
    (small : (2 ^ (k + 1) * A + 1) * δ < 1)
    (ha : ‖a‖ = 1)
    (hb : ∀ x ∈ closedBall y (2 * r), CBound (k + 1) b x δ)
    (hp : ∀ x ∈ closedBall y (2 * r), (f (x, 0)).2 = 0)
    (hf : ∀ z ∈ box y (2 * r) (2 * L), ContDiffAt ℝ ω f z ∧
      Preserves form form (fderiv ℝ f z) ∧ CBound (k + 1) (Prod.snd ∘ f - signal b a) z η) :
    Ready f b a k y r L (A + 1) ((2 ^ (k + 1) * A + 1) * δ) η := by
  have hfst := ContinuousLinearMap.norm_fst_le ℝ Plane ℂ
  have hs z (hz : z ∈ box y (2 * r) (2 * L)) : CBound (k + 1) Prod.snd z A :=
    (CBound.id.comp_clm (ContinuousLinearMap.norm_snd_le ℝ Plane ℂ)).mono <|
      (max_le_max le_rfl (mem_closedBall_zero_iff.mp hz.2)).trans hA
  have hl z (hz : z ∈ box y (2 * r) (2 * L)) :
      CBound (k + 1) (lead b a) z (2 ^ (k + 1) * A * δ) := by
    have h₂ := ((hs z hz).clm (antiL a)).mono
      (mul_le_of_le_one_left (hs z hz).nonneg (antiL_bound ha))
    rw [mul_right_comm]
    exact ((hb _ hz.1).comp_clm (z := z) hfst).smul h₂
  have he z (hz : z ∈ box y (2 * r) (2 * L)) : CBound (k + 1) (dev f - lead b a) z η :=
    (hf z hz).2.2.congr (Eventually.of_forall fun w => sub_sub ..)
  have hd z (hz : z ∈ box y (2 * r) (2 * L)) :
      CBound (k + 1) (dev f) z ((2 ^ (k + 1) * A + 1) * δ) := by
    rw [add_mul, one_mul]
    exact ((hl z hz).add ((he z hz).mono hη)).congr
      (Eventually.of_forall fun w => (add_sub_cancel ..).symm)
  refine ⟨hr, hL, small, fun z hz => (hf z hz).1.differentiableAt (by simp),
    fun z hz => (hf z hz).2.1, hp, ?_, ?_, ?_, ?_, hd, he⟩
  · exact fun x hx => ((hb x hx).1.eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  · exact fun z hz => ((hs z hz).of_le (Nat.le_succ k)).mono (le_add_of_nonneg_right zero_le_one)
  · exact fun z hz => (((hs z hz).add ((hd z hz).mono small.le)).of_le (Nat.le_succ k)).congr
      (Eventually.of_forall fun w => (add_sub_cancel ..).symm)
  · exact fun z hz => (hl z hz).mono (by rw [add_mul, one_mul]; exact le_add_of_nonneg_right hδ)

/-! ## A small ODE estimate -/

namespace Tiny

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma continuous_jNorm {w : ℝ → E → E} {t : ℝ} {x : E}
    (h : ContDiffAt ℝ k (Function.uncurry w) (t, x)) :
    ContinuousAt (fun s => jNorm k (w s) x) t := by
  have hc := cConv_param (h.eventually (by simp)) tendsto_id
  refine ContinuousAt.finset_sup'_apply _ (f := fun j s => ‖iteratedFDeriv ℝ j (w s) x‖)
    (fun j hj => ?_)
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ht : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 t ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  apply ContinuousAt.norm
  exact ((hc.tendsto_iteratedFDeriv j hj').comp ht :)

lemma bootstrap {g : ℝ → ℝ} {t r B : ℝ} (ht : 0 ≤ t) (hB : B < r)
    (hc : ∀ u ∈ Icc 0 t, ContinuousAt g u)
    (h₀ : g 0 ≤ r)
    (h : ∀ u ∈ Icc 0 t, (∀ v ∈ Icc 0 u, g v ≤ r) → g u ≤ B) :
    g t ≤ B := by
  apply h _ (right_mem_Icc.mpr ht)
  change Icc 0 t ⊆ g ⁻¹' Iic r
  rw [← uIcc_of_le ht]
  refine induction_uIcc ?_ h₀ ?_
  · rw [inter_comm, uIcc_of_le ht]
    exact (continuousOn_of_forall_continuousAt hc).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  · rw [uIcc_of_le ht]
    intro u hu _ hh
    rw [uIcc_of_le hu.1] at hh
    exact hc _ hu (Iic_mem_nhds ((h _ hu hh).trans_lt hB))

lemma via_deriv {w : ℝ → E → E} (F : ℝ × E → E) {x : E} {t B : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h₀ : ∀ y, w 0 y = 0)
    (hd : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc 0 t, ContDiffAt ℝ k F (u, y) ∧
      HasDerivAt (fun v => w v y) (F (u, y)) u)
    (hB : ∀ u ∈ Icc 0 t, CBound k (fun y => F (u, y)) x B) :
    CBound k (w t) x B := by
  have hm := (hB _ (left_mem_Icc.mpr ht.1)).nonneg
  rw [← uIcc_of_le ht.1] at hd hB
  have hc := cBound_intervalIntegral (f := fun y u => F (u, y))
    (fun u hu => (hd.self_of_nhds u hu).1.comp (x, u)
      (contDiffAt_snd.prodMk contDiffAt_fst)) hB
  rw [sub_zero, abs_of_nonneg ht.1] at hc
  refine (hc.mono (mul_le_of_le_one_left hm ht.2)).congr (hd.mono fun y hy => ?_)
  have hF : ContinuousOn (fun u => F (u, y)) (uIcc 0 t) := fun u hu =>
    ((hy u hu).1.comp u (f := fun v => (v, y))
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => w u y) (fun u hu => (hy u hu).2) (hF.intervalIntegrable ..)
  simpa only [h₀, sub_zero] using he.symm

omit [FiniteDimensional ℝ E] in
lemma id_graph {x : E} {w : E → E} (hw : CBound k w x 1) :
    CBound k (fun y => (y, w y) - (x, w x)) x 1 :=
  (CBound.sub_id.prodMk hw.sub_center).mono (max_le le_rfl le_rfl)

lemma lip {x : E} (V : E × E → E) {w : E → E} {ρ δ a : ℝ} (ha : a ≤ 1) (ha' : a ≤ ρ)
    (hw : CBound k w x a) (hV : ∀ u, ‖u‖ ≤ ρ → CBound (k + 1) V (x, u) δ) :
    CBound k (fun y => V (y, w y) - V (y, 0)) x (lipCoeff k 1 * δ * a) := by
  refine CBound.comp_sub (a := fun y => (y, w y)) (b := fun y => (y, 0)) ?_
    (id_graph (hw.mono ha)) (id_graph (CBound.zero.mono zero_le_one)) ?_
  · have hs : segment ℝ (x, w x) (x, 0) ⊆ ({x} : Set E) ×ˢ closedBall 0 ρ :=
      ((convex_singleton x).prod (convex_closedBall ..)).segment_subset
        ⟨rfl, mem_closedBall_zero_iff.mpr (hw.norm_le.trans ha')⟩
        ⟨rfl, mem_closedBall_self (hw.nonneg.trans ha')⟩
    rintro ⟨y, u⟩ hy
    obtain ⟨he, hu⟩ := hs hy
    obtain rfl : y = x := he
    exact hV u (mem_closedBall_zero_iff.mp hu)
  · exact ((CBound.zero.prodMk hw).mono (max_le hw.nonneg le_rfl)).congr
      (Eventually.of_forall fun _ => Prod.ext (sub_self _) (sub_zero _))

variable (k : ℕ) (V : ℝ × E × E → E)

omit [FiniteDimensional ℝ E] in
lemma field_smooth :
    ContDiffOn ℝ (k + 1 : ℕ) (fun p => ((1 : ℝ), (0 : E), V p))
      {p | ContDiffAt ℝ (k + 1 : ℕ) V p} :=
  contDiffOn_const.prodMk (contDiffOn_const.prodMk fun _ hp => ContDiffAt.contDiffWithinAt hp)

def field : VF (ℝ × E × E) where
  dom := {p | ContDiffAt ℝ (k + 1 : ℕ) V p}
  vec p := (1, 0, V p)
  isOpen := isOpen_iff_mem_nhds.mpr fun p hp =>
    ContDiffAt.eventually hp (by simp)
  contDiff := (field_smooth k V).of_le (by simp)

def Valid (x : E) (t : ℝ) := t ∈ (field k V).times (0, x, 0)

def w (t : ℝ) (x : E) := ((field k V).flow t (0, x, 0)).2.2

omit [FiniteDimensional ℝ E] in
lemma w_zero (x : E) : w k V 0 x = 0 := by
  rw [w, VF.flow_zero]

def v (p : ℝ × E) := V (p.1, p.2, w k V p.1 p.2)

namespace Valid

variable {k V} {x : E} {t : ℝ}

omit [FiniteDimensional ℝ E] in
lemma mono (ht : Valid k V x t) {u : ℝ} (hu : u ∈ Icc 0 t) : Valid k V x u :=
  (field k V).uIcc_subset_times ht (Icc_subset_uIcc hu)

lemma smooth (ht : Valid k V x t) :
    ContDiffAt ℝ k (Function.uncurry (w k V)) (t, x) := by
  have hv : ContDiffOn ℝ k (field k V).vec (field k V).dom :=
    (field_smooth k V).of_le (by simp)
  exact (((field k V).contDiffAt_flow hv ht).comp (t, x)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk
      (contDiffAt_snd.prodMk contDiffAt_const)))).snd.snd

lemma flow (ht : Valid k V x t) : (field k V).flow t (0, x, 0) = (t, x, w k V t x) := by
  let u (s : ℝ) := (field k V).flow s (0, x, 0)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) := (field k V).hasDerivAt_flow
    ((field k V).uIcc_subset_times ht hs)
  have hx := end_eq (g := fun s => (u s).2.1) fun s hs => (hd s hs).snd.fst
  have hz (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun a => (u a).1 - a) 0 s := by
    rw [← sub_self (1 : ℝ)]
    exact HasDerivAt.sub (hd s hs).fst (hasDerivAt_id' s)
  have h₁ := end_eq hz
  simp only [u, VF.flow_zero, sub_zero, sub_eq_zero] at h₁ hx
  exact Prod.ext h₁ (Prod.ext hx rfl)

lemma eventually (ht : Valid k V x t) : ∀ᶠ y in 𝓝 x, Valid k V y t :=
  (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
    ((field k V).isOpen_source t |>.mem_nhds ht)

lemma ode (ht : Valid k V x t) :
    ContDiffAt ℝ k (v k V) (t, x) ∧ HasDerivAt (fun s => w k V s x) (v k V (t, x)) t := by
  have hm := (field k V).flow_mem ht
  have hd := (field k V).hasDerivAt_flow ht
  rw [ht.flow] at hm hd
  change ContDiffAt ℝ (k + 1 : ℕ) V _ at hm
  exact ⟨(hm.of_le (by simp)).comp (t, x)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk ht.smooth)), hd.snd.snd⟩

lemma smooth_slice (ht : Valid k V x t) : ContDiffAt ℝ k (w k V t) x :=
  ht.smooth.comp x (contDiffAt_const.prodMk contDiffAt_id)

end Valid

lemma trapped {x : E} {ρ δ : ℝ} (hr : 0 < ρ) (hδ : k.factorial * δ < min 1 ρ)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ ≤ ρ →
      ContDiffAt ℝ (k + 1 : ℕ) V (t, x, u) ∧ CBound (k + 1) (fun p => V (t, p)) (x, u) δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, Valid k V x t ∧ CBound k (w k V t) x (k.factorial * δ) := by
  -- Bootstrap the bound up to the lifetime.
  have bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : Valid k V x t) :
      CBound k (w k V t) x (k.factorial * δ) := by
    refine (cBound_jNorm hv.smooth_slice).mono (bootstrap (g := fun s => jNorm k (w k V s) x)
      ht.1 hδ (fun _ hs => continuous_jNorm (hv.mono hs).smooth) ?_ ?_)
    · rw [show w k V 0 = _ from funext (w_zero k V)]
      exact CBound.zero.jNorm_le.trans (le_min zero_le_one hr.le)
    intro s hs h
    have vs := hv.mono hs
    refine CBound.jNorm_le (via_deriv (v k V) ⟨hs.1, hs.2.trans ht.2⟩ (w_zero k V)
      (vs.eventually.mono fun _ hy _ hu => (hy.mono hu).ode) ?_)
    intro u hu
    have b := (cBound_jNorm (vs.mono hu).smooth_slice).mono (h u hu)
    have bv := (hV u ⟨hu.1, hu.2.trans (hs.2.trans ht.2)⟩ _
      (b.norm_le.trans (min_le_right ..))).2
    exact ((bv.of_le (Nat.le_succ k)).comp' (f := fun y => (y, w k V u y))
      (id_graph (b.mono (min_le_left ..)))).mono (by rw [max_self, one_pow, mul_one])
  -- Hence remain in a compact subset of the domain.
  let K := Icc (0 : ℝ) 1 ×ˢ ({x} ×ˢ closedBall (0 : E) ρ)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_singleton.prod (isCompact_closedBall ..))
  have hd : K ⊆ (field k V).dom := by
    rintro ⟨t, y, u⟩ ⟨ht, hy, hu⟩
    obtain rfl : y = x := hy
    exact (hV t ht u (mem_closedBall_zero_iff.mp hu)).1
  have through : Valid k V x 1 := by
    refine (field k V).mem_times_of_compact
      (hd ⟨left_mem_Icc.mpr zero_le_one, rfl, mem_closedBall_self hr.le⟩) hK hd ?_
    intro t ht hv
    change Valid k V x t at hv
    rw [hv.flow]
    rw [uIoo_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    exact ⟨ht', rfl, mem_closedBall_zero_iff.mpr
      ((bound ht' hv).norm_le.trans (hδ.le.trans (min_le_right ..)))⟩
  exact fun _ ht => ⟨through.mono ht, bound ht (through.mono ht)⟩

/-- Solve `w' = V(t,x,w)`, with initial value zero, for parameters in
`s`. Suppose `V(t,x,0)` equals `q(x)+(2t-1) • g(x)` up to a small
residual. Then `w(1,x)` equals `q(x)` up to an error controlled by the
residual and the square of the bound on `V`. -/
theorem solve (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C ε : ℝ, 0 < ε ∧
    ∀ (δ e : ℝ), δ ≤ ε →
    ∀ (s : Set E) (V : ℝ × E × E → E) (q g : E → E),
    (∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ ≤ ρ →
      ContDiffAt ℝ (k + 1 : ℕ) V (t, x, u) ∧ CBound (k + 1) (fun p => V (t, p)) (x, u) δ) →
    (∀ x ∈ s, ContDiffAt ℝ k q x ∧ ContDiffAt ℝ k g x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, CBound k (fun y => V (t, y, 0) - (q y + (2 * t - 1) • g y)) x e) →
    ∃ w : ℝ → E → E, ∀ x ∈ s, w 0 x = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖w t x‖ ≤ ρ ∧ HasDerivAt (fun a => w a x) (V (t, x, w t x)) t) ∧
      CBound k (w 1 - q) x (C * δ ^ 2 + e) := by
  let A := lipCoeff k 1
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hmin : 0 < min 1 ρ := lt_min zero_lt_one hρ
  refine ⟨A * k.factorial, (min 1 ρ / 2) / k.factorial, div_pos (half_pos hmin) hfac, ?_⟩
  intro δ e hδ s V q g hV hres
  have hsmall : k.factorial * δ < min 1 ρ :=
    lt_of_le_of_lt ((le_div_iff₀' hfac).mp hδ) (half_lt_self hmin)
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hsmall.le
  refine ⟨w k V, fun x hx => ?_⟩
  have ht := trapped k V hρ hsmall (hV x hx)
  refine ⟨w_zero k V x, fun t h => ⟨(ht t h).2.norm_le.trans h₂, (ht t h).1.ode.2⟩, ?_⟩
  let r (t : ℝ) (y : E) := w k V t y - (t • q y + (t * t - t) • g y)
  rw [show w k V 1 - q = r 1 by
    funext y
    rw [Pi.sub_apply]
    simp only [r, one_smul, one_mul, sub_self, zero_smul, add_zero]]
  refine via_deriv (fun p => v k V p - (q p.2 + (2 * p.1 - 1) • g p.2))
    (right_mem_Icc.mpr zero_le_one)
    (by simp only [r, w_zero, zero_mul, sub_zero, zero_smul, add_zero, implies_true]) ?_ ?_
  · filter_upwards [(ht 1 (right_mem_Icc.mpr zero_le_one)).1.eventually,
      (hres x hx).1.eventually (by simp), (hres x hx).2.1.eventually (by simp)] with y hy hq hg u hu
    obtain ⟨hs, hd⟩ := (hy.mono hu).ode
    refine ⟨hs.sub ((hq.comp (u, y) contDiffAt_snd).add
      (((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_const).smul
        (hg.comp (u, y) contDiffAt_snd))), ?_⟩
    have hi := hasDerivAt_id' u
    have dh := hd.sub ((hi.smul_const (q y)).add (((hi.mul hi).sub hi).smul_const (g y)))
    rw [one_smul, one_mul, mul_one, ← two_mul] at dh
    exact dh
  · intro u hu
    have h := lip (fun p => V (u, p)) h₁ h₂ (ht u hu).2
      (fun z hz => (hV x hx u hu z hz).2)
    rw [sq, mul_mul_mul_comm]
    exact (h.add ((hres x hx).2.2 u hu)).congr
      (Eventually.of_forall fun y => (sub_add_sub_cancel ..).symm)

end Tiny

/-! ## One impulse -/

/-- Choose overall bound and smallness from the constants. -/
lemma constants (A M B C D ε : ℝ) (hA : 0 < A)
    (hD : 0 < D) (hε : 0 < ε) :
    ∃ S : ℝ, 0 < S ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ δ η : ℝ, 0 < δ → 0 < η → δ ≤ τ →
      A * δ < 1 ∧ D * δ ≤ ε ∧
      C * (D * δ) ^ 2 + (B * (A * δ) * (A * δ) + B * M * η) ≤ S * (δ ^ 2 + η) ∧
      B * M * (A * δ) ≤ S * δ := by
  let S := max 1 (max (C * D ^ 2 + B * A ^ 2) (max (B * M) (B * M * A)))
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨S, hS, min ((1 / 2) / A) (ε / D),
    lt_min (div_pos (by norm_num) hA) (div_pos hε hD), ?_⟩
  intro δ η hδ hη hτ
  have h₁ := (le_div_iff₀' hA).mp (le_min_iff.mp hτ).1
  refine ⟨lt_of_le_of_lt h₁ (by norm_num), (le_div_iff₀' hD).mp (le_min_iff.mp hτ).2, ?_, ?_⟩
  · rw [← add_assoc, mul_pow, ← mul_assoc, mul_add S, mul_assoc B, ← pow_two,
      mul_pow, ← mul_assoc, ← add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_right ..)) (sq_nonneg δ))
      (mul_le_mul_of_nonneg_right
        (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)) hη.le)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)) hδ.le

public theorem spec : Spec := by
  intro k r L hr hL
  obtain ⟨C, ε, hε, solve⟩ := Tiny.solve (E := Space) k (min r L) (lt_min hr hL)
  let k' := k + 1
  let L' := max 1 (2 * L)
  let M := L' + 1
  let A := 2 ^ (k' + 1) * L' + 1
  let B := coef k'
  let D := k'.factorial * (B * M * A + A) * 2 ^ k'
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_left ..)
  have hA : 0 < A := add_pos (mul_pos (pow_pos (by norm_num) _) hL') zero_lt_one
  have hD : 0 < D := by
    have hB : 0 ≤ B := coef_nonneg _
    have hf : 0 < (k'.factorial : ℝ) := Nat.cast_pos.mpr k'.factorial_pos
    have hM : 0 < M := add_pos hL' zero_lt_one
    exact mul_pos (mul_pos hf (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hB hM.le) hA.le) hA)) (pow_pos (by norm_num) _)
  obtain ⟨S, hS, τ, hτ, bounds⟩ := constants A M B C D ε hA hD hε
  refine ⟨S, hS, τ, hτ, ?_⟩
  intro δ η hη hη' hδ y b a ha hb f hp hf
  have hδ' := hη.trans_le hη'
  obtain ⟨small, hδε, hend, hv⟩ := bounds δ η hδ' hη hδ
  have h : Ready f b a k' y r L M (A * δ) η :=
    ready hr hL hδ'.le hη' le_rfl small ha hb hp hf
  have hk : k ≤ k' := k.le_succ
  have hk' : (k : ℕ∞ω) ≤ k' := by exact_mod_cast hk
  obtain ⟨w, hw⟩ := solve (D * δ) (B * (A * δ) * (A * δ) + B * M * η)
    hδε (box y r L) (Y f) (mean f b a) (tilt b a)
    (by
      intro z hz t ht u hu
      dsimp only [D]
      rw [mul_right_comm _ _ δ, mul_assoc _ _ δ, add_mul, mul_assoc _ A δ]
      exact h.Y_bound hz hu ht)
    (by
      intro z hz
      have hu := h.enlarge hz
      exact ⟨(h.mean_reg hu).of_le hk', (h.tilt_reg hu).of_le hk',
        fun _ ht => (h.residual hu ht).of_le hk⟩)
  refine ⟨fun z => kick f z (w 1 z), ?_⟩
  intro z hz
  obtain ⟨hz0, hd, hb⟩ := hw z hz
  refine ⟨h.exact_step hz (w := fun t => w t z) hz0 hd, (hb.mono hend).congr ?_,
    (h.vh_bound (h.enlarge hz)).mono hv⟩
  refine Eventually.of_forall fun z => ?_
  change z + up (dev f z) + w 1 z - (z + vh (H b a) z) =
    w 1 z - (vh (H b a) z - up (dev f z))
  rw [add_assoc, add_sub_add_left_eq_sub, sub_sub_eq_add_sub, add_comm]

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Impulse
