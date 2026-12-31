module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Schwarzschild scalar quantities

Tortoise coordinate and inverse, conformal radius and frame coefficients
([V] Q4.5). Here M denotes twice the mass. Only the exterior branch
`r>0, r>M` (tortoise argument) is used. We'll
exhibit a lifted DN comparison solution from these coefficients; in
`Isotropic` we'll exhibit the static coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

/-! ### Tortoise coordinate -/

def tort (M r : ℝ) : ℝ := r + M * Real.log (r - M)

def invTort (M z : ℝ) : ℝ :=
  Classical.epsilon fun r => 0 < r ∧ M < r ∧ tort M r = z

def Valid (M z : ℝ) : Prop :=
  ∃ r, 0 < r ∧ M < r ∧ tort M r = z

section
variable {M r z : ℝ}

theorem tort_deriv (h : M < r) : HasDerivAt (tort M) (r / (r - M)) r := by
  have h₁ := hasDerivAt_id' r
  have h₂ := (h₁.sub_const M).log (sub_pos.mpr h).ne'
  refine (h₁.add (h₂.const_mul M)).congr_deriv ?_
  field_simp [(sub_pos.mpr h).ne']
  ring

theorem tort_mono (M : ℝ) :
    StrictMonoOn (tort M) (Ioi 0 ∩ Ioi M) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := fun r => r / (r - M))
    ((convex_Ioi _).inter (convex_Ioi _))
    (fun _ h => (tort_deriv h.2).continuousAt.continuousWithinAt)
    (fun _ h => (tort_deriv (interior_subset h).2).hasDerivWithinAt)
    (fun _ h => div_pos (interior_subset h).1 (sub_pos.mpr (interior_subset h).2))

theorem Valid.spec (h : Valid M z) :
    0 < invTort M z ∧ M < invTort M z ∧ tort M (invTort M z) = z :=
  Classical.epsilon_spec h

theorem invTort_eq (hr : 0 < r) (hm : M < r) (hz : tort M r = z) :
    invTort M z = r :=
  let h := Valid.spec (M := M) (z := z) ⟨r, hr, hm, hz⟩
  (tort_mono M).injOn ⟨h.1, h.2.1⟩ ⟨hr, hm⟩ (h.2.2.trans hz.symm)

theorem tort_reg (h : M < r) : CAt ⊤ (fun p : ℝ × ℝ => tort p.1 p.2) (M, r) := by
  unfold CAt tort
  fun_prop (disch := exact (sub_pos.mpr h).ne')

theorem Valid.local_inv (h : Valid M z) :
    CAt ⊤ (fun p : ℝ × ℝ => invTort p.1 p.2) (M, z) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (M, z), Valid p.1 p.2 := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p => tort p.1.1 p.2 - p.1.2
  obtain ⟨r, hr, hm, hz⟩ := h
  have hf : CAt ⊤ f ((M, z), r) :=
    ((tort_reg hm).comp (f := fun p => (p.1.1, p.2)) ((M, z), r)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨g, hg, h₀, h₁, -⟩ := hf.implicit_solution_real le_top ((tort_deriv hm).sub_const z)
    (div_pos hr (sub_pos.mpr hm)).ne'
  have gm := hg.continuousAt
  rw [ContinuousAt, h₀] at gm
  have e : ∀ᶠ p in 𝓝 (M, z), Valid p.1 p.2 ∧ invTort p.1 p.2 = g p := by
    filter_upwards [h₁, gm.eventually (lt_mem_nhds hr),
      continuousAt_fst.tendsto.eventually_lt gm hm] with p hp hpos hgt
    have : tort p.1 (g p) = p.2 :=
      sub_eq_zero.mp (hp.trans (sub_eq_zero.mpr hz))
    exact ⟨⟨_, hpos, hgt, this⟩, invTort_eq hpos hgt this⟩
  exact ⟨hg.congr_of_eventuallyEq (e.mono fun _ => And.right), e.mono fun _ => And.left⟩

theorem Valid.deriv (h : Valid M z) :
    HasDerivAt (invTort M) ((invTort M z - M) / invTort M z) z := by
  obtain ⟨hp, hm, -⟩ := h.spec
  have ht : ContinuousAt (fun t => (M, t)) z := continuousAt_const.prodMk_nhds continuousAt_id
  rw [← inv_div]
  exact (tort_deriv hm).of_local_left_inverse
    (h.local_inv.1.continuousAt.comp ht)
    (div_pos hp (sub_pos.mpr hm)).ne'
    ((ht.eventually h.local_inv.2).mono fun _ hy => hy.spec.2.2)

theorem tort_scale {c : ℝ} (hc : 0 < c) (hm : M < r) :
    tort (c * M) (c * r) = c * (tort M r + M * Real.log c) := by
  unfold tort
  rw [← mul_sub, Real.log_mul hc.ne' (sub_pos.mpr hm).ne']
  ring

theorem Valid.scale (h : Valid M z) {c : ℝ} (hc : 0 < c) :
    Valid (c * M) (c * (z + M * Real.log c)) ∧
    invTort (c * M) (c * (z + M * Real.log c)) = c * invTort M z := by
  obtain ⟨hp, hm, hz⟩ := h.spec
  have h₁ := tort_scale hc hm
  rw [hz] at h₁
  have h₂ := mul_pos hc hp
  have h₃ := mul_lt_mul_of_pos_left hm hc
  exact ⟨⟨_, h₂, h₃, h₁⟩, invTort_eq h₂ h₃ h₁⟩

@[simp] theorem tort_zero (r : ℝ) : tort 0 r = r := by simp [tort]

theorem valid_zero (hz : 0 < z) : Valid 0 z :=
  ⟨_, hz, hz, tort_zero z⟩

theorem invTort_zero (hz : 0 < z) : invTort 0 z = z :=
  invTort_eq hz hz (tort_zero z)
end

/-!
### Conformal variables

Start from `tort M (R/y) = tort M (1/y) − u/2`. Scaling by y cancels the
tortoise's log shift and gives an implicit equation for R. This
equation is regular right up to y = 0, with R = 1 − yB.

Here are the main formulas for the comparison state at y ≠ 0:

* Frame factor `invR` and
  `f = (1−My/R)/(1−My)`, as in [V].
* `chi`: coefficient `−∂y log R = (f/R−1)/y` of χ.
* `ss`: screen Schouten coefficient `(1−My)/(2R)`.
* `ll`: LL Schouten `(∂y log f)/y`.
* `rho`: Weyl coefficient `−M/R³`.

For regular expressions, introduce auxiliaries `s=M/(1−My)` and
`n=B/R`, so `1/R = 1+y n`. In particular both f and χ can now
be written as polynomials.

We verify directly the transport identities needed for this ansatz,
without needing to derive curvature or check all constraints.
After elementary algebra and regularity, we compute first the
incoming (u) derivatives and then outgoing (y) derivatives (even
for the latter, can differentiate the implicit equation at y = 0).
-/

abbrev Param := ℝ × ℝ × ℝ -- (M, u, y)

variable (p : Param)

def a := p.1 * p.2.2
def H := 1 - a p
def goal := tort (a p) 1 - p.2.1 * p.2.2 / 2

/-- The conformal radius: yr in optical coordinates. -/
def R := invTort (a p) (goal p)

structure Ok : Prop where
  small : a p < 1
  valid : Valid (a p) (goal p)

def invR := (R p)⁻¹
def s := p.1 / H p
def B := p.2.1 / 2 + p.1 * (Real.log (R p - a p) - Real.log (H p))
def n := B p * invR p

def chi := n p * (1 - p.2.2 * s p * invR p)
def f := 1 - p.2.2 ^ 2 * s p * n p
def F := Real.log (f p)

def ss := H p * invR p / 2
def ll := -s p * n p * (1 + invR p)
def rho := -p.1 * invR p ^ 3

variable {p}

namespace Ok
variable (h : Ok p)
include h

theorem H_pos : 0 < H p := sub_pos.mpr h.small
theorem R_pos : 0 < R p := h.valid.spec.1
theorem R_gt : a p < R p := h.valid.spec.2.1
theorem invR_pos : 0 < invR p := inv_pos.mpr h.R_pos

theorem R_eq : R p = 1 - p.2.2 * B p := by
  have e : tort (a p) (R p) = goal p := h.valid.spec.2.2
  unfold B H
  unfold goal tort at e
  unfold a at e ⊢
  linear_combination e

theorem R_mul_invR : R p * invR p = 1 := mul_inv_cancel₀ h.R_pos.ne'

theorem invR_alt : invR p = 1 + p.2.2 * n p := by
  unfold n
  linear_combination h.R_mul_invR - invR p * h.R_eq

theorem sH : s p * H p = p.1 := div_mul_cancel₀ _ h.H_pos.ne'

theorem fH : f p * H p = 1 - p.1 * p.2.2 * invR p := by
  have e : H p = 1 - p.1 * p.2.2 := rfl
  rw [h.invR_alt]
  unfold f
  linear_combination e - p.2.2 ^ 2 * n p * h.sH

theorem f_eq : f p * H p = (R p - a p) / R p := by
  rw [h.fH, sub_div, div_self h.R_pos.ne', div_eq_mul_inv]
  rfl

theorem f_pos : 0 < f p :=
  pos_of_mul_pos_left (h.f_eq.symm ▸ div_pos (sub_pos.mpr h.R_gt) h.R_pos) h.H_pos.le

end Ok

private theorem reg_a : CAt ⊤ a p := contDiffAt_fst.mul contDiffAt_snd.snd
private theorem reg_H : CAt ⊤ H p := contDiffAt_const.sub reg_a

namespace Ok
variable (h : Ok p)
include h

private theorem reg_goal : CAt ⊤ goal p :=
  ((tort_reg h.small).comp (f := fun x => (a x, 1)) p
    (reg_a.prodMk contDiffAt_const)).sub
      ((contDiffAt_snd.fst.mul contDiffAt_snd.snd).div_const 2)

theorem local_ok : ∀ᶠ x in 𝓝 p, Ok x := by
  filter_upwards [reg_a.continuousAt.eventually (gt_mem_nhds h.small),
    (reg_a.prodMk h.reg_goal).continuousAt.eventually h.valid.local_inv.2]
  exact fun _ => Ok.mk

theorem reg_R : CAt ⊤ R p :=
  h.valid.local_inv.1.comp (f := fun x => (a x, goal x)) p (reg_a.prodMk h.reg_goal)

theorem reg_invR : CAt ⊤ invR p := h.reg_R.inv h.R_pos.ne'

private theorem reg_s : CAt ⊤ s p := contDiffAt_fst.div reg_H h.H_pos.ne'

private theorem reg_B : CAt ⊤ B p :=
  (contDiffAt_snd.fst.div_const 2).add <|
    contDiffAt_fst.mul <|
      ((h.reg_R.sub reg_a).log (sub_pos.mpr h.R_gt).ne').sub (reg_H.log h.H_pos.ne')

private theorem reg_n : CAt ⊤ n p := h.reg_B.mul h.reg_invR

theorem reg_chi : CAt ⊤ chi p :=
  h.reg_n.mul (contDiffAt_const.sub ((contDiffAt_snd.snd.mul h.reg_s).mul h.reg_invR))

theorem reg_f : CAt ⊤ f p :=
  contDiffAt_const.sub (((contDiffAt_snd.snd.pow 2).mul h.reg_s).mul h.reg_n)

theorem reg_F : CAt ⊤ F p := h.reg_f.log h.f_pos.ne'

theorem reg_ss : CAt ⊤ ss p := (reg_H.mul h.reg_invR).div_const 2

theorem reg_ll : CAt ⊤ ll p :=
  (h.reg_s.neg.mul h.reg_n).mul (contDiffAt_const.add h.reg_invR)

theorem reg_rho : CAt ⊤ rho p := contDiffAt_fst.neg.mul (h.reg_invR.pow 3)

end Ok

/-! ### Incoming derivative -/

def In (p : Param) (t : ℝ) : Param := (p.1, t, p.2.2)

namespace Ok
variable (h : Ok p)
include h

theorem u_R : HasDerivAt (R ∘ In p) (-p.2.2 * (f p * H p) / 2) p.2.1 := by
  have dg := (((hasDerivAt_id' p.2.1).mul_const p.2.2).div_const 2).const_sub
    (tort (a p) 1)
  apply (h.valid.deriv.comp p.2.1 dg).congr_deriv
  rw [h.f_eq]
  change (R p - a p) / R p * _ = _
  ring

theorem u_invR : HasDerivAt (invR ∘ In p) (invR p * (p.2.2 * f p * ss p)) p.2.1 := by
  apply (h.u_R.inv h.R_pos.ne').congr_deriv
  simp only [Function.comp_apply, In, Prod.mk.eta, ss, invR, div_eq_mul_inv]
  ring

private theorem u_B : HasDerivAt (B ∘ In p) (f p * H p / 2) p.2.1 := by
  apply (((hasDerivAt_id' p.2.1).div_const 2).add
    ((((h.u_R.sub_const (a p)).log (sub_pos.mpr h.R_gt).ne').sub_const
      (Real.log (H p))).const_mul p.1)).congr_deriv
  rw [h.f_eq]
  have hR := h.R_pos.ne'
  have ha := (sub_pos.mpr h.R_gt).ne'
  simp only [Function.comp_apply, In, Prod.mk.eta]
  field_simp
  unfold a
  ring

private theorem u_n : HasDerivAt (n ∘ In p) (invR p * f p * ss p) p.2.1 := by
  apply (h.u_B.mul h.u_invR).congr_deriv
  simp only [Function.comp_apply, In, Prod.mk.eta, ss]
  have e := h.invR_alt
  unfold n at e
  linear_combination -f p * H p / 2 * invR p * e

theorem u_ll : HasDerivAt (ll ∘ In p) (f p * rho p) p.2.1 := by
  apply ((h.u_n.const_mul (-s p)).mul (h.u_invR.const_add 1)).congr_deriv
  simp only [Function.comp_apply, In, Prod.mk.eta, rho, ss]
  rw [← h.sH, h.invR_alt]
  ring

theorem u_ss : HasDerivAt (ss ∘ In p) (f p * (p.2.2 * (ss p) ^ 2)) p.2.1 := by
  apply ((h.u_invR.const_mul (H p)).div_const 2).congr_deriv
  unfold ss
  ring

theorem u_rho :
    HasDerivAt (rho ∘ In p) (f p * (3 * p.2.2 * ss p * rho p)) p.2.1 := by
  apply ((h.u_invR.pow 3).const_mul (-p.1)).congr_deriv
  simp only [Function.comp_apply, In, Prod.mk.eta, rho]
  ring

end Ok

/-! ### Outgoing derivative -/

def Out (p : Param) (t : ℝ) : Param := (p.1, p.2.1, t)

private theorem dOut : DifferentiableAt ℝ (Out p) p.2.2 := by
  unfold Out
  fun_prop

private theorem y_a : HasDerivAt (a ∘ Out p) p.1 p.2.2 :=
  ((hasDerivAt_id' p.2.2).const_mul p.1).congr_deriv (mul_one _)

private theorem y_H : HasDerivAt (H ∘ Out p) (-p.1) p.2.2 := y_a.const_sub 1

namespace Ok
variable (h : Ok p)
include h

private theorem y_R_of {d} (hb : HasDerivAt (B ∘ Out p) d p.2.2) :
    HasDerivAt (R ∘ Out p) (-(B p + p.2.2 * d)) p.2.2 := by
  have e := ((hasDerivAt_id' p.2.2).mul hb).const_sub 1
  rw [one_mul] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [dOut.continuousAt.eventually h.local_ok] with y hy
  exact hy.R_eq

private theorem y_B : HasDerivAt (B ∘ Out p) (-s p * n p) p.2.2 := by
  let d := deriv (B ∘ Out p) p.2.2
  have hb : HasDerivAt (B ∘ Out p) d p.2.2 :=
    ((h.reg_B.differentiableAt (by simp)).comp _ dOut).hasDerivAt
  have hr := h.y_R_of hb
  have hH := h.H_pos.ne'
  have ha := (sub_pos.mpr h.R_gt).ne'
  -- Differentiating B's definition gives a linear equation for d.
  have he := hb.unique (((((hr.sub y_a).log ha).sub
    (y_H.log hH)).const_mul p.1).const_add (p.2.1 / 2))
  simp only [Pi.sub_apply, Function.comp_apply, Out, Prod.mk.eta] at he
  apply hb.congr_deriv
  have hR := h.R_pos.ne'
  unfold s n invR
  linear_combination (norm := (field_simp; unfold H a; ring))
    (R p - a p) / R p * he + p.1 ^ 2 / (R p * H p) * h.R_eq

theorem y_invR : HasDerivAt (invR ∘ Out p) (invR p * chi p) p.2.2 := by
  apply ((h.y_R_of h.y_B).inv h.R_pos.ne').congr_deriv
  simp only [Function.comp_apply, Out, Prod.mk.eta, chi, n, invR, div_eq_mul_inv]
  ring

private theorem y_n : HasDerivAt (n ∘ Out p) (n p * (chi p - s p * invR p)) p.2.2 := by
  apply (h.y_B.mul h.y_invR).congr_deriv
  simp only [Function.comp_apply, Out, Prod.mk.eta, n]
  ring

private theorem y_s : HasDerivAt (s ∘ Out p) ((s p) ^ 2) p.2.2 := by
  apply ((hasDerivAt_const p.2.2 p.1).div y_H h.H_pos.ne').congr_deriv
  simp only [Function.comp_apply, Out, Prod.mk.eta, s]
  ring

theorem y_chi :
    HasDerivAt (chi ∘ Out p) ((chi p) ^ 2 + ll p * (1 + p.2.2 * chi p)) p.2.2 := by
  have d := ((hasDerivAt_id' p.2.2).mul h.y_s).mul h.y_invR
  apply (h.y_n.mul (d.const_sub 1)).congr_deriv
  simp only [Function.comp_apply, Out, Prod.mk.eta, Pi.mul_apply]
  unfold ll chi
  rw [h.invR_alt]
  ring

theorem y_F : HasDerivAt (F ∘ Out p) (p.2.2 * ll p) p.2.2 := by
  have d := (((hasDerivAt_id' p.2.2).pow 2).mul h.y_s).mul h.y_n
  apply ((d.const_sub 1).log h.f_pos.ne').congr_deriv
  apply (div_eq_iff h.f_pos.ne').mpr
  simp only [Function.comp_apply, Out, Prod.mk.eta, Pi.mul_apply, Pi.pow_apply, f, ll, chi]
  rw [h.invR_alt]
  ring

theorem y_rho :
    HasDerivAt (rho ∘ Out p) (3 * chi p * rho p) p.2.2 := by
  apply ((h.y_invR.pow 3).const_mul (-p.1)).congr_deriv
  simp only [Function.comp_apply, Out, Prod.mk.eta, rho]
  ring

theorem y_ss :
    HasDerivAt (ss ∘ Out p) ((-p.1 * invR p + H p * invR p * chi p) / 2) p.2.2 := by
  apply ((y_H.mul h.y_invR).div_const 2).congr_deriv
  simp only [Function.comp_apply, Out, Prod.mk.eta]
  ring

end Ok

/-! ### Scri and zero mass -/

section
variable (M u : ℝ)

@[simp] lemma a_scri : a (M, u, 0) = 0 := mul_zero _

@[simp] lemma H_scri : H (M, u, 0) = 1 := by simp [H]

@[simp] lemma goal_scri : goal (M, u, 0) = 1 := by simp [goal]

theorem ok_scri : Ok (M, u, 0) where
  small := by simp
  valid := by simpa only [a_scri, goal_scri] using valid_zero zero_lt_one

@[simp] lemma R_scri : R (M, u, 0) = 1 := by simp [R, invTort_zero]

@[simp] lemma invR_scri : invR (M, u, 0) = 1 := by simp [invR]

@[simp] lemma chi_scri : chi (M, u, 0) = u / 2 := by simp [chi, n, B]

@[simp] lemma F_scri : F (M, u, 0) = 0 := by simp [F, f]

@[simp] lemma ss_scri : ss (M, u, 0) = 1 / 2 := by simp [ss]

@[simp] lemma rho_scri : rho (M, u, 0) = -M := by simp [rho]
end

theorem ok_flat {u y : ℝ} (h : u * y < 2) : Ok (0, u, y) where
  small := by simp [a]
  valid := by
    simp only [goal, a, zero_mul, tort_zero]
    exact valid_zero (by linarith)

/-! ### Length rescaling -/

def change (c : ℝ) (p : Param) : Param := (c * p.1, c * p.2.1, p.2.2 / c)

section
variable {c : ℝ} (hc : c ≠ 0) (p : Param)
include hc

lemma a_change : a (change c p) = a p := by
  simp only [a, change]
  field_simp

lemma goal_change : goal (change c p) = goal p := by
  unfold goal
  rw [a_change hc]
  congr 2
  simp only [change]
  field_simp

lemma R_change : R (change c p) = R p := by
  simp only [R, a_change hc, goal_change hc]

lemma invR_change : invR (change c p) = invR p := by simp only [invR, R_change hc]

lemma H_change : H (change c p) = H p := by simp only [H, a_change hc]

private lemma n_change : n (change c p) = c * n p := by
  simp only [n, B, R_change hc, a_change hc, H_change hc, invR_change hc]
  simp only [change]
  ring

private lemma s_change : s (change c p) = c * s p := by
  simp only [s, H_change hc]
  exact mul_div_assoc ..

lemma F_change : F (change c p) = F p := by
  simp only [F, f, s_change hc, n_change hc]
  simp only [change]
  congr 2
  field_simp

lemma chi_change : chi (change c p) = c * chi p := by
  simp only [chi, n_change hc, s_change hc, invR_change hc]
  simp only [change]
  field_simp

lemma ss_change : ss (change c p) = ss p := by simp only [ss, H_change hc, invR_change hc]

lemma ll_change : ll (change c p) = c ^ 2 * ll p := by
  simp only [ll, s_change hc, n_change hc, invR_change hc]
  ring

lemma rho_change : rho (change c p) = c * rho p := by
  simp only [rho, invR_change hc]
  simp only [change]
  ring

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz
