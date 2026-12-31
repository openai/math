module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierDefs

/-!
# Elementary carrier operations

Exact identities on carrier arrays (including the linear laws).
See `Carrier.Rules` for the power calculus (including compatibility
of multiplication with realization).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carrier

set_option autoImplicit false

variable {α : Type} (c : Carrier α)

/-- Scalar product lifted to arrays, using merger rule. -/
def mul (k : ℝ) (u v : α → X 4 → ℂ) : α → X 4 → ℂ :=
  c.zip k (· * ·) u v

/-- Conjugate and reverse charges. -/
def rev {E : Type} [Star E] (u : α → X 4 → E) : α → X 4 → E :=
  fun q x => star (u (c.flip q) x)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_neg (x : ℝ) : cis (-x) = star (cis x) := by
  simp only [cis, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

@[simp] theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  simp [cis, Complex.norm_exp]

@[simp] theorem norm_wave (q : α) (x : X 4) : ‖c.wave q x‖ = 1 :=
  norm_cis _

theorem wave_mul_twist (p r q : α) (x : X 4) :
    c.wave q x * c.twist p r q x = c.wave p x * c.wave r x := by
  rw [wave, twist, wave, wave, ← cis_add, ← cis_add, add_sub_cancel]

variable {E : Type} [NormedAddCommGroup E]

@[simp] theorem pure_lf (u : X 4 → E) : c.pure u c.lf = u := by simp [pure]

theorem pure_eq_zero (u : X 4 → E) {q : α} (hq : q ≠ c.lf) :
    c.pure u q = 0 := by
  simp [pure, hq]

variable [NormedSpace ℂ E]

@[simp] theorem realize_zero : c.realize (E := E) 0 = 0 := by
  funext x
  simp [realize]

section Linear

variable (u v : α → X 4 → E)

theorem realize_add : c.realize (u + v) = c.realize u + c.realize v := by
  funext x
  simp only [realize, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem realize_sub : c.realize (u - v) = c.realize u - c.realize v := by
  funext x
  simp only [realize, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem realize_neg : c.realize (-u) = -c.realize u := by
  funext x
  simp only [realize, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem realize_smul_field (a : X 4 → ℂ) :
    c.realize (fun p x => a x • u p x) = (fun x => a x • c.realize u x) := by
  funext x
  rw [realize, realize, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem realize_smul (a : ℂ) :
    c.realize (a • u) = a • c.realize u :=
  c.realize_smul_field u (fun _ => a)

theorem realize_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →ₗ[ℂ] F) :
    c.realize (fun p x => L (u p x)) = (fun x => L (c.realize u x)) := by
  funext x
  simp only [realize, map_sum, map_smul]

end Linear

theorem realize_apply {ι : Type} [Fintype ι] (u : α → X 4 → ι → E) (x : X 4) (i : ι) :
    c.realize u x i = c.realize (fun p x => u p x i) x := by
  simp only [realize, Finset.sum_apply, Pi.smul_apply]

theorem realize_pure (hl : c.lf ∈ c.charges) (hp : c.phase c.lf = 0)
    (u : X 4 → E) : c.realize (c.pure u) = u := by
  funext x
  rw [realize, Finset.sum_eq_single_of_mem c.lf hl]
  · simp only [pure_lf, wave, hp, Pi.zero_apply, cis_zero, one_smul]
  · intro q _ hq
    rw [pure_eq_zero _ _ hq, Pi.zero_apply, smul_zero]

theorem realize_rev [StarAddMonoid E] [StarModule ℂ E]
    (hf : ∀ p ∈ c.charges, c.flip p ∈ c.charges ∧ c.flip (c.flip p) = p ∧
      c.phase (c.flip p) = - c.phase p)
    (u : α → X 4 → E) :
    c.realize (c.rev u) = star (c.realize u) := by
  funext x
  change _ = star (c.realize u x)
  rw [realize, realize, star_sum]
  refine Finset.sum_nbij' c.flip c.flip
    (fun p h => (hf p h).1) (fun p h => (hf p h).1)
    (fun p h => (hf p h).2.1) (fun p h => (hf p h).2.1) ?_
  intro p hp
  simp only [rev, star_smul, wave, (hf p hp).2.2, Pi.neg_apply, cis_neg, star_star]

section Mul

variable (k : ℝ) (u v w : α → X 4 → ℂ)

theorem merge_comm (p r q : α) :
    c.merge k p r q = c.merge k r p q := by
  funext x
  unfold merge defect twist
  rw [add_comm (c.grad p x) (c.grad r x), add_comm (c.phase p x) (c.phase r x)]

theorem mul_comm : c.mul k u v = c.mul k v u := by
  funext q x
  rw [mul, zip, mul, zip, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
  rw [merge_comm, _root_.mul_comm (u p x)]

theorem mul_zero : c.mul k u 0 = 0 := by
  funext q x
  simp [mul, zip]

theorem mul_add : c.mul k u (v + w) = c.mul k u v + c.mul k u w := by
  funext q x
  simp only [mul, zip, Pi.add_apply, _root_.mul_add, smul_add, Finset.sum_add_distrib]

theorem mul_sub : c.mul k u (v - w) = c.mul k u v - c.mul k u w := by
  funext q x
  simp only [mul, zip, Pi.sub_apply, _root_.mul_sub, smul_sub, Finset.sum_sub_distrib]

theorem sub_mul : c.mul k (u - v) w = c.mul k u w - c.mul k v w := by
  rw [mul_comm, mul_sub, mul_comm c k u, mul_comm c k v]

theorem mul_smul_field (a : X 4 → ℂ) :
    c.mul k u (fun p x => a x * v p x) = (fun q x => a x * c.mul k u v q x) := by
  funext q x
  rw [mul, zip, mul, zip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (u p x), smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem mul_smul (a : ℂ) :
    c.mul k u (a • v) = a • c.mul k u v :=
  c.mul_smul_field k u v (fun _ => a)

end Mul

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carrier
