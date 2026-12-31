module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold.Read
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Rolling up weighted estimates on chambers

Some basic conversions between the X and D norms (PRS III),
including for asymptotic estimates. In particular `dn_compare`
compares weighted norms when we can compare densities pointwise.
Hypotheses on continuity and nonnegativity are only needed on
the majorant side, as the convention for Bochner integrals is
benign for upper bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow

open Ultra Set MeasureTheory

variable {b : Budget} {rel : Hy ℝ → Hy ℝ → Prop} [hr : GRel rel b]

include hr in
private theorem sqrt_one {x : Hy ℝ} (h : rel x 1) : rel (√x) 1 := by
  rcases hr.either with rfl | rfl <;> ugrow [h]

private theorem sqrt_integral_le {S T : Set (V 4)} (hs : MeasurableSet S)
    (ht : IsCompact T) (hst : S ⊆ T) {f g : V 4 → ℝ}
    (hg : ContinuousOn g T) (hg0 : ∀ x ∈ T, 0 ≤ g x)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ S, |f x| ≤ c * |g x|) :
    √(∫ x in S, f x) ≤ √c * √(∫ x in T, g x) := by
  by_cases hf : IntegrableOn f S
  · have hi : IntegrableOn (fun x => c * g x) T :=
      (continuousOn_const.mul hg).integrableOn_compact ht
    rw [← Real.sqrt_mul hc, ← integral_const_mul]
    apply Real.sqrt_le_sqrt
    refine (setIntegral_mono_on hf (hi.mono_set hst) hs (fun x hx => ?_)).trans ?_
    · exact (le_abs_self _).trans ((h x hx).trans_eq (by rw [abs_of_nonneg (hg0 x (hst hx))]))
    apply setIntegral_mono_set hi _ (.of_forall (fun _ hx => hst hx))
    exact (ae_restrict_mem ht.measurableSet).mono fun x hx => mul_nonneg hc (hg0 x hx)
  · rw [integral_undef hf, Real.sqrt_zero]
    positivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {S T : Hy (Set (V 4))} {P : Hy ℝ} {R Q : Hy (V 4 → ℝ)}
variable {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}

include hr in
theorem dn_compare_subset (hs : Ev (MeasurableSet S)) (ht : Ev (IsCompact T))
    (hst : Ev (S ⊆ T)) (hq : Ev (ContinuousOn Q T)) (hq0 : Ev (∀ x ∈ T, 0 ≤ Q x))
    (hg : Ev (ContinuousOn g T))
    (h : ∀ x : Hy (V 4), Ev (x ∈ S) →
      rel (R x * ‖f x‖ ^ 2) (Q x * ‖g x‖ ^ 2)) :
    rel (dn S R f) (dn T Q g) := by
  obtain ⟨c, hc, hc0, h⟩ := GRel.uniform (fun x => x ∈ S)
    (fun x => R x * ‖f x‖ ^ 2) (fun x => Q x * ‖g x‖ ^ 2) h
  have h' : Ev (dn S R f ≤ √c * dn T Q g) := filter_all _ =>
    sqrt_integral_le ¡hs ¡ht ¡hst ((¡hq).mul ((¡hg).norm.pow _))
      (fun x hx => mul_nonneg ((¡hq0) x hx) (sq_nonneg _)) (¡hc0).le ¡h
  refine GRel.pre (b.of_bound (.of_le (.of_forall (dn_nonneg ..)) h')) ?_
  simpa only [one_mul] using GRel.mul_left (sqrt_one hc) (.refl (dn T Q g))

include hr in
theorem dn_compare (hq : Ev (Continuous Q)) (hq0 : Ev (∀ x, 0 ≤ Q x))
    (hg : Ev (Continuous g))
    (h : ∀ x : Hy (V 4), Ev (x ∈ cell P) →
      rel (R x * ‖f x‖ ^ 2) (Q x * ‖g x‖ ^ 2)) :
    rel (dn (cell P) R f) (dn (cell P) Q g) :=
  dn_compare_subset (.of_forall (compact_cell P).measurableSet)
    (filter_all _ => compact_cell P) (.of_forall fun hx => hx)
    (hq.mono fun h => h.continuousOn) (hq0.mono fun h _ _ => h _)
    (hg.mono fun h => h.continuousOn) h

theorem dn_le_dn1 (hR : ∀ x : Hy (V 4), R x ≲[b] 1) (hf : Ev (Continuous f)) :
    dn (cell P) R f ≲[b] dn (cell P) 1 f :=
  dn_compare (.of_forall continuous_const) (.of_forall fun _ => zero_le_one)
    hf (fun x _ => (hR x).mul (.refl _))

theorem dn1_le_xn (hw : Ev (Weight P R))
    (hR : ∀ x : Hy (V 4), R x ≲[b] 1) (hf : Ev (Continuous f)) :
    dn (cell P) 1 f ≲[b] xn (cell P) R f := by
  unfold xn
  refine dn_compare (hw.mono fun h => h.cont.inv₀ (fun x => (h.pos x).ne'))
    (hw.mono fun h x => inv_nonneg.mpr (h.pos x).le) hf (fun x _ => .mul ?_ (.refl _))
  change 1 ≲[b] (R x)⁻¹
  have hx : Ev (0 < R x) := hw.mono fun h => h.pos x
  ugrow [hx, hR x]

private theorem dn_const {a : Hy ℝ} (hp : Ev (0 ≤ P)) (hc : P ≲[b] 1) :
    dn (cell P) 1 (fun _ => a) ≲[b] a := by
  have h : Ev (dn (cell P) 1 (fun _ => a) = √P * |a|) := by
    filter_upwards [hp] with _ hp
    simp only [dn, Pi.one_apply, one_mul, setIntegral_const, Cold.volume_real_cell hp,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, Real.sqrt_mul hp, Real.sqrt_sq_eq_abs]
  refine (b.of_bound (.of_ev_eq h)).trans ?_
  simpa only [one_mul] using (sqrt_one hc).mul (b.of_bound (abs_same a).1)

include hr in
theorem dn_of_point {a : Hy ℝ} (hp : Ev (0 ≤ P)) (hc : P ≲[b] 1)
    (hR : ∀ x : Hy (V 4), R x ≲[b] 1)
    (h : ∀ x : Hy (V 4), Ev (x ∈ cell P) → rel ‖f x‖ a) :
    rel (dn (cell P) R f) a := by
  refine GRel.post ?_ (dn_const hp hc)
  refine dn_compare (.of_forall continuous_const) (.of_forall fun _ => zero_le_one)
    (.of_forall continuous_const) (fun x hx => GRel.mul_right (hR x) ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  exact GRel.mul_left (h x hx) (GRel.bound (h x hx))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
