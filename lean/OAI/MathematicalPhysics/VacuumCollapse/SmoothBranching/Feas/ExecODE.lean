module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecRounded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Short ODE computability

Euler stepping with the manuscript's small-space arithmetic
(Vm; used throughout H and C computations).
We assume computability of RHS only around the true trajectory.
We can work in absolute times (potentially large) with duration
and RHS computed using relative times.

Uses the preceding `roll` rule; here we also need ordinary
Euler analysis on a short interval (short means the duration
and rate are limited — as used e.g. for short ray flights).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}
open Set

namespace Euler

def node (s t : ℝ) (n i : ℕ) : ℝ :=
  s + i / n * (t - s)

theorem node_zero (s t : ℝ) (n : ℕ) : node s t n 0 = s := by simp [node]

theorem node_last (s t : ℝ) {n : ℕ} (hn : 0 < n) : node s t n n = t := by
  rw [node, div_self (by positivity), one_mul]; ring

theorem fraction {n i : ℕ} (hi : i ≤ n) : (i : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩

theorem node_mem (s t : ℝ) {n i : ℕ} (hi : i ≤ n) : node s t n i ∈ uIcc s t :=
  (convex_uIcc ..).add_smul_sub_mem left_mem_uIcc right_mem_uIcc (fraction hi)

theorem node_gap (s t : ℝ) (n i : ℕ) :
    node s t n (i + 1) - node s t n i = (t - s) / n := by
  unfold node
  push_cast
  ring

theorem node_mono {s t : ℝ} (h : s ≤ t) (n : ℕ) : Monotone (node s t n) := by
  intro i j e
  unfold node
  have p : 0 ≤ t - s := sub_nonneg.mpr h
  gcongr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t r L : ℝ} {u : ℝ → E} {f : ℝ × E → E}

/-- Ordinary short ODE hypotheses along one orbit, with a small tube. -/
structure Short (u : ℝ → E) (f : ℝ × E → E) (s t r L : ℝ) : Prop where
  solve : ∀ a ∈ uIcc s t, HasDerivWithinAt u (f (a, u a)) (uIcc s t) a
  rad : 0 ≤ r
  one : 1 ≤ L
  tube : ∀ a ∈ uIcc s t, ∀ x, ‖x - u a‖ ≤ r →
    DifferentiableAt ℝ f (a, x) ∧ ‖f (a, x)‖ ≤ L ∧ ‖fderiv ℝ f (a, x)‖ ≤ L

namespace Short
variable (h : Short u f s t r L)

include h

lemma nonneg : 0 ≤ L := zero_le_one.trans h.one

lemma along {a : ℝ} (ha : a ∈ uIcc s t) :
    DifferentiableAt ℝ f (a, u a) ∧ ‖f (a, u a)‖ ≤ L ∧ ‖fderiv ℝ f (a, u a)‖ ≤ L :=
  h.tube a ha _ (by simpa using h.rad)

lemma bound {a : ℝ} (ha : a ∈ uIcc s t) :
    ‖u a‖ ≤ L * |t - s| + ‖u s‖ :=
  (norm_le_norm_sub_add ..).trans (add_le_add
    (((convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le h.solve
      (fun _ hy => (h.along hy).2.1) left_mem_uIcc ha).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ha) h.nonneg)) le_rfl)

lemma along_lip {a b : ℝ} (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) :
    ‖f (b, u b) - f (a, u a)‖ ≤ (L * L) * |b - a| := by
  have g (z) (hz : z ∈ uIcc s t) :
      HasDerivWithinAt (fun x => f (x, u x))
        (fderiv ℝ f (z, u z) (1, f (z, u z))) (uIcc s t) z :=
    (h.along hz).1.hasFDerivAt.comp_hasDerivWithinAt z
      ((hasDerivWithinAt_id ..).prodMk (h.solve z hz))
  refine (convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le g ?_ ha hb
  intro z hz
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul (h.along hz).2.2 (by
      rw [Prod.norm_def]; exact max_le (by simpa using h.one) (h.along hz).2.1) (norm_nonneg _) h.nonneg)

lemma tube_lip {a : ℝ} (ha : a ∈ uIcc s t) {x : E} (hx : ‖x - u a‖ ≤ r) :
    ‖f (a, x) - f (a, u a)‖ ≤ L * ‖x - u a‖ := by
  let D := {a} ×ˢ Metric.closedBall (u a) r
  have d : Convex ℝ D := (convex_singleton a).prod (convex_closedBall ..)
  have ok : ∀ p ∈ D, DifferentiableAt ℝ f p ∧ ‖fderiv ℝ f p‖ ≤ L := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    change b = a at hb
    subst b
    obtain ⟨e, _, g⟩ := h.tube a ha z ((dist_eq_norm ..).symm.trans_le hz)
    exact ⟨e, g⟩
  have b := d.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (ok p hp).1) (fun p hp => (ok p hp).2)
    (show (a, u a) ∈ D from ⟨rfl, Metric.mem_closedBall_self h.rad⟩)
    (show (a, x) ∈ D from ⟨rfl, (dist_eq_norm ..).trans_le hx⟩)
  rwa [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at b

lemma remainder {a b : ℝ} (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) :
    ‖u b - u a - (b - a) • f (a, u a)‖ ≤ (L * L) * |b - a| * |b - a| := by
  have sub := uIcc_subset_uIcc ha hb
  have g (z) (hz : z ∈ uIcc a b) :
      HasDerivWithinAt (fun x => u x - x • f (a, u a)) (f (z, u z) - f (a, u a)) (uIcc a b) z := by
    simpa only [one_smul] using! ((h.solve z (sub hz)).mono sub).sub
      ((hasDerivWithinAt_id ..).smul_const (f (a, u a)))
  rw [sub_smul, sub_sub_sub_comm]
  exact (convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le g
    (fun z hz => (h.along_lip ha (sub hz)).trans (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc hz) (mul_self_nonneg _))) left_mem_uIcc right_mem_uIcc

lemma consistency {n i : ℕ} (hi : i < n) :
    ‖(n : ℝ) • (u (node s t n (i + 1)) - u (node s t n i)) -
      (t - s) • f (node s t n i, u (node s t n i))‖ ≤ L * L * |t - s| ^ 2 / n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_le i |>.trans_lt hi
  have b := h.remainder (node_mem _ _ hi.le) (node_mem _ _ (show i + 1 ≤ n from hi))
  rw [node_gap, abs_div, abs_of_pos hn] at b
  have c := mul_le_mul_of_nonneg_left b hn.le
  conv_lhs at c =>
    lhs; rw [←abs_of_pos hn, ←Real.norm_eq_abs]
  rw [←norm_smul, smul_sub, smul_smul, mul_div_cancel₀ _ hn.ne'] at c
  refine c.trans_eq ?_
  field_simp

end Short

open Real (exp)

private theorem gronwall {n j : ℕ} (hn : 0 < (n : ℝ)) (hj : j ≤ n)
    (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (step : ∀ i < j, (n : ℝ) * e (i + 1) ≤ n * e i + c * e i + δ) :
    e j ≤ (e 0 + δ) * exp (c + 1) := by
  let d := (c + 1) / n
  have bound (i) (hi : i ≤ j) : e i + δ ≤ (e 0 + δ) * exp (i * d) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul _ _ d, one_mul, Real.exp_add, ←mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi)) (Real.exp_pos _).le)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (add_nonneg (he i) hd))
      apply le_of_mul_le_mul_left _ hn
      have eq : (n : ℝ) * ((e i + δ) * (d + 1)) = ((n : ℝ) + c + 1) * (e i + δ) := by
        dsimp only [d]; field_simp; ring
      rw [eq]
      linarith only [step i hi, he i, mul_nonneg hc hd]
  refine ((le_add_of_nonneg_right hd).trans (bound j le_rfl)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (he 0) hd)
  rw [Real.exp_le_exp, show d = (c + 1) / n from rfl, ← mul_div_assoc, div_le_iff₀ hn, mul_comm]
  gcongr

private theorem compare (a b x y fa fx : E)
    (n s c ε δ : ℝ) (hn : 0 ≤ n)
    (lip : ‖fx - fa‖ ≤ c * ‖x - a‖)
    (da : ‖n • (b - a) - s • fa‖ ≤ ε)
    (dx : ‖n • (y - x) - s • fx‖ ≤ δ) :
    n * ‖y - b‖ ≤ n * ‖x - a‖ + |s| * c * ‖x - a‖ + (δ + ε) := by
  calc
    _ = ‖n • (x - a) + s • (fx - fa) +
        ((n • (y - x) - s • fx) - (n • (b - a) - s • fa))‖ := by
      nth_rw 1 [← abs_of_nonneg hn]
      rw [← Real.norm_eq_abs, ←norm_smul]
      congr 1
      simp only [smul_sub]
      abel
    _ ≤ _ :=
      (norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, mul_assoc]
          gcongr))
        ((norm_sub_le ..).trans (add_le_add dx da)))

theorem Short.stable (h : Short u f s t r L)
    {n j : ℕ} (hn : 0 < (n : ℝ)) (hj : j ≤ n)
    (v : ℕ → E) (prior : ∀ i < j, ‖v i - u (node s t n i)‖ ≤ r)
    {δ : ℝ} (hd : 0 ≤ δ)
    (err : ∀ i < j, ‖(n : ℝ) • (v (i + 1) - v i) - (t - s) • f (node s t n i, v i)‖ ≤ δ) :
    ‖v j - u (node s t n j)‖ ≤
      (‖v 0 - u (node s t n 0)‖ + (δ + L * L * |t - s| ^ 2 / n)) * exp (|t - s| * L + 1) := by
  have := h.nonneg
  exact gronwall hn hj (fun i => ‖v i - u (node s t n i)‖) (fun _ => norm_nonneg _)
    (mul_nonneg (abs_nonneg _) h.nonneg) (add_nonneg hd (by positivity))
    (fun i hi =>
      compare _ _ _ _ _ _ _ _ _ _ _ hn.le
        (h.tube_lip (node_mem _ _ (hi.le.trans hj)) (prior i hi))
        (h.consistency (hi.trans_le hj)) (err i hi))

end Euler

open Euler

theorem Safe.frac (P : Plan) {n i : Var ℕ} (hn : Safe P W n) (hi : Runs P W i)
    (b : Here W (i ≤ n)) : Comp P W ((i : ℝ) / (n : ℝ)) := by
  apply ((ExactRat.nat (hn.down hi b)).div (.nat hn)).feasible P
  intro _ a
  have : Ev (0 ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1) := filter_all _ => fraction ¡(b.ev a)
  ugrow [this]

theorem Comp.node_rel {s t : Var ℝ} (duration : Comp P W (t - s))
    {n i : Var ℕ} (hn : Safe P W n) (hi : Runs P W i)
    (b : Here W (i ≤ n)) : Comp P W (node s t n i - s) :=
  ((hn.frac P hi b).mul duration).congr (here_all by simp [node])

theorem Comp.euler_node {s t : Var ℝ} (cs : Comp P W s) (ct : Comp P W t)
    {n i : Var ℕ} (hn : Safe P W n) (hi : Runs P W i)
    (b : Here W (i ≤ n)) : Comp P W (node s t n i) :=
  cs.add ((hn.frac P hi b).mul (ct.sub cs))

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

/-- Short ODE stepping criterion. Analytic estimates in `Short`;
rate allowed provided Gronwall amplification moderate. -/
theorem Comp.ode (P : Plan) (dim : SmallDim P E) {s t : Var ℝ}
    (u : Vars (ℝ → E)) (f : Vars (ℝ × E → E))
    (init : Comp P W (u s)) (duration : Comp P W (t - s))
    (short : ∀ [Point], Active W → ∃ L : Hy ℝ,
      Ev (Short u f s t (P.base : ℝ)⁻¹ L) ∧
      L ≲[P.poly] 1 ∧ Real.exp (|t - s| * L + 1) ≲[P.poly] 1)
    (rhs : ∀ ⦃U⦄, U ⊒[P] W → ∀ (a : Var ℝ) (x : Vars E),
      Comp P U (a - s) → Comp P U x → Here U (a ∈ uIcc s t) →
      Here U (‖x - u a‖ ≤ (P.base : ℝ)⁻¹) → Comp P U (f (a, x))) :
    Comp P W (u t) := by
  have bd : Here W (1 ≤ (P.D : ℝ) ∧ (P.D : ℝ) ≤ P.D) :=
    .of fun _ => filter_all _ => ⟨(¡P.huge_D.one_lt).le, le_rfl⟩
  refine (Comp.roll P dim Safe.D.run .bigD bd (fun i => u (node s t P.D i))
    (init.congr (here_all by simp only [node_zero]))
    (fun i x => (t - s) • f (node s t P.D i, x)) ?_ ?_ ?_).congr
      (here_all congrArg u (node_last _ _ (Nat.two_pow_pos _)))
  · intro _ a i hi
    obtain ⟨L, h, b, _⟩ := short a
    have : Ev (‖u (node s t P.D i)‖ ≤ L * |t - s| + ‖u s‖) :=
      filter_all _ => (¡h).bound (node_mem _ _ ¡hi)
    ugrow [this, b, init.bound_norm a, duration.bound a]
  · intro U e i x hi bi cx ok
    exact (duration.mono e).smul (rhs e _ x
      ((duration.mono e).node_rel .D hi (here_all (¿bi).le)) cx
      (here_all node_mem _ _ (¿bi).le) ok)
  · intro _ a j v hj hz prior err
    obtain ⟨L, h, b, amp⟩ := short a
    obtain ⟨δ, d, p, e⟩ := P.poly.uniform_little (· < j)
      (fun i => ‖(P.D : ℝ) • (v (i + 1) - v i) - (t - s) • f (node s t P.D i, v i)‖)
      (fun _ => 1) (fun i hi => by ugrow [err i hi])
    have : Ev (‖v j - u (node s t P.D j)‖ ≤
        (‖v 0 - u (node s t P.D 0)‖ + (δ + L * L * |t - s| ^ 2 / P.D)) * Real.exp (|t - s| * L + 1)) :=
      filter_all _ => (¡h).stable ¡P.huge_D.pos ¡hj v ¡prior (¡p).le
        (fun i hi => by simpa using (¡e) i hi)
    ugrow [this, hz, d, b, duration.bound a, amp, P.strict_D]

/-- Computing along a short ODE. The RHS is needed computably
in a halo of the graph. Times can be specified relative to the
initial time. -/
theorem Comp.ode_short (P : Plan) {k : ℕ} (hk : k ≤ P.stage)
    (dim : SmallDim P E) {s t : Var ℝ}
    (u : Vars (ℝ → E)) (f : Vars (ℝ × E → E))
    (init : Comp P W (u s)) (duration : Comp P W (t - s))
    (short : ∀ [Point], Active W → t - s ≲[Budget.level k] 1)
    (solve : Here W (∀ a ∈ uIcc s t, HasDerivWithinAt u (f (a, u a)) (uIcc s t) a))
    (reg : ∀ [Point], Active W → ∀ (a : Hy ℝ) (x : Family E),
      Ev (a ∈ uIcc s t) → ‖x - u a‖ ≺[Budget.level k] 1 →
      Ev (DifferentiableAt ℝ f (a, x)) ∧ ‖f (a, x)‖ ≲[Budget.level k] 1 ∧
        ‖fderiv ℝ f (a, x)‖ ≲[Budget.level k] 1)
    (rhs : ∀ ⦃U⦄, U ⊒[P] W → ∀ (a : Var ℝ) (x : Vars E),
      Comp P U (a - s) → Comp P U x → Here U (a ∈ uIcc s t) →
      (∀ [Point], Active U → ‖x - u a‖ ≺[Budget.level k] 1) → Comp P U (f (a, x))) :
    Comp P W (u t) := by
  have small [Point] : ((P.base : ℝ)⁻¹) ≺[Budget.level k] 1 := by
    ugrow [P.huge_base.one_strict, (Budget.level_mono hk).trans (Budget.level_le_subpow _ P.base)]
  refine Comp.ode P dim u f init duration ?_
    (fun _ e a x ca cx ha hx => rhs e a x ca cx ha (fun z => by ugrow [hx.ev z, small]))
  intro _ z
  let ok : Family (ℝ × E → Prop) := fun y => y.1 ∈ uIcc s t ∧ ‖y.2 - u y.1‖ ≤ (P.base : ℝ)⁻¹
  have h (y : Family (ℝ × E)) (hy : Ev (ok y)) :=
    reg z y.1 y.2 hy.left (by ugrow [hy.right, small])
  obtain ⟨C, b, p, g⟩ := (Budget.level k).uniform ok
    (fun y => ‖f y‖ + ‖fderiv ℝ f y‖) (fun _ => 1)
    (fun y hy => (h y hy).2.1.add (h y hy).2.2)
  have d : Ev (∀ y, ok y → DifferentiableAt ℝ f y) :=
    ev_forall'.mpr fun y => ev_imp.mpr fun hy => (h y hy).1
  have bC := (Budget.bound_one _).mpr b
  have le := (Budget.level_mono hk).trans P.stage_le_poly
  refine ⟨C + 1, ?_, by ugrow [bC, le], ?_⟩
  · exact filter_all _ => ⟨¡(solve.ev z), by positivity, by dsimp only; linarith only [¡p],
      fun a ha x hx => by
        have m : ok (a, x) := ⟨ha, hx⟩
        have q := (le_abs_self _).trans ((¡g) _ m)
        rw [abs_one, mul_one] at q
        exact ⟨(¡d) _ m,
          (le_add_of_nonneg_right (norm_nonneg _)).trans (q.trans (le_add_of_nonneg_right zero_le_one)),
          (le_add_of_nonneg_left (norm_nonneg _)).trans (q.trans (le_add_of_nonneg_right zero_le_one))⟩⟩
  · have amp : |t - s| * (C + 1) + 1 ≲[Budget.level k] 1 := by ugrow [short z, bC]
    obtain ⟨D, hD, e⟩ := (Budget.bound_one _).mp amp
    have : Ev (Real.exp (|t - s| * (C + 1) + 1) ≤ Real.exp D) :=
      filter_all _ => Real.exp_le_exp.mpr ((le_abs_self _).trans ¡e)
    exact .trans (.of_le (.of_forall (Real.exp_pos _).le) this) ((hD.map Real.exp).level_bound.mono le)

/-- Short ODE with `JetAt` hypothesis at a fixed space. -/
theorem Comp.ode_jet (P : Plan) {k : ℕ} (hk : k ≤ P.stage)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coords X] [CoordSpace X]
    {s t : Var ℝ}
    (u : Var (ℝ → X)) (f : Var (ℝ × X → X))
    (init : Comp P W (u s)) (duration : Comp P W (t - s))
    (short : ∀ [Point], Active W → t - s ≲[Budget.level k] 1)
    (solve : Here W (∀ a ∈ uIcc s t, HasDerivWithinAt u (f (a, u a)) (uIcc s t) a))
    (reg : ∀ [Point], Active W → ∀ (a : Hy ℝ) (x : Hy X),
      Ev (a ∈ uIcc s t) → ‖x - u a‖ ≺[Budget.level k] 1 →
      JetAt (Budget.level k) 1 1 f (a, x))
    (rhs : ∀ ⦃U⦄, U ⊒[P] W → ∀ (a : Var ℝ) (x : Var X),
      Comp P U (a - s) → Comp P U x → Here U (a ∈ uIcc s t) →
      (∀ [Point], Active U → ‖x - u a‖ ≺[Budget.level k] 1) → Comp P U (f (a, x))) :
    Comp P W (u t) := by
  refine Comp.ode_short P hk .fixed u f init duration short solve ?_ rhs
  intro _ z a x ha hx
  have h := reg z a x ha hx
  exact ⟨filter_all _ => (¡h.cd).differentiableAt (by simp), h.val, (JetAt.fderiv (k := 0) h).val⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
