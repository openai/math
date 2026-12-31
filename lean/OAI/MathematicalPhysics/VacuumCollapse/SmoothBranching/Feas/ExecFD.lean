module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat

/-!
# Finite differences

Computability of derivatives. In particular, to take derivatives
of order even beyond the precision level (so that each lost bit
per differentiation might accumulate to much more than the
available precision), we use a sufficiently high-order stencil,
with spacing adjusted to the order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

variable {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]

namespace Comp
open scoped Ultra.LocalTactic

/-! ## Limit -/

/-- A variant of closure under approximation, via underspill:
computable sequence on the precision cut, errors negligible beyond. -/
theorem lim {x : Vars E} (y : Vars (ℕ → E))
    (calcable : ∀ m : Hy ℕ, Std P.k m → Comp P W (y m))
    (approximation : ∀ m : Hy ℕ, Std P.stage m → ¬ Std P.k m →
      ∀ [Point], Active W → ‖x - y m‖ ≺[P.poly] 1) :
    Comp P W x := by
  refine closed fun n hn => ?_
  have : ∃ m : Hy ℕ, Std P.k m ∧ Here W (‖x - y m‖ ≤ P.step n) := by
    by_contra bad
    have h : ∀ m : Hy ℕ, Std P.k m → ¬Here W (‖x - y m‖ ≤ P.step n) :=
      fun m hm e => bad ⟨m, hm, e⟩
    obtain ⟨m, hm, non, fail⟩ := P.overspill h (by show_local)
    exact fail (.of fun a => by ugrow [approximation m hm non a, P.same_step hn, (P.step_pos n).ev])
  obtain ⟨m, hm, b⟩ := this
  exact ⟨_, calcable m hm, fun a => by ugrow [b.ev a]⟩

end Comp

theorem Plan.neglig_step (P : Plan) {m : Hy ℕ} (non : ¬ Std P.k m) [Point] :
    P.step m ≺[P.poly] 1 :=
  P.strict_one.mpr fun n hn =>
    let h := P.step_anti ((not_std_iff.mp non n hn).mono LT.lt.le)
    filter_all _ => by rw [abs_of_pos ¡(P.step_pos m).ev]; exact ¡h.ev

namespace Comp

/-! ## First differences -/

/-- Compute a coefficient `x` by small positive differences. `m₀` specifies
how small (sample for `t ≤ P.step m₀`). -/
theorem difference {x : Vars E} (f : Vars (ℝ → E)) {m₀ : Hy ℕ}
    (hm₀ : Std P.k m₀)
    (error : ∀ [Point], Active W → ∀ t : Hy ℝ, Ev (0 < t) → t ≺[P.poly] 1 →
      ‖f t - f 0 - t • x‖ ≺[P.poly] t)
    (sample : ∀ t : Var ℝ, Comp P W t → Here W (0 ≤ t ∧ t ≤ P.step m₀) → Comp P W (f t)) :
    Comp P W x := by
  let s : Var (ℕ → ℝ) := fun m => ((P.base : ℝ) ^ (m₀ + m))⁻¹
  refine lim (fun m => (s m)⁻¹ • (f (s m) - f 0)) ?_ ?_
  · intro m hm
    have std : Std P.k (m₀ + m) := by ustd [hm₀, hm]
    have cs := step (P := P) (W := W) std
    have q : Across (s m ≤ P.step m₀) := P.step_anti (.of_forall (Nat.le_add_right ..))
    exact (cs.inv fun _ => (P.same_step std).2).smul
      ((sample _ cs (here_all ⟨le_of_lt ¡(P.step_pos (m₀ + m)), ¡q⟩)).sub
        (sample 0 zero (here_all ⟨le_rfl, le_of_lt ¡(P.step_pos m₀)⟩)))
  · intro m _ non _ a
    let t : Hy ℝ := s m
    have p : Ev (0 < t) := (P.step_pos (m₀ + m)).ev
    have e := error a t p (P.neglig_step (fun h => non (h.of_le (.of_forall (Nat.le_add_left ..)))))
    have : Ev (‖x - t⁻¹ • (f t - f 0)‖ = |t⁻¹| * ‖f t - f 0 - t • x‖) := filter_all _ => by
      rw [norm_sub_rev, ← Real.norm_eq_abs, ← norm_smul, smul_sub t⁻¹ _ (t • x), inv_smul_smul₀ (¡p).ne']
    change ‖x - t⁻¹ • (f t - f 0)‖ ≺[P.poly] 1
    ugrow [this, e]

open Metric
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem quadratic {b : Budget} (f : Hy (X → Y)) (x y : Hy X)
    (h : ∀ z : Hy X, Ev (z ∈ closedBall x ‖y - x‖) → JetAt b 2 1 f z) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≲[b] ‖y - x‖ ^ 2 := by
  obtain ⟨C, bc, p, H⟩ := jetAt_uniform b (fun z => z ∈ closedBall x ‖y - x‖)
    (fun _ => 2) (fun _ => 1) (fun _ => f) (fun z => z) h
  refine ⟨C, b.bound_one.mp bc, p, ?_⟩
  simp only [abs_one, mul_one] at H
  filter_upwards [p, H] with i pc H
  rw [abs_norm, abs_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  have cv := convex_closedBall x ‖y - x‖
  have hx := mem_closedBall_self (x := x) (norm_nonneg (y - x))
  refine cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (H z hz).1.differentiableAt (by norm_num)) (fun z hz => ?_) hx (by
      rw [mem_closedBall, dist_eq_norm])
  have d := cv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) (C := C)
    (fun z hz => ((H z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (fun z hz => (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans (H z hz).2)) hx hz
  rw [mem_closedBall, dist_eq_norm] at hz
  exact d.trans (mul_le_mul_of_nonneg_left hz pc.le)

variable [Coords X] [CoordSpace X] [Coords Y] [CoordSpace Y] {x v : Var X}

theorem fderiv_ball (f : Var (X → Y)) (cv : Comp P W v) (R : Var ℝ)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] R)
    (jet : ∀ [Point], Active W → ∀ y : Hy X, ‖y‖ ≺[P.poly] 1 → JetAt P.poly 2 1 f (x + y))
    (sample : ∀ y : Var X, Comp P W y → Here W (‖y‖ ≤ |R|) → Comp P W (f (x + y))) :
    Comp P W (fderiv ℝ f x v) := by
  have grow [Point] (a : Active W) : ‖v‖ ≲[P.poly] 1 := cv.bound_norm a
  have pos [Point] : Ev (1 ≤ 1 + ‖v‖) := .of_forall (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨m, hm, h⟩ := exists_step (P := P) (W := W) (x := R / (1 + ‖v‖))
    (fun a => by ugrow [sep a, pos, grow a])
  refine difference (fun t => f (x + t • v)) hm ?_ ?_
  · intro _ a t pt ht
    have s : ‖t • v‖ ≲[P.poly] t := by
      simp only [norm_smul, Real.norm_eq_abs]
      ugrow [grow a]
    have q := quadratic (b := P.poly) f x (x + t • v) fun z hz => by
      simp only [add_sub_cancel_left, mem_closedBall, dist_eq_norm] at hz
      simpa only [add_sub_cancel] using jet a (z - x) (by ugrow [hz, s, ht])
    simp only [add_sub_cancel_left, map_smul] at q
    simp only [zero_smul, add_zero]
    ugrow [s, q, pt, ht]
  · intro t ct mem
    refine sample _ (ct.smul cv) (.of fun a => ?_)
    have m := mem.ev a
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [m.left, m.right, h a, pos]

/-- Computability of first derivative in a computable direction.
The basepoint itself need not be computable. -/
protected theorem fderiv (f : Var (X → Y)) (cv : Comp P W v)
    (jet : ∀ [Point], Active W → ∀ y : Hy X, ‖y‖ ≺[Budget.level P.stage] 1 →
      JetAt P.poly 2 1 f (x + y))
    (sample : ∀ y : Var X, Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1) → Comp P W (f (x + y))) :
    Comp P W (fderiv ℝ f x v) :=
  fderiv_ball f cv (P.base : ℝ)⁻¹ (fun _ => by ugrow [P.same_base])
    (fun a y s => jet a y (by ugrow [P.stage_le_poly, s]))
    fun y c h => sample y c fun a => by
      ugrow [h.ev a, P.huge_base.one_strict, Budget.level_le_subpow P.stage P.base]

protected theorem deriv (f : Var (ℝ → Y)) {x : Var ℝ}
    (jet : ∀ [Point], Active W → ∀ y : Hy ℝ, y ≺[Budget.level P.stage] 1 →
      JetAt P.poly 2 1 f (x + y))
    (sample : ∀ y : Var ℝ, Comp P W y →
      (∀ [Point], Active W → y ≺[Budget.level P.stage] 1) → Comp P W (f (x + y))) :
    Comp P W (deriv f x) :=
  Comp.fderiv f one (fun a y h => jet a y (by ugrow [h]))
    fun y c h => sample y c fun a => by ugrow [h a]

end Comp

/-! ## Stencil spacing

Order `d`, guard derivatives `g`, both standard at the program level.
Use a spacing `r` with

`step (m+2) ≤ r^g ≤ step (m+1)`.

Thus:
* `r` is infinitesimal even at the program level.
* If `m` is beyond the precision cut, then `r^g` is negligible.
* If `m` and the ratio `d/g` are standard/bounded at precision level,
  we can still compute with `(r^d)⁻¹`.
-/

private def den (P : Plan) : Var (ℕ → ℕ → ℕ) :=
  fun g m => 2 ^ (P.index * (m + 1) / g + 1)

private def spacing (P : Plan) : Var (ℕ → ℕ → ℝ) :=
  fun g m => (den P g m : ℝ)⁻¹

variable {d g : Hy ℕ}

private theorem den_le (pg : Ev (0 < g)) (sg : Std P.stage g) (m : Hy ℕ) :
    Across (P.base ^ (m + 1) ≤ den P g m ^ g ∧ den P g m ^ g ≤ P.base ^ (m + 2)) :=
  filter_all _ => by
    intro
    have late : g ≤ P.index := le_of_lt ¡(P.late _ sg)
    simp only [den, Model.base, ← pow_mul]
    constructor
    · apply pow_le_pow_right₀ (by decide)
      exact le_of_lt ((Nat.div_lt_iff_lt_mul ¡pg).mp (Nat.lt_succ_self _))
    · apply pow_le_pow_right₀ (by decide)
      rw [add_mul, one_mul, Nat.mul_succ _ (m + 1)]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) late

section
variable (P) (pg : Ev (0 < g)) (sg : Std P.stage g)

include pg sg in
private theorem exact_spacing {m : Hy ℕ} (hm : Std P.stage m) :
    ExactRat P W (spacing P g m) := by
  refine (ExactRat.nat ?_).inv
  have run : Safe P W (P.index * (m + 1) / g + 1) :=
    ((Safe.index.mul ((Safe.std hm).add (.const 1))).div (.std sg)).add (.const 1)
  refine Safe.of_mod ((Runs.const 2).pow_mod run.run) (.const 1) ?_
  have late := P.base_pow_lt_D (hm.map (· + 2))
  exact here_all calc
    den P g m ≤ _ := Nat.le_self_pow (¡pg).ne' _
    _ ≤ _ := (show _ ∧ _ from ¡(den_le pg sg m)).2
    _ ≤ _ := le_trans (le_of_lt ¡late) (pow_one _).ge

private theorem spacing_range [Point] (g m : Hy ℕ) :
    Ev (0 < spacing P g m ∧ spacing P g m ≤ 1) :=
  filter_all _ => by
    have p : (1 : ℝ) ≤ den P g m := by exact_mod_cast Nat.two_pow_pos _
    exact ⟨inv_pos.mpr (one_pos.trans_le p), inv_le_one_of_one_le₀ p⟩

include pg sg in
private theorem sandwich [Point] (m : Hy ℕ) :
    Ev (P.step (m + 2) ≤ spacing P g m ^ g ∧ spacing P g m ^ g ≤ P.step (m + 1)) :=
  filter_all _ => by
    rw [spacing, inv_pow]
    obtain ⟨l, u⟩ := (¡(den_le pg sg m).ev)
    have p := pow_pos ¡P.huge.pos (m + 1)
    have l' : (P.base : ℝ) ^ (m + 1) ≤ (den P g m : ℝ) ^ g := by exact_mod_cast l
    exact ⟨inv_anti₀ (p.trans_le l') (by exact_mod_cast u), inv_anti₀ p l'⟩

include pg sg

private theorem spacing_small [Point] (m : Hy ℕ) :
    spacing P g m ≺[Budget.level P.stage] 1 := by
  have e : Ev (spacing P g m ^ g ≤ (P.base : ℝ)⁻¹) := filter_all _ => by
    refine (¡(sandwich P pg sg m)).2.trans (inv_anti₀ ¡P.huge.pos ?_)
    rw [pow_succ]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (¡P.huge.one_lt).le)
  intro bad
  have b : 1 ≲[Budget.level P.stage] spacing P g m ^ g := by
    simpa only [one_pow, Real.rpow_natCast] using
      bad.rpow (Budget.level_powers _) (sg.map Nat.cast) (.of_forall (Nat.cast_nonneg _))
        ((spacing_range P g m).left.mono le_of_lt)
  have p : Ev (0 < spacing P g m ^ g) := (spacing_range P g m).left.mono (pow_pos · _)
  apply P.huge_base.one_strict
  ugrow [p, e, b, Budget.level_le_subpow P.stage P.base]

private theorem spacing_guard [Point] {m : Hy ℕ} (non : ¬Std P.k m) :
    spacing P g m ^ g ≺[P.poly] 1 := by
  have h := sandwich P pg sg m
  have s := P.neglig_step (m := m + 1) (fun h => non (h.of_le (.of_forall (Nat.le_succ _))))
  ugrow [s, h.left, h.right, (P.step_pos (m + 2)).ev]

private theorem comp_spacing {m : Hy ℕ} (hm : Std P.k m) (sd : Std P.stage d)
    (ratio : ∃ a : Hy ℕ, Std P.k a ∧ Ev (d ≤ g * a)) :
    Comp P W (spacing P g m) ∧ Comp P W ((spacing P g m ^ d)⁻¹) := by
  have ex := exact_spacing (W := W) P pg sg (hm.mono P.early.le)
  refine ⟨ex.feasible P (fun _ => by ugrow [(spacing_range P g m).left, (spacing_range P g m).right]),
    (ex.pow sd).inv.feasible P fun _ => ?_⟩
  obtain ⟨a, sa, h⟩ := ratio
  have ss : Std P.k ((m + 2) * a) := by ustd [hm, sa]
  have b : Ev (P.step ((m + 2) * a) ≤ spacing P g m ^ d) := filter_all _ => calc
    _ = P.step (m + 2) ^ a := by simp only [Plan.step, pow_mul, inv_pow]
    _ ≤ spacing P g m ^ (g * a) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (¡(P.step_pos (m + 2)).ev).le (¡(sandwich P pg sg m)).1 _
    _ ≤ _ := pow_le_pow_of_le_one (¡(spacing_range P g m)).1.le (¡(spacing_range P g m)).2 ¡h
  ugrow [b, P.same_step ss, (P.step_pos ((m + 2) * a)).ev]

end

open Taylor

/-! ## High stencil -/

/-- Norm sum bound. -/
theorem sum_bound {α F : Hy Type} [∀ [UIdx], Nonempty α]
    [∀ [UIdx], NormedAddCommGroup F] {b : Budget} {s : Family (Finset α)}
    (f : Family (α → F)) (hs : Nat.cast s.card ≲[b] 1) {C : Hy ℝ}
    (h : ∀ i : Family α, Ev (i ∈ s) → ‖f i‖ ≲[b] C) :
    ‖∑ i ∈ s, f i‖ ≲[b] C := by
  obtain ⟨a, ha, _, e⟩ := b.uniform (· ∈ s) (fun i => ‖f i‖) (fun _ => C) h
  have : Ev (‖∑ i ∈ s, f i‖ ≤ s.card * (a * |C|)) := filter_all _ => by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact norm_sum_le_of_le _ fun i hi => (le_abs_self _).trans ((¡e) i hi)
  ugrow [this, hs, b.bound_one.mpr ha]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem std_node {k : ℕ} {n : Hy ℕ} (sn : Std k n) {t : Hy (Multiset ι)}
    (mem : Ev (t ∈ through ι n)) : Std k t :=
  (sn.map (fun n => (through ι n : Set (Multiset ι)))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) mem

private theorem node_near {k : ℕ} {r : Hy ℝ} {t : Hy (Multiset ι)}
    (sr : r ≺[Budget.level k] 1) (pr : Ev (0 < r)) (st : Std k t) :
    ‖r • node t‖ ≺[Budget.level k] 1 ∧ Ev (0 ≤ r • node t) := by
  constructor
  · simp only [norm_smul]
    ugrow [sr, (st.map (fun t => ‖node t‖)).level_bound]
  · exact filter_all _ => fun i => mul_nonneg (¡pr).le (Nat.cast_nonneg _)

private def stencil {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Multiset ι) (n : ℕ) (f : (ι → ℝ) → F) (r : ℝ) : F :=
  (r ^ s.card)⁻¹ • ∑ t ∈ through ι n, dual n s t • f (r • node t)

omit [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E] in
/-- Taylor estimate with budget. -/
theorem cut_bound {b : Budget} {n : Hy ℕ} {f : Family ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}
    {R : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) →
      Ev (ContDiffAt ℝ (n + 1 : ℕ) f (t • x)) ∧
      ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ ≲[b] R) :
    ‖f x - Taylor.cut n f x‖ ≲[b] R * ‖x‖ ^ (n + 1) := by
  obtain ⟨C, bC, p, B⟩ := b.uniform (· ∈ Set.Icc (0 : ℝ) 1)
    (fun t => ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖) (fun _ => R) (fun t ht => (h t ht).2)
  have cd : Ev (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) f (t • x)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).1
  refine ⟨C, bC, p, ?_⟩
  simp only [abs_norm] at B
  filter_upwards [p, B, cd] with i pi bi ci
  rw [abs_norm, abs_mul, abs_pow, abs_norm, ← mul_assoc]
  exact (norm_sub_cut_le ci bi).trans (div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos _))

omit [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E] in
private theorem stencil_error {b : Budget} {k : ℕ} (kb : Budget.level k ≤ b)
    {s : Hy (Multiset ι)} {n : Hy ℕ} {r : Hy ℝ} {f : Family ((ι → ℝ) → E)}
    (ss : Std k s) (sn : Std k n) (le : Ev (s.card ≤ n)) (gap : Ev (n + 1 = s.card + g))
    (pr : Ev (0 < r)) (sr : r ≺[Budget.level k] 1)
    (jet : ∀ y : Hy (ι → ℝ), ‖y‖ ≺[Budget.level k] 1 → Ev (0 ≤ y) →
      Ev (ContDiffAt ℝ (n + 1 : ℕ) f y) ∧
      ‖iteratedFDeriv ℝ (n + 1) f y‖ ≲[b] 1) :
    ‖coeff f s - stencil s n f r‖ ≲[b] r ^ g := by
  let e : Family (Multiset ι → E) :=
    fun t => dual n s t • (f (r • node t) - Taylor.cut n f (r • node t))
  have h : ‖∑ t ∈ through ι n, e t‖ ≲[b] r ^ (n + 1) := by
    apply sum_bound
    · exact (sn.map (fun n => ((through ι n).card : ℝ))).level_bound.mono kb
    intro t mem
    have st := std_node sn mem
    obtain ⟨near, nn⟩ := node_near sr pr st
    have q := cut_bound (b := b) (n := n) (R := 1) (f := f) (x := r • node t)
      fun u hu => jet _
        (by simp only [norm_smul] at near ⊢; ugrow [hu.left, hu.right, near])
        (filter_all _ => fun i => mul_nonneg (¡hu).1 ((¡nn) i))
    simp only [one_mul, norm_smul, mul_pow, Real.norm_eq_abs, ← abs_pow] at q
    have K : Std k (‖node t‖ ^ (n + 1)) := by ustd [st, sn]
    have L : Std k (dual n s t) := by ustd [sn, ss, st]
    simp only [e, norm_smul]
    ugrow [q, K.level_bound, L.level_bound, kb]
  have eq : Ev (‖coeff f s - stencil s n f r‖ =
      |(r ^ s.card)⁻¹| * ‖∑ t ∈ through ι n, e t‖) := filter_all _ => by
    simp only [e, smul_sub, Finset.sum_sub_distrib]
    rw [sum_dual_cut f r ¡le, ← Real.norm_eq_abs, ← norm_smul, smul_sub,
      inv_smul_smul₀ (pow_pos ¡pr _).ne', norm_sub_rev]
    rfl
  have split : Ev (r ^ (n + 1) = r ^ s.card * r ^ g) :=
    filter_all _ => by rw [¡gap, pow_add]
  ugrow [eq, split, h]

namespace Comp

/-- A standard rational-valued real. -/
theorem rational_std {x : Hy ℝ} (sx : Std P.stage x) (rat : Ev (∃ q : ℚ, (q : ℝ) = x)) :
    Comp P W x := by
  obtain ⟨q, sq, e⟩ := (sx.map (fun x (q : ℚ) => (q : ℝ) = x)).ev_exists.mp rat
  exact (rat_std sq).congr (here_all ¡e)

/-- A possibly high-order coefficient using program-stage standard
order and a sufficient guard gap (`g`). Only samples infinitesimally
close to zero, in the positive orthant, are needed. -/
theorem taylor_coeff (f : Vars ((ι → ℝ) → E))
    {s : Hy (Multiset ι)} (ss : Std P.stage s)
    (sg : Std P.stage g)
    (ratio : ∃ a : Hy ℕ, Std P.k a ∧ Ev (s.card ≤ g * a))
    (jet : ∀ [Point], Active W → ∀ y : Hy (ι → ℝ),
      ‖y‖ ≺[Budget.level P.stage] 1 → Ev (0 ≤ y) →
      Ev (ContDiffAt ℝ (s.card + g : ℕ) f y) ∧
        ‖iteratedFDeriv ℝ (s.card + g) f y‖ ≲[P.poly] 1)
    (sample : ∀ y : Var (ι → ℝ), Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1 ∧ Ev (0 ≤ y)) →
      Comp P W (f y)) :
    Comp P W (coeff f s) := by
  by_cases no : ¬Ev (0 < g)
  · obtain ⟨a, _, h⟩ := ratio
    have emp : Ev (s = 0) := filter_all _ => by
      have : g = 0 := Nat.eq_zero_of_not_pos ¡(ev_not.mpr no)
      exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa [this] using ¡h))
    refine (sample 0 zero (fun _ => ⟨by simp only [norm_zero]; ugrow [], .of_forall le_rfl⟩)).congr ?_
    exact here_all (by simp [¡emp, coeff])
  have pg := not_not.mp no
  let n : Hy ℕ := s.card + g - 1
  have sn : Std P.stage n := by dsimp [n]; ustd [ss, sg]
  have gap : Ev (n + 1 = s.card + g) := pg.mono (fun h => Nat.sub_add_cancel (by omega))
  have le : Ev (s.card ≤ n) := filter_all _ => by have := (¡pg); have := (¡gap); omega
  refine lim (fun m => stencil s n f (spacing P g m)) ?_ ?_
  · intro m hm
    obtain ⟨cr, ci⟩ := comp_spacing (W := W) P pg sg hm (ss.map Multiset.card) ratio
    refine ci.smul (sum_std _ (by ustd [sn]) _ ?_)
    intro t mem
    have st := std_node sn mem
    have cn : Comp P W (node t) :=
      pi_fixed fun i => nat_std (st.map (fun t => t.count i))
    have cd : Comp P W (dual n s t) :=
      rational_std (by ustd [sn, ss, st]) (filter_all _ => dual_rat (mem_through.mp ¡mem) s)
    exact cd.smul (sample _ (cr.smul cn) fun _ =>
      node_near (spacing_small P pg sg m) (spacing_range P g m).left st)
  · intro m _ non _ a
    have h := stencil_error P.stage_le_poly ss sn le gap
      (spacing_range P g m).left (spacing_small P pg sg m) (f := f)
      fun y hy pos => by
        obtain ⟨c, b⟩ := jet a y hy pos
        have : Ev (‖iteratedFDeriv ℝ (n + 1) f y‖ = ‖iteratedFDeriv ℝ (s.card + g) f y‖) :=
          filter_all _ => by rw [¡gap]
        exact ⟨filter_all _ => by rw [¡gap]; exact (¡c), by ugrow [this, b]⟩
    ugrow [h, spacing_guard P pg sg non]

variable {x : Var (ι → ℝ)} {l : Hy (List ι)}

theorem pds_gap (f : Vars ((ι → ℝ) → E)) (sl : Std P.stage l)
    (sg : Std P.stage g)
    (ratio : ∃ a : Hy ℕ, Std P.k a ∧ Ev (List.length l ≤ g * a))
    (jet : ∀ [Point], Active W → ∀ y : Hy (ι → ℝ),
      ‖y‖ ≺[Budget.level P.stage] 1 → Ev (0 ≤ y) →
      Ev (ContDiffAt ℝ (List.length l + g : ℕ) f (x + y)) ∧
        ‖iteratedFDeriv ℝ (List.length l + g) f (x + y)‖ ≲[P.poly] 1)
    (sample : ∀ y : Var (ι → ℝ), Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1 ∧ Ev (0 ≤ y)) →
      Comp P W (f (x + y))) :
    Comp P W (pds l f x) := by
  have shift [Point] (a : Active W) (y : Hy (ι → ℝ))
      (hy : ‖y‖ ≺[Budget.level P.stage] 1) (p : Ev (0 ≤ y)) :
      Ev (ContDiffAt ℝ (List.length l + g : ℕ) (fun z => f (x + z)) y) ∧
      ‖iteratedFDeriv ℝ (List.length l + g) (fun z => f (x + z)) y‖ ≲[P.poly] 1 := by
    obtain ⟨c, b⟩ := jet a y hy p
    refine ⟨filter_all _ => (¡c).comp y (contDiffAt_const.add contDiffAt_id), ?_⟩
    simpa only [iteratedFDeriv_comp_add_left] using b
  apply (taylor_coeff (fun y => f (x + y)) (sl.map (fun l => (l : Multiset ι))) sg ratio
    shift sample).congr
  refine .of fun a => ?_
  have c := (shift a 0 (by simp only [norm_zero]; ugrow []) (.of_forall le_rfl)).1
  exact filter_all _ => by
    rw [coeff_coe ((¡c).of_le (by exact_mod_cast Nat.le_add_right _ _)),
      pds_translate]
    simp only [add_zero]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coords Y] [CoordSpace Y]

/-- Computability of partials from computability on tiny displacements. -/
protected theorem pds (f : Var ((ι → ℝ) → Y)) (sl : Std P.stage l)
    (jet : ∀ [Point], Active W → ∀ y : Hy (ι → ℝ), ‖y‖ ≺[Budget.level P.stage] 1 →
      JetAt P.poly (2 * List.length l) 1 f (x + y))
    (sample : ∀ y : Var (ι → ℝ), Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1) →
      Comp P W (f (x + y))) :
    Comp P W (pds l f x) := by
  simp only [two_mul] at jet
  refine pds_gap f sl (sl.map List.length)
    ⟨1, .const _, filter_all _ => (mul_one _).ge⟩ ?_ ?_
  · exact fun a y h _ => ⟨(jet a y h).cd, (jet a y h).iter (.of_forall le_rfl)⟩
  · exact fun y c h => sample y c fun a => (h a).1

theorem pds_std (f : Var ((ι → ℝ) → Y)) (sl : Std P.k l)
    (jet : ∀ [Point], Active W → ∀ y : Hy (ι → ℝ), ‖y‖ ≺[Budget.level P.stage] 1 →
      JetAt P.poly (List.length l + 1) 1 f (x + y))
    (sample : ∀ y : Var (ι → ℝ), Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1) →
      Comp P W (f (x + y))) :
    Comp P W (pds l f x) :=
  pds_gap f (sl.mono P.early.le) (.const 1)
    ⟨List.length l, sl.map _, filter_all _ => (one_mul _).ge⟩
    (fun a y h _ => ⟨(jet a y h).cd, (jet a y h).iter (.of_forall le_rfl)⟩)
    fun y c h => sample y c fun a => (h a).1

/-! ## Univariate specialization -/

private def proj : (Unit → ℝ) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := LinearEquiv.funUnique Unit ℝ ℝ
  norm_map' x := by
    change ‖x ()‖ = ‖x‖
    exact le_antisymm (norm_le_pi_norm x ()) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)

private theorem replicate_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (f : ℝ → F) :
    pds (List.replicate d ()) (f ∘ proj) = (iteratedDeriv d f) ∘ proj := by
  let p := proj.toContinuousLinearEquiv
  change pds _ (f ∘ p) = _ ∘ p
  induction d with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ d ih =>
    rw [List.replicate_succ, pds_cons, ih, iteratedDeriv_succ]
    funext x
    rw [pd, p.comp_right_fderiv]
    change fderiv ℝ _ (p x) ((Pi.single () 1 : Unit → ℝ) ()) = _
    rw [Pi.single_eq_same]
    rfl

theorem iteratedDeriv_gap (f : Vars (ℝ → E)) {x : Var ℝ}
    (sd : Std P.stage d) (sg : Std P.stage g)
    (ratio : ∃ a : Hy ℕ, Std P.k a ∧ Ev (d ≤ g * a))
    (jet : ∀ [Point], Active W → ∀ y : Hy ℝ,
      y ≺[Budget.level P.stage] 1 → Ev (0 ≤ y) →
      Ev (ContDiffAt ℝ (d + g : ℕ) f (x + y)) ∧
        ‖iteratedDeriv (d + g) f (x + y)‖ ≲[P.poly] 1)
    (sample : ∀ y : Var ℝ, Comp P W y →
      (∀ [Point], Active W → y ≺[Budget.level P.stage] 1 ∧ Ev (0 ≤ y)) →
      Comp P W (f (x + y))) :
    Comp P W (iteratedDeriv d f x) := by
  let x' : Var (Unit → ℝ) := fun _ => x
  have near (y : Hy (Unit → ℝ)) (h : ‖y‖ ≺[Budget.level P.stage] 1)
      (p : Ev (0 ≤ y)) :
      proj y ≺[Budget.level P.stage] 1 ∧ Ev (0 ≤ proj y) := by
    have : Ev (|proj y| = ‖y‖) := .of_forall (proj.norm_map y)
    exact ⟨by ugrow [this, h], filter_all _ => (¡p) ()⟩
  refine (pds_gap (f ∘ proj) (x := x')
    (sd.map (fun d => List.replicate d ())) sg ?_ ?_ ?_).congr ?_
  · simpa only [List.length_replicate] using ratio
  · intro _ a y h p
    obtain ⟨c, b⟩ := jet a (proj y) (near y h p).1 (near y h p).2
    simp only [List.length_replicate, proj.norm_iteratedFDeriv_comp_right,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ⟨filter_all _ => ContDiffAt.comp (f := proj) (x' + y) ¡c proj.contDiff.contDiffAt, b⟩
  · exact fun y cy h => sample (proj y) (cy.app ()) fun a => near _ (h a).1 (h a).2
  · exact here_all congrFun (replicate_eq d f) x'

protected theorem iteratedDeriv (f : Var (ℝ → Y)) {x : Var ℝ} (sd : Std P.stage d)
    (jet : ∀ [Point], Active W → ∀ y : Hy ℝ, y ≺[Budget.level P.stage] 1 →
      JetAt P.poly (2 * d) 1 f (x + y))
    (sample : ∀ y : Var ℝ, Comp P W y →
      (∀ [Point], Active W → y ≺[Budget.level P.stage] 1) →
      Comp P W (f (x + y))) :
    Comp P W (iteratedDeriv d f x) := by
  simp only [two_mul] at jet
  refine iteratedDeriv_gap f sd sd ⟨1, .const _, .of_forall (mul_one _).ge⟩ ?_
    (fun y c h => sample y c fun a => (h a).1)
  simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact fun a y h _ => ⟨(jet a y h).cd, (jet a y h).iter (.of_forall le_rfl)⟩

theorem iteratedDeriv_std (f : Var (ℝ → Y)) {x : Var ℝ} (sd : Std P.k d)
    (jet : ∀ [Point], Active W → ∀ y : Hy ℝ, y ≺[Budget.level P.stage] 1 →
      JetAt P.poly (d + 1) 1 f (x + y))
    (sample : ∀ y : Var ℝ, Comp P W y →
      (∀ [Point], Active W → y ≺[Budget.level P.stage] 1) →
      Comp P W (f (x + y))) :
    Comp P W (iteratedDeriv d f x) := by
  refine iteratedDeriv_gap f (sd.mono P.early.le) (.const 1)
    ⟨d, sd, .of_forall (one_mul _).ge⟩ ?_ (fun y c h => sample y c fun a => (h a).1)
  simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact fun a y h _ => ⟨(jet a y h).cd, (jet a y h).iter (.of_forall le_rfl)⟩

end Comp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
