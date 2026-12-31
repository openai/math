module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro.Barrier

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro.Jets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Rank of the shear response

Auxiliary analysis for finite type of shear (ADS §I, §Y).

* `OrderAt`, `of_wide`: vanishing order modulo tiny costs, tested by values.
* `Calm.avoid`: pick the shape for the energy correction. The proof combines
  a rank test (according to latitude and flow displacement) with
  simultaneous avoidance of thin bad sets (`Barrier`).
* `threshold`: ordinary quantitative robust shear-steering theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open Filter Set
open scoped Topology ContDiff
open scoped Ultra.Grow
open Ultra FastInstances FastInstances.Normed

section Shift

/-! A way to read off vanishing orders by values, modulo tiny costs.
We evaluate at displacements which are tiny in the budget but
sufficiently large (at the top edge of those tiny values).
-/

public structure Shift (b : Budget) where
  w : Hy ℝ
  pos : Ev (0 < w)
  tiny : w ≺[b] 1

namespace Shift

variable {b : Budget}

public instance : Preorder (Shift b) where
  le s t := s.w ≲[b] t.w
  le_refl _ := by ugrow []
  le_trans _ _ _ := Budget.Bound.trans

public instance : IsDirectedOrder (Shift b) := by
  constructor
  intro s t
  by_cases h : s.w ≲[b] t.w
  · exact ⟨t, h, le_rfl⟩
  · exact ⟨s, le_rfl, show t.w ≲[b] s.w by ugrow [h]⟩

public theorem pow_pos (s : Shift b) (n : ℕ) : Ev (0 < s.w ^ n) :=
  s.pos.mono fun p => _root_.pow_pos p n

public theorem pow_lt (s : Shift b) {m n : ℕ} (l : m < n) : s.w^n ≺[b] s.w^m := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pow_succ]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | lt
    · ugrow [s.tiny, s.pow_pos m]
    · ugrow [ih lt, s.tiny]

private theorem wide [Nonempty (Shift b)] {x : Hy ℝ} (h : x ≺[b] 1) :
    ∀ᶠ s : Shift b in atTop, x ≺[b] s.w := by
  obtain ⟨t⟩ := ‹Nonempty (Shift b)›
  let u : Shift b := ⟨Real.sqrt |x| + t.w, by ugrow [t.pos], by ugrow [h, t.tiny]⟩
  filter_upwards [eventually_ge_atTop u] with s hs
  change Real.sqrt |x| + t.w ≲[b] s.w at hs
  ugrow [hs, t.pos, h]

public theorem dominates [Nonempty (Shift b)] {x : Hy ℝ} (h : x ≺[b] 1) (n : ℕ) :
    ∀ᶠ s : Shift b in atTop, x ≺[b] s.w ^ n := by
  induction n generalizing x with
  | zero => exact .of_forall fun _ => by simpa using h
  | succ n ih =>
    have a : Real.sqrt |x| ≺[b] 1 := by ugrow [h]
    filter_upwards [wide a, ih a] with s p q
    simp only [pow_succ]
    ugrow [p, q]

end Shift

private def residual (n : ℕ) (f : ℝ → ℝ) (z x : ℝ) :=
  f x - (iteratedDeriv n f z / n.factorial) * (x-z)^n

private theorem diff_residual (n) {f} (h : ContDiff ℝ ∞ f) (z x : ℝ) :
    HasDerivAt (residual (n+1) f z) (residual n (deriv f) z x) x := by
  unfold residual
  convert! (h.differentiable (by simp) x).hasDerivAt.sub
    ((((hasDerivAt_id' x).sub_const z).pow (n+1)).const_mul
      (iteratedDeriv (n+1) f z / (n+1).factorial)) using 1
  rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  field_simp

public structure OrderAt (b : Budget) (n : ℕ) (f : Hy (ℝ → ℝ)) (z : Hy ℝ) : Prop where
  small (i : ℕ) : i < n → iteratedDeriv i f z ≺[b] 1
  top : iteratedDeriv n f z ≐[b] 1

variable {b : Budget} {n : ℕ} {f : Hy (ℝ → ℝ)} {z : Hy ℝ}

public theorem OrderAt.der_tight (o : OrderAt b (n+1) f z) : OrderAt b n (deriv f) z where
  small i hi := by simpa only [iteratedDeriv_succ'] using o.small (i+1) (by omega)
  top := by simpa only [iteratedDeriv_succ'] using o.top

public theorem Mild.iter (h : Mild b f) (k : ℕ) : Mild b (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using h
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

public theorem power_same {x y : Hy ℝ} (h : x ≐[b] y) (n : ℕ) : x^n ≐[b] y^n :=
  ⟨h.1.pow n, h.2.pow n⟩

public theorem inside {x y w : Hy ℝ} (h : Ev (w ∈ uIcc x y)) :
    w-x ≲[b] y-x := by
  apply Budget.Bound.of_abs_le
  exact h.mono fun h => abs_sub_left_of_mem_uIcc h

variable [Nonempty (Shift b)]

private theorem wide_taylor (h : Mild b f) (hz : Ev (z ∈ strip))
    (small : ∀ i : ℕ, i < n → iteratedDeriv i f z ≺[b] 1) :
    ∀ᶠ s : Shift b in atTop, ∀ x : Hy ℝ, Ev (x ∈ strip) → x-z ≲[b] s.w →
      residual n f z x ≺[b] s.w^n := by
  induction n generalizing f with
  | zero =>
    refine .of_forall fun s x hx near => ?_
    simp only [residual, iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
    ugrow [h.lip hx hz, near, s.tiny]
  | succ n ih =>
    specialize ih h.deriv (fun i hi => by
      simpa only [iteratedDeriv_succ'] using small (i+1) (by omega))
    have a : f z ≺[b] 1 := by simpa using small 0 (Nat.zero_lt_succ _)
    filter_upwards [ih, Shift.dominates a (n+1)] with s o sz x hx near
    obtain ⟨t, ht⟩ := ev_exists.mp (h.sm.mono fun c => mv (diff_residual n c z) z x)
    obtain ⟨m, e⟩ := ev_and.mp ht
    have tstrip : Ev (t ∈ strip) := by
      filter_upwards [m, hz, hx] with i m hz hx using ordConnected_Icc.uIcc_subset hz hx m
    have rt := o t tstrip ((inside m).trans near)
    have j : Ev (residual (n+1) f z z = f z) := .of_forall (by simp [residual])
    simp only [pow_succ] at sz ⊢
    ugrow [sz, rt, near, j, e, s.pos]

public theorem OrderAt.wide (o : OrderAt b n f z) (h : Mild b f) (hz : Ev (z ∈ strip)) :
    ∀ᶠ s : Shift b in atTop, ∀ x : Hy ℝ, Ev (x ∈ strip) → x-z ≐[b] s.w →
      f x ≐[b] s.w^n := by
  have ne : (n.factorial : ℝ) ≠ 0 := by positivity
  filter_upwards [wide_taylor h hz o.small] with s t x hx near
  have e := t x hx near.1
  unfold residual at e
  ugrow [e, o.top, power_same near n, ne]

public theorem of_wide (h : Mild b f) (hz : Ev (z ∈ strip))
    (values : ∀ᶠ s : Shift b in atTop, ∃ x : Hy ℝ, Ev (x ∈ strip) ∧
      x-z ≐[b] s.w ∧ f x ≐[b] s.w^n) :
    OrderAt b n f z := by
  have low (i : ℕ) (hi : i < n) : iteratedDeriv i f z ≺[b] 1 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra big
      have o : OrderAt b i f z :=
        ⟨fun j hj => ih j hj (hj.trans hi), by ugrow [big, (h.iter i).cost hz]⟩
      obtain ⟨s, ⟨x, hx, near, e⟩, t⟩ := (values.and (o.wide h hz)).exists
      exact s.pow_lt hi ((t x hx near).2.trans e.1)
  refine ⟨low, ?_⟩
  obtain ⟨s, ⟨x, hx, near, e⟩, t⟩ := (values.and (wide_taylor h hz low)).exists
  have r := t x hx near.1
  unfold residual at r
  ugrow [r, e, power_same near n, show (n.factorial : ℝ) ≠ 0 by positivity]

omit [Nonempty (Shift b)] in
public theorem exists_order (h : Mild b f) (hz : Ev (z ∈ strip))
    (big : ¬ iteratedDeriv n f z ≺[b] 1) : ∃ j ≤ n, OrderAt b j f z := by
  classical
  have ex : ∃ j, ¬ iteratedDeriv j f z ≺[b] 1 := ⟨n, big⟩
  exact ⟨Nat.find ex, Nat.find_min' ex big,
    fun i hi => not_not.mp (Nat.find_min ex hi),
    by ugrow [Nat.find_spec ex, (h.iter (Nat.find ex)).cost hz]⟩

end Shift

section Shapes

/-- Shape function determined by the seven steering coefficients. -/
@[expose] public def shape (c : Fin 7 → ℝ) (z : ℝ) :=
  ∑ i, c i * z ^ (2*(i.val+1))

variable {b : Budget}

namespace Mild
variable {f g : Hy (ℝ → ℝ)}

public theorem const {a : Hy ℝ} (h : a ≲[b] 1) : Mild b (fun _ => a) where
  sm := .of_forall contDiff_const
  jet _ := .const (by vgrow [h])

public protected theorem id : Mild b (fun x => x) where
  sm := .of_forall contDiff_id
  jet hz := .id (by vgrow [strip_bound (b := b) hz])

public theorem add (h : Mild b f) (k : Mild b g) : Mild b (fun x => f x + g x) where
  sm := (ev_and.mpr ⟨h.sm, k.sm⟩).mono fun p => p.1.add p.2
  jet hz := (h.jet hz).add (k.jet hz)

public theorem sub (h : Mild b f) (k : Mild b g) : Mild b (fun x => f x - g x) where
  sm := (ev_and.mpr ⟨h.sm, k.sm⟩).mono fun p => p.1.sub p.2
  jet hz := (h.jet hz).sub (k.jet hz)

public theorem mul (h : Mild b f) (k : Mild b g) : Mild b (fun x => f x * g x) where
  sm := (ev_and.mpr ⟨h.sm, k.sm⟩).mono fun p => p.1.mul p.2
  jet hz := ((h.jet hz).mul (k.jet hz)).mono (by ugrow [])

public theorem pow (h : Mild b f) (n : ℕ) : Mild b (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const (by ugrow [])
  | succ n ih => simp only [pow_succ]; exact ih.mul h

public theorem sum {ι : Type*} {f : Hy (ι → ℝ → ℝ)} (s : Finset ι)
    (h : ∀ i, Mild b (f i)) : Mild b (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const (by ugrow [])
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Mild

public theorem shape_smooth (c) : ContDiff ℝ ∞ (shape c) := by
  unfold shape
  fun_prop

public theorem shape_mild {c : Hy (Fin 7 → ℝ)} (h : ∀ i, c i ≲[b] 1) :
    Mild b (shape c) :=
  Mild.sum (f := fun i x => c i * x ^ (2*(i.val+1))) _
    fun i => (Mild.const (h i)).mul (Mild.id.pow _)

open Polynomial

private def Form (b : Budget) (n : ℕ) (f : Hy (ℝ → ℝ)) : Prop :=
  ∃ P : Hy (Polynomial ℝ), Ev (P.natDegree ≤ n ∧ ∀ z, P.eval (z^2) = f z) ∧
    ∀ i : ℕ, P.coeff i ≲[b] 1

namespace Form
variable {n m : ℕ} {f g : Hy (ℝ → ℝ)}

private theorem rep (h : Form b n f) (hn : n ≤ 7) :
    ∃ c : Hy (Fin 7 → ℝ), (∀ i, c i ≲[b] 1) ∧ Ev (∃ a, ∀ z, f z = shape c z + a) := by
  obtain ⟨P, d, k⟩ := h
  refine ⟨fun i => P.coeff (i.val+1), fun i => k _, ?_⟩
  filter_upwards [d] with j hd
  refine ⟨P.coeff 0, fun z => ?_⟩
  rw [← hd.2 z, eval_eq_sum_range' (n := 7+1) (Nat.lt_succ_iff.mpr (hd.1.trans hn)),
    Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
  simp only [shape, pow_mul, pow_zero, mul_one]

private theorem const {a : Hy ℝ} (h : a ≲[b] 1) : Form b n (fun _ => a) := by
  refine ⟨C a, .of_forall (by simp), ?_⟩
  rintro (_|i) <;> simp [coeff_C] <;> ugrow [h]

private theorem square : Form b 1 (fun z => z^2) :=
  ⟨X, .of_forall (by simp), fun i => Budget.Bound.const (X.coeff i)⟩

private theorem sub (h : Form b n f) (k : Form b n g) : Form b n (fun z => f z - g z) := by
  obtain ⟨P, d, c⟩ := h
  obtain ⟨Q, e, r⟩ := k
  refine ⟨P-Q, ?_, fun i => ?_⟩
  · filter_upwards [d, e] with i d e
    exact ⟨(natDegree_sub_le ..).trans (max_le d.1 e.1), fun z => by rw [eval_sub, d.2, e.2]⟩
  · simp only [coeff_sub]; ugrow [c i, r i]

private theorem mul (h : Form b n f) (k : Form b m g) :
    Form b (n+m) (fun z => f z * g z) := by
  obtain ⟨P, d, c⟩ := h
  obtain ⟨Q, e, r⟩ := k
  refine ⟨P*Q, ?_, fun i => ?_⟩
  · filter_upwards [d, e] with i d e
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add d.1 e.1), fun z => by rw [eval_mul, d.2, e.2]⟩
  · simp only [coeff_mul]
    generalize Finset.antidiagonal i = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; ugrow []
    | @insert p s hp ih =>
      simp only [Finset.sum_insert hp]
      ugrow [ih, c p.1, r p.2]

private theorem pow (h : Form b 1 f) (n : ℕ) : Form b n (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const (by ugrow [])
  | succ n ih => simp only [pow_succ]; exact ih.mul h

end Form
end Shapes

section Columns

/-!
Key rank argument. Want nondegenerate, approximately triangular columns
of the response of the shear and its derivatives w.r.t. latitude z. It is
enough to find shapes whose **averages** (modulo constants) have some
prescribed vanishing orders. Indeed, if the first derivative of the
average has order j+1, the shear response has order j (see `column`).

* For substantial motion, compute that derivative by sliding along the flow:
  get the difference between final and initial values. Use shapes chosen
  with prescribed zeros at start and a higher-order zero at finish.
* Otherwise test after a shift on the strip to see the vanishing order
  directly, using positivity, monotone motion and good upper bounds on
  stretching. Near the equator use only even orders; at a pole it suffices
  that the start of the averaging integral contributes substantially.
-/

variable {b : Budget} {v : Hy (ℝ → ℝ)} {S δ z s : Hy ℝ}

private abbrev north := Icc (0:ℝ) 1

private theorem in_strip {z : ℝ} (h : z ∈ north) : z ∈ strip :=
  ⟨(by norm_num : (-1:ℝ) ≤ 0).trans h.1, h.2⟩

private theorem down (hz : Ev (z ∈ north)) (σ : Shift b) :
    ∃ x : Hy ℝ, Ev (x ∈ strip) ∧ x-z ≐[b] σ.w := by
  refine ⟨z-σ.w, ?_, ?_⟩
  · have a : Ev (σ.w ≤ 1) := by ugrow [σ.tiny]
    filter_upwards [hz, a, σ.pos] with i hz a p
    constructor <;> linarith only [hz.1, hz.2, a, p]
  · have e : Ev (z-σ.w-z = -σ.w) := .of_forall (by intro; ring)
    ugrow [e]

private def Built (b : Budget) (v : Hy (ℝ → ℝ)) (z s : Hy ℝ) (j : ℕ) : Prop :=
  ∃ (f : Hy (ℝ → ℝ)) (n : ℕ), Form b n f ∧ n ≤ 7 ∧ Mild b f ∧
    OrderAt b (j+1) (deriv (J v f s)) z

namespace Calm
variable [Nonempty (Shift b)] (h : Calm b v S δ) (hz : Ev (z ∈ north))
variable (hs : Ev (s ∈ Icc 0 S))
include h hz hs

private theorem equator (tiny : z ≺[b] 1) (k : ℕ) (hk : k ≤ 2) :
    Built b v z s (2*k) := by
  let f : ℝ → ℝ := fun y => (y^2)^(k+1)
  have m : Mild b f := (.pow (.pow .id 2) _)
  refine ⟨f, _, Form.square.pow _, by omega, m,
    (of_wide (h.mildJ m hs) (hz.mono in_strip) ?_).der_tight⟩
  filter_upwards [Shift.wide tiny] with σ t
  have p := σ.pos
  have nw : Ev (σ.w ∈ north) := ev_and.mpr ⟨p.mono le_of_lt, by ugrow [σ.tiny]⟩
  refine ⟨σ.w, nw.mono in_strip, by ugrow [t], ?_⟩
  obtain ⟨u, a⟩ := ev_exists.mp ((ev_and.mpr ⟨h.axial, m.sm⟩).mono fun p =>
    p.1.J_mv p.2.continuous s σ.w)
  obtain ⟨hu, e⟩ := ev_and.mp a
  have time := (ev_and.mpr ⟨hs, hu⟩).mono fun p => time_frac p.1 p.2
  have lip := (h.mildY time).lip (nw.mono in_strip)
    (show Ev ((0:ℝ) ∈ strip) from .of_forall ⟨by norm_num, by norm_num⟩)
  have base : Ev (Y v (s*u) 0 = 0) := h.axial.mono fun a => a.Y_equator _
  have lo : Ev (σ.w ≤ Y v (s*u) σ.w) := by
    filter_upwards [h.axial, time, nw] with i a t n
    simpa using a.Y_mono n t.1
  have q : Y v (s*u) σ.w ^ 2 ≐[b] σ.w^2 := by ugrow [lip, p, base, lo]
  rw [show 2*k+1+1 = 2*(k+1) by omega]
  simp only [pow_mul]
  dsimp only [f] at *
  ugrow [power_same q (k+1), e]

private theorem still (unit : z ≐[b] 1) (away : 1-z ≐[b] 1)
    (tiny : Y v s z - z ≺[b] 1) (j : ℕ) (hj : j ≤ 2) :
    Built b v z s j := by
  let f : Hy (ℝ → ℝ) := fun y => (y^2-z^2)^(j+2)
  have cost : z^2 ≲[b] 1 := by ugrow [unit]
  have m : Mild b f := ((Mild.id.pow 2).sub (.const cost)).pow _
  refine ⟨f, _, (Form.square.sub (.const cost)).pow _, by omega, m,
    (of_wide (h.mildJ m hs) (hz.mono in_strip) ?_).der_tight⟩
  filter_upwards [Shift.wide tiny] with σ t
  have p := σ.pos
  let x : Hy ℝ := z + σ.w
  have dx : Ev (x-z = σ.w) := .of_forall (by simp [x])
  have nx : Ev (x ∈ north) := by
    have z0 : Ev (0 ≤ 1-z) := hz.mono fun a => sub_nonneg.mpr a.2
    have r : Ev (σ.w ≤ 1-z) := by ugrow [away, z0, σ.tiny]
    filter_upwards [hz, p, r] with i hz p r
    exact ⟨add_nonneg hz.1 p.le, by unfold x; linarith only [r]⟩
  refine ⟨x, nx.mono in_strip, by ugrow [dx], ?_⟩
  obtain ⟨u, a⟩ := ev_exists.mp ((ev_and.mpr ⟨h.axial, m.sm⟩).mono fun p =>
    p.1.J_mv p.2.continuous s x)
  obtain ⟨hu, e⟩ := ev_and.mp a
  have endpt : Y v s x - z ≲[b] σ.w := by
    have l := (h.mildY hs).lip (nx.mono in_strip) (hz.mono in_strip)
    have eq : Ev (Y v s x - z = Y v s x - Y v s z + (Y v s z - z)) := .of_forall (by intro; ring)
    ugrow [l, t, dx, eq]
  let y : Hy ℝ := Y v (s*u) x
  have mid : Ev (x-z ≤ y-z ∧ y-z ≤ Y v s x - z) := by
    filter_upwards [h.axial, nx, hs, hu] with i a nx s u
    have lo := a.Y_mono nx (mul_nonneg s.1 u.1)
    simp only [Y_zero] at lo
    exact ⟨sub_le_sub lo le_rfl, sub_le_sub (a.Y_mono nx
      (mul_le_of_le_one_right s.1 u.2)) le_rfl⟩
  have r : y-z ≐[b] σ.w := by ugrow [mid, endpt, p, dx]
  have q : y^2-z^2 ≐[b] σ.w := by
    have sum : y+z ≐[b] 1 := by
      have k : Ev (y+z = y-z + 2*z) := .of_forall (by intro; ring)
      ugrow [k, r, σ.tiny, unit]
    simp only [sq_sub_sq]
    ugrow [sum, r]
  dsimp only [f] at e ⊢
  ugrow [power_same q (j+2), e]

end Calm

open MeasureTheory

private theorem lowerIntegral {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x ∈ Icc 0 1, 0 ≤ f x) {t} (ht : t ∈ Icc 0 1) :
    ∃ x ∈ Icc 0 t, 0 ≤ f x ∧ f x * t ≤ ∫ r in Icc (0:ℝ) 1, f r := by
  obtain ⟨x, hx, e⟩ := mv_int hf 0 t
  rw [uIcc_of_le ht.1] at hx
  refine ⟨x, hx, hp x ⟨hx.1, hx.2.trans ht.2⟩, ?_⟩
  rw [sub_zero] at e
  rw [← e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 t)
      (hf.intervalIntegrable t 1)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 fun y hy =>
    hp y ⟨ht.1.trans hy.1, hy.2⟩)

private theorem costIntegral [Nonempty (Shift b)] {f : Hy (ℝ → ℝ)} {a : Hy ℝ}
    (hf : Ev (Continuous f ∧ ∀ x ∈ Icc 0 1, 0 ≤ f x))
    (c : ∀ x : Hy ℝ, Ev (x ∈ Icc 0 1) →
      f x ≲[b] a ∧ (x ≺[b] 1 → f x ≐[b] a)) :
    (∫ r in Icc (0:ℝ) 1, f r) ≐[b] a := by
  let L : Hy ℝ := ∫ r in Icc (0:ℝ) 1, f r
  change L ≐[b] a
  constructor
  · obtain ⟨x, hx⟩ := ev_exists.mp (hf.mono fun p => mv_unit p.1)
    ugrow [(ev_and.mp hx).2, (c x (ev_and.mp hx).1).1]
  by_contra hi
  change L ≺[b] a at hi
  have sm : L/a ≺[b] 1 := by ugrow [hi]
  obtain ⟨σ, d⟩ := (Shift.wide sm).exists
  have lt : L ≺[b] a * σ.w := by ugrow [hi, d]
  have t : Ev (σ.w ∈ Icc 0 1) := ev_and.mpr ⟨σ.pos.mono le_of_lt, by ugrow [σ.tiny]⟩
  obtain ⟨x, hx⟩ := ev_exists.mp ((ev_and.mpr ⟨hf, t⟩).mono fun p =>
    lowerIntegral p.1.1 p.1.2 p.2)
  obtain ⟨xx, e⟩ := ev_and.mp hx
  have r : Ev (x ∈ Icc 0 1) := by
    filter_upwards [xx, t] with i x t using ⟨x.1, x.2.trans t.2⟩
  change Ev (0 ≤ x ∧ x ≤ σ.w) at xx
  have tiny : x ≺[b] 1 := by ugrow [xx, σ.tiny]
  exact lt (by ugrow [(c x r).2 tiny, e, σ.pos])

namespace Calm

variable [Nonempty (Shift b)] (h : Calm b v S δ) (hz : Ev (z ∈ north)) (hs : Ev (s ∈ Icc 0 S))
include h hz hs

private theorem pole (tiny : 1-z ≺[b] 1) (j : ℕ) (hj : j ≤ 2) :
    Built b v z s j := by
  let f := fun y : ℝ => (1-y^2)^(j+2)
  have one : 1 ≲[b] 1 := by ugrow []
  have m : Mild b f := ((Mild.const one).sub (Mild.id.pow 2)).pow _
  refine ⟨f, _, ((Form.const one).sub .square).pow _, by omega, m,
    (of_wide (h.mildJ m hs) (hz.mono in_strip) ?_).der_tight⟩
  filter_upwards [Shift.wide tiny] with σ t
  let x : Hy ℝ := 1 - σ.w
  have p := σ.pos
  have small := σ.tiny
  have gap : Ev (1-x = σ.w) := .of_forall (by simp [x])
  have eq : Ev (x-z = 1-z - σ.w) := .of_forall (by intro; unfold x; ring)
  have nx : Ev (x ∈ north) := by
    have w : Ev (σ.w ≤ 1) := by ugrow [small]
    filter_upwards [w, p] with i w p using ⟨sub_nonneg.mpr w, sub_le_self _ p.le⟩
  have xx := nx.mono in_strip
  refine ⟨x, xx, by ugrow [eq, t], costIntegral (f := fun u => f (Y v (s*u) x)) ?_ ?_⟩
  · filter_upwards [h.axial, m.sm, nx] with i a m nx
    refine ⟨a.J_integrand m.continuous s x, fun u _ => pow_nonneg (sub_nonneg.mpr ?_) _⟩
    have lo := a.Y_north (s*u) nx
    exact pow_le_one₀ lo.1 lo.2
  intro u hu
  let y : Hy ℝ := Y v (s*u) x
  have vx : v x ≲[b] σ.w := by
    have d := h.mild.lip (show Ev ((1:ℝ) ∈ strip) from .of_forall ⟨by norm_num, le_rfl⟩) xx
    ugrow [d, h.axial.mono Axial.pole, gap]
  have time := (ev_and.mpr ⟨hs, hu⟩).mono fun p => time_frac p.1 p.2
  have mve := h.move xx time
  have d : Ev (1-y = σ.w - (y-x)) := .of_forall (by intro; unfold x; ring)
  have sum : 1+y ≐[b] 1 := by
    have a : Ev (0 ≤ y ∧ y ≤ 1) := (ev_and.mpr ⟨h.axial, nx⟩).mono fun p => p.1.Y_north _ p.2
    ugrow [a]
  have sq : Ev (1-y^2 = (1-y)*(1+y)) := .of_forall (by intro; ring)
  constructor
  · have r : 1-y ≲[b] σ.w := by ugrow [d, mve, range_bound time h.time, vx]
    exact Budget.Bound.pow (by ugrow [r, sq, sum]) (j+2)
  · intro us
    have r : 1-y ≐[b] σ.w := by ugrow [d, mve, range_bound hs h.time, vx, us, p]
    exact power_same (by ugrow [r, sq, sum]) (j+2)

omit h hz hs [Nonempty (Shift b)] in
private theorem square_gap {x z : Hy ℝ} (unit : z ≐[b] 1) (close : x-z ≺[b] 1) :
    x^2-z^2 ≐[b] x-z := by
  have sum : x+z ≐[b] 1 := by
    have e : Ev (x+z = x-z + 2*z) := .of_forall (by intro; ring)
    ugrow [e, close, unit]
  simp only [sq_sub_sq]
  ugrow [sum]

private theorem moving (unit : z ≐[b] 1) (moves : Y v s z - z ≐[b] 1) (j : ℕ) (hj : j ≤ 2) :
    Built b v z s j := by
  let e : Hy ℝ := Y v s z
  have epos : Ev (0 ≤ z ∧ z ≤ e ∧ e ≤ 1) := by
    filter_upwards [h.axial, hz, hs] with i a hz hs
    exact ⟨hz.1, by simpa using a.Y_mono hz hs.1, (a.Y_north s hz).2⟩
  have eunit : e ≐[b] 1 := by ugrow [epos, unit]
  have sep : z^2-e^2 ≐[b] 1 := by
    have q : Ev (z^2-e^2 = -(e-z)*(e+z)) := .of_forall (by intro; ring)
    ugrow [epos, q, moves, unit, eunit]
  let f : Hy (ℝ → ℝ) := fun y => (y^2-z^2)^(j+1) * (y^2-e^2)^(j+2)
  have a : z^2 ≲[b] 1 := by ugrow [unit]
  have c : e^2 ≲[b] 1 := by ugrow [eunit]
  have m : Mild b f := (((Mild.id.pow 2).sub (.const a)).pow _).mul
    (((Mild.id.pow 2).sub (.const c)).pow _)
  have zs := hz.mono in_strip
  refine ⟨f, _, ((Form.square.sub (.const a)).pow _).mul ((Form.square.sub (.const c)).pow _),
    by omega, m, of_wide (h.mildJ m hs).deriv zs (.of_forall fun σ => ?_)⟩
  obtain ⟨x, hx, near⟩ := down hz σ
  refine ⟨x, hx, near, ?_⟩
  have close : x-z ≺[b] 1 := by ugrow [near, σ.tiny]
  have rate : s * v x ≐[b] 1 := by
    ugrow [close, moves, h.move zs hs, h.mild.lip hx zs, h.cost zs, range_bound hs h.time]
  have fx : f x ≐[b] σ.w^(j+1) := by
    have sq := square_gap unit close
    have q : Ev (x^2-e^2 = x^2-z^2 + (z^2-e^2)) := .of_forall (by intro; ring)
    have eq : x^2-z^2 ≐[b] σ.w := by ugrow [sq, near]
    have sep : x^2-e^2 ≐[b] 1 := by ugrow [sep, q, sq, close]
    have high := power_same sep (j+2)
    simp only [one_pow] at high
    unfold f
    ugrow [high, power_same eq (j+1)]
  let y : Hy ℝ := Y v s x
  have fy : f y ≲[b] σ.w^(j+2) := by
    have d := (h.mildY hs).lip hx zs
    have sq := square_gap eunit (x := y) (by ugrow [d, close])
    have eq : y^2-e^2 ≲[b] σ.w := by ugrow [d, near, sq]
    have pre : y^2-z^2 ≲[b] 1 := by ugrow [unit, (h.mildY hs).cost hx]
    have low := pre.pow (j+1)
    simp only [one_pow] at low
    unfold f
    ugrow [low, eq.pow (j+2)]
  have id := (ev_and.mpr ⟨h.axial, ev_and.mpr ⟨m.sm, hx⟩⟩).mono fun p =>
    p.1.J_commute p.2.1 s p.2.2
  ugrow [id, rate, fx, fy, σ.pow_lt (Nat.lt_succ_self (j+1))]

private theorem build_unit (unit : z ≐[b] 1) (j : ℕ) (hj : j ≤ 2) :
    Built b v z s j := by
  by_cases near : 1-z ≺[b] 1
  · exact h.pole hz hs near j hj
  by_cases tiny : Y v s z - z ≺[b] 1
  · exact h.still hz hs unit (by ugrow [near, unit]) tiny j hj
  exact h.moving hz hs unit (by ugrow [unit, tiny, (h.mildY hs).cost (hz.mono in_strip)]) j hj

end Calm

end Columns

section Shear

/-!
Shear scalar (essentially trace-free Hessian of exponential energy),
and its linear response as energy rate varies with latitude flow held fixed.
-/

@[expose] public def U (v r : ℝ → ℝ) (s z : ℝ) :=
  deriv (deriv (J v r s)) z + s * deriv (J v r s) z ^ 2

@[expose] public def response (v r f : ℝ → ℝ) (s z : ℝ) :=
  deriv (deriv (J v f s)) z + 2 * s * deriv (J v r s) z * deriv (J v f s) z

public theorem smD {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa using h)

public theorem deriv_combo {f g k : ℝ → ℝ} (f₁ : ContDiff ℝ ∞ f) (g₁ : ContDiff ℝ ∞ g)
    {a b : ℝ} (e : ∀ z, k z = a * f z + b * g z) (z) :
    deriv k z = a * deriv f z + b * deriv g z := by
  rw [show k = _ from funext e]
  exact (((f₁.differentiable (by simp) z).hasDerivAt.const_mul _).add
    ((g₁.differentiable (by simp) z).hasDerivAt.const_mul _)).deriv

public theorem iter_combo {f g k : ℝ → ℝ} (f₁ : ContDiff ℝ ∞ f) (g₁ : ContDiff ℝ ∞ g)
    {a b : ℝ} (e : ∀ z, k z = a * f z + b * g z) (i : ℕ) (z) :
    iteratedDeriv i k z = a * iteratedDeriv i f z + b * iteratedDeriv i g z := by
  induction i generalizing f g k with
  | zero => simpa using e z
  | succ i ih =>
    simp only [iteratedDeriv_succ']
    exact ih (smD f₁) (smD g₁) (deriv_combo f₁ g₁ e)

namespace Axial
open MeasureTheory
variable {v r f g k : ℝ → ℝ} (h : Axial v)
include h

public theorem U_smooth (hr : ContDiff ℝ ∞ r) (s) : ContDiff ℝ ∞ (U v r s) := by
  have d := smD (h.J_slice hr s)
  exact (smD d).add (contDiff_const.mul (d.pow _))

public theorem resp_smooth (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f) (s) :
    ContDiff ℝ ∞ (response v r f s) := by
  have d := smD (h.J_slice hf s)
  exact (smD d).add ((contDiff_const.mul (smD (h.J_slice hr s))).mul d)

public theorem J_combo (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {a b : ℝ}
    (e : ∀ z, k z = a * f z + b * g z) (s z) :
    J v k s z = a * J v f s z + b * J v g s z := by
  unfold J
  simp_rw [e]
  have p := (h.J_integrand hf.continuous s z).integrableOn_Icc (μ := volume)
    (a := 0) (b := 1)
  have q := (h.J_integrand hg.continuous s z).integrableOn_Icc (μ := volume)
    (a := 0) (b := 1)
  rw [integral_add (p.const_mul _) (q.const_mul _), integral_const_mul, integral_const_mul]

private theorem resp_combo (r : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (e : ∀ z, k z = a*f z + b*g z) (s z) :
    response v r k s z = a * response v r f s z + b * response v r g s z := by
  have p := h.J_slice hf s
  have q := h.J_slice hg s
  have d := deriv_combo p q (h.J_combo hf hg e s)
  unfold response
  rw [deriv_combo (smD p) (smD q) d, d]
  ring

private theorem dJ_same (hg : ContDiff ℝ ∞ g)
    (e : ∃ a, ∀ z, f z = g z + a) (s) :
    deriv (J v g s) = deriv (J v f s) := by
  obtain ⟨a, e⟩ := e
  have eq : J v f s = fun z => J v g s z + a := by
    funext z
    have p := (h.J_integrand hg.continuous s z).integrableOn_Icc (μ := volume)
      (a := 0) (b := 1)
    unfold J
    simp_rw [e]
    rw [integral_add p continuous_const.integrableOn_Icc, setIntegral_const]
    simp
  rw [eq]
  ext
  rw [deriv_add_const]

private theorem linear (hr : ContDiff ℝ ∞ r) (s z) (l : ℕ) :
    ∃ L : (Fin 7 → ℝ) →L[ℝ] (Fin l → ℝ),
      ∀ c (i : Fin l), L c i = iteratedDeriv i.val (response v r (shape c) s) z := by
  let f c (i : Fin l) := iteratedDeriv i.val (response v r (shape c) s) z
  have p (a b : ℝ) (c d : Fin 7 → ℝ) :
      f (a • c + b • d) = a • f c + b • f d := by
    funext i
    refine iter_combo (h.resp_smooth hr (shape_smooth c) s)
      (h.resp_smooth hr (shape_smooth d) s)
      (h.resp_combo _ (shape_smooth c) (shape_smooth d) ?_ s) _ z
    intro x
    simp [shape, Finset.mul_sum, add_mul, mul_assoc, Finset.sum_add_distrib]
  let L : (Fin 7 → ℝ) →ₗ[ℝ] (Fin l → ℝ) :=
    { toFun := f
      map_add' := fun c d => by simpa using p 1 1 c d
      map_smul' := fun a c => by simpa using p a 0 c c }
  exact ⟨L.toContinuousLinearMap, fun _ _ => rfl⟩
end Axial

namespace Calm
variable {b : Budget} {q : Hy (ℝ × ℝ)}

private theorem partial_slot {f : Hy (ℝ → ℝ → ℝ)}
    (j : AllJetAt b 1 (Function.uncurry f) q) :
    AllJetAt b 1 (Function.uncurry (fun s => deriv (f s))) q := by
  refine ((j.fderiv.clm_apply_const (c := (0, 1)) (B := 1)
    (by vgrow [])).mono (by ugrow [])).congr ?_
  filter_upwards [(j 1).1] with u d
  filter_upwards [d.eventually (by simp)] with ⟨s, z⟩ e
  exact ((e.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    (f := fun t => (s, t)) (f' := (0, 1)) ((hasDerivAt_const z s).prodMk (hasDerivAt_id z))).deriv

private theorem partial_iter {f : Hy (ℝ → ℝ → ℝ)}
    (j : AllJetAt b 1 (Function.uncurry f) q) (k : ℕ) :
    AllJetAt b 1 (Function.uncurry (fun s => iteratedDeriv k (f s))) q := by
  induction k with
  | zero => simpa using j
  | succ k ih => simp only [iteratedDeriv_succ]; exact partial_slot ih

variable {v r : Hy (ℝ → ℝ)} {S δ z s : Hy ℝ}
  (h : Calm b v S δ) (hr : Mild b r)
include h hr

public theorem mildU (hs : Ev (s ∈ Icc 0 S)) : Mild b (U v r s) := by
  have d := (h.mildJ hr hs).deriv
  exact d.deriv.add ((Mild.const (range_bound hs h.time)).mul (d.pow 2))

private theorem U_jet (hs : Ev (s ∈ Icc 0 S)) (hz : Ev (z ∈ strip)) :
    AllJetAt b 1 (Function.uncurry (U v r)) (s, z) := by
  have d := partial_slot (h.J_jet (fun _ => hr.jet) hz hs)
  have t := (AllJetAt.id (b := b) (x := (s, z)) (by
    vgrow [range_bound hs h.time, strip_bound (b := b) hz])).fst
  unfold U
  simp only [pow_two]
  exact (partial_slot d).add ((t.mul (d.mul d)).mono (by ugrow []))

private theorem resp_jet (hs : Ev (s ∈ Icc 0 S)) (hz : Ev (z ∈ strip))
    {f : Hy (ℝ → ℝ)} (hf : Mild b f) :
    AllJetAt b 1 (Function.uncurry (response v r f)) (s, z) := by
  have p := partial_slot (h.J_jet (fun _ => hr.jet) hz hs)
  have q := partial_slot (h.J_jet (fun _ => hf.jet) hz hs)
  have t := (AllJetAt.id (b := b) (x := (s, z)) (by
    vgrow [range_bound hs h.time, strip_bound (b := b) hz])).fst
  exact (partial_slot q).add (((((AllJetAt.const (A := 1) (by vgrow [])).mul t).mul p).mul q).mono
    (by ugrow []))

private theorem column [Nonempty (Shift b)] (hz : Ev (z ∈ north)) (hs : Ev (s ∈ Icc 0 S))
    {j : ℕ} (built : Built b v z s j) :
    ∃ c : Hy (Fin 7 → ℝ), ‖c‖ ≲[b] 1 ∧ OrderAt b j (response v r (shape c) s) z := by
  obtain ⟨f, _, form, n, m, order⟩ := built
  obtain ⟨c, vv, e⟩ := form.rep n
  have zs := hz.mono in_strip
  have rj := (h.mildJ hr hs).deriv
  have d := (h.mildJ m hs).deriv
  have mc := (h.mildJ (shape_mild vv) hs).deriv
  have ts : 2*s ≲[b] 1 := by ugrow [range_bound hs h.time]
  have norm : AllJetAt b 1 (fun _ : ℝ => c) z :=
    AllJetAt.pi fun i => .const (by vgrow [vv i])
  have resp : Mild b (response v r (shape c) s) :=
    mc.deriv.add (((Mild.const ts).mul rj).mul mc)
  refine ⟨c, norm.val, of_wide resp zs ?_⟩
  filter_upwards [order.wide d zs, order.der_tight.wide d.deriv zs] with σ one two
  obtain ⟨x, hx, near⟩ := down hz σ
  refine ⟨x, hx, near, ?_⟩
  have eq : Ev (response v r (shape c) s x = response v r f s x) := by
    filter_upwards [h.axial, e] with u a k
    unfold response
    rw [a.dJ_same (shape_smooth _) k]
  have bound : response v r f s x ≐[b] σ.w^j := by
    unfold response
    ugrow [one x hx near, two x hx near, σ.pow_lt (Nat.lt_succ_self j), ts, rj.cost hx]
  ugrow [eq, bound]

end Calm
end Shear

section Avoid

/-!
Use the rank just proved to simultaneously clear two bad sets in
coefficient space. We let latitude (on one hemisphere) and duration
range over their full closed intervals; the second bad set tests fewer
jets but only at the pole.
-/

private def matrix (l : ℕ) (v r : ℝ → ℝ) (q : ℝ × ℝ) : V 7 →L[ℝ] V l :=
  Classical.epsilon fun L => ∀ c (i : Fin l),
    L c i = iteratedDeriv i.val (response v r (shape c) q.1) q.2

private theorem Axial.matrix_eq {v r} (h : Axial v) (hr : ContDiff ℝ ∞ r)
    (l : ℕ) (q : ℝ × ℝ) (c : V 7) (i : Fin l) :
    matrix l v r q c i = iteratedDeriv i.val (response v r (shape c) q.1) q.2 :=
  Classical.epsilon_spec (h.linear hr q.1 q.2 l) c i

private def offset (l : ℕ) (T : ℝ) (v r : ℝ → ℝ) (q : ℝ × ℝ) (i : Fin l) :=
  T⁻¹ * iteratedDeriv i.val (U v r q.1) q.2

namespace Calm
variable {b : Budget} {v r : Hy (ℝ → ℝ)} {S δ z s : Hy ℝ}
  (h : Calm b v S δ) (hr : Mild b r)
include h hr

private theorem matrix_jet (hz : Ev (z ∈ strip)) (hs : Ev (s ∈ Icc 0 S)) (l : ℕ) :
    AllJetAt b 1 (matrix l v r) (s, z) := by
  intro n
  refine jet_clm fun c => JetAt.pi fun i => ?_
  have mc := shape_mild (b := b) (c := c) (fun i => Budget.Bound.const _)
  refine (partial_iter (h.resp_jet hr hs hz mc) i.val n).congr ?_
  filter_upwards [h.axial, hr.sm] with u a sm using
    .of_forall fun q => a.matrix_eq sm l q c i

private theorem offset_jet (hz : Ev (z ∈ strip)) (hs : Ev (s ∈ Icc 0 S)) (l : ℕ)
    {T C : Hy ℝ} (t : T⁻¹ ≲[b] C) :
    AllJetAt b C (offset l T v r) (s, z) :=
  AllJetAt.pi fun i =>
    ((AllJetAt.const (A := C) (c := T⁻¹) (by vgrow [t])).mul
      (partial_iter (h.U_jet hr hs hz) i.val)).mono (by ugrow [])

variable [Nonempty (Shift b)]

private theorem rank (hz : Ev (z ∈ north)) (hs : Ev (s ∈ Icc 0 S)) (k l : ℕ)
    (hk : k ≤ 2) (hl : k < l) (hl' : z ≺[b] 1 → 2*k < l) :
    ∃ (L : Hy (V l →L[ℝ] V (k+1))) (R : Hy (V (k+1) →L[ℝ] V 7)),
      ‖R.comp L‖ ≲[b] 1 ∧ Ev (∀ x, L (matrix l v r (s, z) (R x)) = x) := by
  have zs := hz.mono in_strip
  obtain ⟨f, inc, built⟩ : ∃ f : Fin (k+1) → Fin l, StrictMono f ∧
      ∀ i, Built b v z s (f i).val := by
    by_cases tiny : z ≺[b] 1
    · have high := hl' tiny
      refine ⟨fun i => ⟨2*i.val, by omega⟩, fun i j ij => ?_,
        fun i => h.equator hz hs tiny i.val (by omega)⟩
      change 2*i.val < 2*j.val; omega
    · have unit : z ≐[b] 1 := by ugrow [tiny, strip_bound (b := b) zs]
      exact ⟨fun i => ⟨i.val, by omega⟩, fun _ _ ij => ij,
        fun i => h.build_unit hz hs unit i.val (by omega)⟩
  let L : V l →L[ℝ] V (k+1) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (f i)
  let A : Hy (V 7 →L[ℝ] V (k+1)) := L.comp (matrix l v r (s, z))
  have cost : ‖A‖ ≲[b] 1 := by
    unfold A
    vgrow [(h.matrix_jet hr zs hs l).val]
  have cols (i : Fin (k+1)) : ∃ c : Hy (V 7), ‖c‖ ≲[b] 1 ∧
      Screen.Prefix b i.val (A c) ∧ A c i ≐[b] 1 := by
    obtain ⟨c, vv, o⟩ := h.column hr hz hs (built i)
    have eq (j : Fin (k+1)) :
        Ev (A c j = iteratedDeriv (f j).val (response v r (shape c) s) z) := by
      filter_upwards [h.axial, hr.sm] with u a sm using a.matrix_eq sm l (s, z) c (f j)
    exact ⟨c, vv, fun j hj => by ugrow [eq j, o.small (f j).val (inc hj)],
      by ugrow [eq i, o.top]⟩
  obtain ⟨R, d, e⟩ := Screen.right_inverse cost cols
  have m : ‖R.comp L‖ ≲[b] 1 := by vgrow [d]
  exact ⟨L, R, m, e⟩

private theorem poster {k l m : ℕ} {x T : Hy ℝ}
    (t : T⁻¹ ≲[b] (x^m)⁻¹) (hk : k ≤ 2) (hl : k < l)
    {q : Hy (V k → ℝ × ℝ)}
    (proto : ∀ p : Hy (V k), Ev (p ∈ Screen.box k) →
      Ev ((q p).1 ∈ Icc 0 S) ∧ Ev ((q p).2 ∈ north) ∧ AllJetAt b 1 q p ∧
      ((q p).2 ≺[b] 1 → 2*k < l)) :
    Screen.Regular b x m (offset l T v r ∘ q) (matrix l v r ∘ q) where
  a_jet p hp := by
    obtain ⟨a, c, d, _⟩ := proto p hp
    exact d.comp_left (h.matrix_jet hr (c.mono in_strip) a l)
  g_jet p hp := by
    obtain ⟨a, c, d, _⟩ := proto p hp
    exact d.comp_left (h.offset_jet hr (c.mono in_strip) a l t)
  rank p hp := by
    obtain ⟨a, c, _, high⟩ := proto p hp
    exact h.rank hr c a k l hk hl high

end Calm

/-- Pointwise clearance in a number of rows. -/
@[expose] public def Ahead (d : ℝ) (g : ℝ → ℝ) (l : ℕ) (z : ℝ) : Prop :=
  ∃ i ≤ l, d < |iteratedDeriv i g z|

@[expose] public def affineTest (v r : ℝ → ℝ) (T : ℝ) (c : Fin 7 → ℝ) (s z : ℝ) :=
  U v r s z + T * response v r (shape c) s z

private theorem Axial.ahead {v r} (h : Axial v) (hr : ContDiff ℝ ∞ r)
    {T d s z : ℝ} (p : 0 < T) (d₀ : 0 ≤ d) {l} {c}
    (clear : d < ‖offset (l+1) T v r (s, z) + matrix (l+1) v r (s, z) c‖) :
    Ahead (T*d) (affineTest v r T c s) l z := by
  by_contra! no
  apply clear.not_ge
  refine (pi_norm_le_iff_of_nonneg d₀).mpr fun i => ?_
  rw [Pi.add_apply, h.matrix_eq hr, offset]
  let g := affineTest v r T c s
  have e := iter_combo (h.U_smooth hr s) (h.resp_smooth hr (shape_smooth c) s)
    (k := g) (a := 1) (b := T) (fun _ => by rw [one_mul]; rfl) i.val z
  have t : |iteratedDeriv i.val g z| ≤ T*d :=
    le_of_not_gt fun lt => no ⟨_, Nat.le_of_lt_succ i.isLt, lt⟩
  rw [one_mul] at e
  rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ p, ← abs_of_pos p, ← abs_mul,
    abs_of_pos p, mul_add, mul_inv_cancel_left₀ p.ne', ← e]
  exact t

private theorem box_jet {b : Budget} {k} {p : Hy (V k)} (hp : Ev (p ∈ Screen.box k)) :
    AllJetAt b 1 (fun u => u) p := by
  apply AllJetAt.id
  have bound : Ev (‖p‖ ≤ 1) := by
    filter_upwards [hp] with i h
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [Real.norm_of_nonneg (h j trivial).1]
    exact (h j trivial).2
  ugrow [bound]

public theorem Calm.avoid {b : Budget} {v r : Hy (ℝ → ℝ)} {S δ x T : Hy ℝ}
    (h : Calm b v S δ) (hr : Mild b r)
    (xp : Ev (0 < x)) (tiny : x ≺[b] 1) (p : Ev (0 < T))
    (m : ℕ) (t : T⁻¹ ≲[b] (x^m)⁻¹) :
    Ev (∃ c : Fin 7 → ℝ, ‖c‖ ≤ 1 ∧ ∀ s ∈ Icc 0 S,
      (∀ z ∈ Icc 0 1, Ahead (T * x^12) (affineTest v r T c s) 4 z) ∧
      Ahead (T * x^12) (affineTest v r T c s) 1 1) := by
  have : Nonempty (Shift b) := ⟨x, xp, tiny⟩
  have sp : Ev (0 < S) := h.safe.mono fun a => zero_lt_one.trans_le a.time
  have cj {k} (u : Hy (V k)) (hu : Ev (u ∈ Screen.box k)) (i : Fin k) :
      Ev (u i * S ∈ Icc 0 S) ∧ AllJetAt b 1 (fun w => w i * S) u := by
    constructor
    · filter_upwards [hu, sp] with j c p using ⟨mul_nonneg (c i trivial).1 p.le,
        mul_le_of_le_one_left p.le (c i trivial).2⟩
    · exact (((box_jet hu).apply i).mul (.const (A := 1) (by vgrow [h.time]))).mono (by ugrow [])
  have both := Screen.two_events xp tiny
    (h.poster hr (k := 2) (l := 5) (q := fun u => (u 0*S, u 1)) t (by decide) (by decide)
      fun u hu => ⟨(cj u hu _).1, hu.mono fun c => c 1 trivial,
        (cj u hu _).2.prodMk ((box_jet hu).apply 1), fun _ => by decide⟩)
    (h.poster hr (k := 1) (l := 2) (q := fun u => (u 0*S, 1)) t (by decide) (by decide)
      fun u hu => ⟨(cj u hu _).1, .of_forall ⟨zero_le_one, le_rfl⟩,
        (cj u hu _).2.prodMk (.const (by ugrow [])), fun e => (e (.rfl)).elim⟩)
  filter_upwards [both, h.axial, hr.sm, xp, p, sp] with i both a sm xp p sp
  obtain ⟨c, n, A, B⟩ := both
  refine ⟨c, n, fun s hs => ?_⟩
  have d : s/S ∈ Icc 0 1 := ⟨div_nonneg hs.1 sp.le, (div_le_one sp).mpr hs.2⟩
  constructor
  · intro z hz
    let u : V 2 := fun j => if j = 0 then s/S else z
    have hu (j : Fin 2) : u j ∈ Icc 0 1 := by unfold u; split <;> assumption
    apply a.ahead sm p (by positivity)
    simpa [u, div_mul_cancel₀ _ sp.ne'] using A u (fun j _ => hu j)
  · apply a.ahead sm p (by positivity)
    simpa [div_mul_cancel₀ _ sp.ne'] using B (fun _ => s/S) (fun _ _ => d)

end Avoid

section Perturbation

/-!
We close with a robust **ordinary real** threshold. We design the
design-scale separation at a preliminary stage; the theorem itself is
applied pointwise, later in the construction. In particular the budget
in its proof is not imposed on the rest of the proof.
-/

public structure Clear (S margin : ℝ) (v r : ℝ → ℝ) : Prop where
  strip (s) : s ∈ Icc 0 S → ∀ z ∈ strip, Ahead margin (U v r s) 4 z
  pole (s) : s ∈ Icc 0 S → ∀ z, |z| = 1 → Ahead margin (U v r s) 1 z

public structure Control (n : ℕ) (L S δ : ℝ) (v r : ℝ → ℝ) : Prop where
  safe : Safe v S δ
  time : S ≤ L
  delta : δ ≤ L
  inv : δ⁻¹ ≤ L
  smooth : ContDiff ℝ ∞ r
  even : Function.Even r
  bv (z) : z ∈ strip → jnorm n v z ≤ L
  br (z) : z ∈ strip → jnorm n r z ≤ L

/-- Design robust for any actual velocities which still obey the
control conditions and are within tolerance, with radial rate viewed
modulo constants. -/
@[expose] public def Robust (n : ℕ) (L S δ T tolerance : ℝ)
    (v r : ℝ → ℝ) (c : Fin 7 → ℝ) : Prop :=
  ∀ w g, Control n L S δ w g →
    (∀ z ∈ strip, |w z - v z| ≤ tolerance) →
    (∃ a : ℝ, ∀ z ∈ strip, |g z - (r z + T * shape c z) - a| ≤ tolerance) →
    Clear S tolerance w g

@[expose] public def Threshold (m n : ℕ) : Prop :=
  ∀ L S δ T x : ℝ, ∀ v r : ℝ → ℝ,
    n ≤ L → 0 < x → x ≤ (L^n)⁻¹ → x^m ≤ T → T ≤ x^32 →
    Control n L S δ v r → ∃ c : Fin 7 → ℝ,
      ‖c‖ ≤ 1 ∧ Robust n L S δ T (T*x^32) v r c

private theorem exponent_step (m : ℕ) {x T : ℝ}
    (p : 0 < x) (lo : x ^ m ≤ T) :
    (T*x^32) ^ (1 - ((m:ℝ)+32)⁻¹) ≤ T*x^31 := by
  have t : 0 < T := lt_of_lt_of_le (by positivity) lo
  apply le_of_mul_le_mul_right _ p
  calc
    _ ≤ (T*x^32) ^ (1 - ((m:ℝ)+32)⁻¹) * (T*x^32) ^ (((m:ℝ)+32)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have a := Real.rpow_le_rpow (by positivity : 0 ≤ x ^ m * x^32)
        (mul_le_mul_of_nonneg_right lo (by positivity)) (by positivity : 0 ≤ ((m:ℝ)+32)⁻¹)
      rw [← pow_add] at a
      rw [show (m:ℝ)+32 = ((m+32:ℕ):ℝ) by push_cast; rfl] at a ⊢
      rwa [Real.pow_rpow_inv_natCast p.le (show m+32 ≠ 0 from by omega)] at a
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]; ring

namespace Calm
variable {b : Budget} {v r w g : Hy (ℝ → ℝ)} {S δ s x T a : Hy ℝ} {c : Hy (Fin 7 → ℝ)}

private theorem gapJ (m : ℕ) (p : Ev (0 < x)) (lo : Ev (x ^ m ≤ T))
    (size : T*x^32 ≲[b] 1)
    (h : Calm b v S δ) (k : Calm b w S δ)
    (r₁ : Mild b r) (g₁ : Mild b g)
    (dv : ∀ y : Hy ℝ, Ev (y ∈ strip) → w y - v y ≲[b] T*x^32)
    (dr : ∀ y : Hy ℝ, Ev (y ∈ strip) → g y - r y - a ≲[b] T*x^32)
    (hs : Ev (s ∈ Icc 0 S)) {z : Hy ℝ} (hz : Ev (z ∈ strip)) :
    AllJetAt b (T*x^31) (fun y => J w g s y - J v r s y - a) z := by
  have cone : InterpCone b (fun y => Ev (y ∈ strip)) z 1 := by
    rw [show strip = Metric.closedBall 0 1 by rw [Real.closedBall_eq_Icc]; simp] at hz ⊢
    exact .of_closedBall hz
  have ac : a ≲[b] 1 := by ugrow [dr z hz, g₁.cost hz, r₁.cost hz, size]
  have j := ((k.mildJ g₁ hs).sub (h.mildJ r₁ hs)).sub (.const ac)
  have t : Ev (0 < T*x^32) := by
    filter_upwards [p, lo] with _ p lo
    have : 0 < T := (pow_pos p m).trans_le lo
    positivity
  refine (cone.all_gain (δ := T*x^32) (σ := 1-((m:ℝ)+32)⁻¹)
    ?_ (fun _ => j.jet) (t.mono le_of_lt) ?_ ?_).mono ?_
  · intro y hy
    vgrow [h.changeJ r₁ k.axial (g₁.sm.mono ContDiff.continuous) dv dr hy hs]
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  · exact sub_lt_self _ (by positivity)
  · ugrow [t, (ev_and.mpr ⟨p, lo⟩).mono fun q => exponent_step m q.1 q.2]

private theorem shear_gap
    (h : Calm b v S δ) (k : Calm b w S δ)
    (r₁ : Mild b r) (g₁ : Mild b g)
    (hs : Ev (s ∈ Icc 0 S)) {z ε : Hy ℝ} (hz : Ev (z ∈ strip))
    (dif : AllJetAt b ε (fun y => J w g s y - J v r s y - a) z) :
    AllJetAt b ε (fun y => U w g s y - U v r s y) z := by
  have jr := h.mildJ r₁ hs
  have jg := k.mildJ g₁ hs
  have js := AllJetAt.const (x := z) (c := s) (A := 1) (b := b)
    (by vgrow [range_bound hs h.time])
  have mul := js.mul ((jg.deriv.add jr.deriv).jet hz)
  refine ((jet_deriv (jet_deriv dif)).add
    ((mul.mul (jet_deriv dif)).mono (by ugrow []))).congr ?_
  filter_upwards [jr.sm, jg.sm] with i dr dg
  have eq : deriv (fun y => J w g s y - J v r s y - a)
      = deriv (J w g s) - deriv (J v r s) := by
    ext y
    rw [deriv_sub_const]
    exact deriv_sub (dg.differentiable (by simp) y) (dr.differentiable (by simp) y)
  refine .of_forall fun y => ?_
  dsimp only
  rw [eq, deriv_sub ((smD dg).differentiable (by simp) y)
    ((smD dr).differentiable (by simp) y), Pi.sub_apply]
  unfold U
  ring

private theorem quadratic (h : Calm b v S δ) (r₁ : Mild b r)
    (c₁ : Mild b (shape c)) (T : Hy ℝ)
    (hs : Ev (s ∈ Icc 0 S)) {z : Hy ℝ} (hz : Ev (z ∈ strip)) :
    AllJetAt b (T^2)
      (fun y => U v (fun z => r z + T * shape c z) s y - affineTest v r T c s y) z := by
  have jr := h.mildJ r₁ hs
  have jc := h.mildJ c₁ hs
  have j := (Mild.const (range_bound hs h.time)).mul (jc.deriv.pow 2)
  refine ((((AllJetAt.const (c := T^2) (A := T^2) (by vgrow [])).mul
    (j.jet hz))).mono (by ugrow [])).congr ?_
  filter_upwards [h.axial, r₁.sm, c₁.sm, jr.sm, jc.sm] with i g m n dr dc
  have d := deriv_combo dr dc (g.J_combo m n (a := 1) (b := T)
    (k := fun z => r z + T * shape c z) (by simp) s)
  refine .of_forall fun y => ?_
  unfold affineTest U response
  dsimp only
  rw [deriv_combo (smD dr) (smD dc) d, d]
  ring

end Calm

private theorem flip {f : ℝ → ℝ} (h : Function.Even f) (n : ℕ) (z) :
    iteratedDeriv n f z = (-1:ℝ)^n * iteratedDeriv n f (-z) := by
  have e := iteratedDeriv_comp_neg n f z
  rw [show (fun z => f (-z)) = f from funext h] at e
  exact e

private theorem Ahead.flip' {f : ℝ → ℝ} {l d z} (h : Function.Even f)
    (p : Ahead d f l |z|) : Ahead d f l z := by
  rcases abs_choice z with e | e
  · rwa [e] at p
  obtain ⟨i, a, c⟩ := p
  rw [e] at c
  exact ⟨i, a, by rw [flip h i z]; simpa [abs_mul, abs_pow]⟩

private theorem Axial.U_even {v r} (h : Axial v) (e : Function.Even r) (s) :
    Function.Even (U v r s) := by
  intro z
  have p := flip (h.J_neg e s)
  have a := p 1 z
  have b := p 2 z
  simp only [show 2 = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] at a b
  unfold U
  rw [b, a]
  ring

private theorem ahead_transfer {b : Budget} {z ε a d : Hy ℝ} {f g : Hy (ℝ → ℝ)} {l : ℕ}
    (tiny : ε ≺[b] a) (little : d ≺[b] a) (pos : Ev (0 < a))
    (hf : Ev (ContDiff ℝ ∞ f)) (hg : Ev (ContDiff ℝ ∞ g))
    (gap : AllJetAt b ε (g-f) z) (ahead : Ev (Ahead a f l z)) :
    Ev (Ahead d g l z) := by
  obtain ⟨i, hi⟩ := ev_exists.mp ahead
  obtain ⟨le, t⟩ := ev_and.mp hi
  refine ev_exists.mpr ⟨i, ev_and.mpr ⟨le, ?_⟩⟩
  have est := (gap l).iter le
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at est
  have eq : Ev (iteratedDeriv i (g-f) z = iteratedDeriv i g z - iteratedDeriv i f z) := by
    filter_upwards [hf, hg] with u m n
    have ok : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (i:ℕ∞) ≤ ⊤)
    exact iteratedDeriv_sub (n.contDiffAt.of_le ok) (m.contDiffAt.of_le ok)
  ugrow [tiny, little, pos, t, eq, est]

namespace Extraction
variable {b : Budget} {m : ℕ} {v r w g : Hy (ℝ → ℝ)} {S δ x T : Hy ℝ}

private theorem transfer (p : Ev (0 < x)) (tiny : x ≺[b] 1)
    (lo : Ev (x ^ m ≤ T)) (hi : Ev (T ≤ x^32))
    (h : Calm b v S δ) (k : Calm b w S δ)
    (r₁ : Mild b r) (g₁ : Mild b g) (e : Ev (Function.Even g)) {c : Hy (Fin 7 → ℝ)}
    (cm : Ev (‖c‖ ≤ 1))
    (dv : Ev (∀ z ∈ strip, |w z - v z| ≤ T*x^32))
    (dr : Ev (∃ a : ℝ, ∀ z ∈ strip, |g z - (r z + T * shape c z) - a| ≤ T*x^32))
    (ahead : Ev (∀ s ∈ Icc 0 S,
      (∀ z ∈ Icc 0 1, Ahead (T * x^12) (affineTest v r T c s) 4 z) ∧
      Ahead (T * x^12) (affineTest v r T c s) 1 1)) :
    Ev (Clear S (T*x^32) w g) := by
  suffices good : Ev (∀ s ∈ Icc 0 S,
      (∀ z ∈ Icc 0 1, Ahead (T*x^32) (U w g s) 4 z) ∧
      Ahead (T*x^32) (U w g s) 1 1) by
    filter_upwards [good, k.axial, e] with i q a e
    exact ⟨fun s hs z hz => Ahead.flip' (a.U_even e s)
      ((q s hs).1 _ ⟨abs_nonneg _, abs_le.mpr hz⟩),
      fun s hs z hz => Ahead.flip' (a.U_even e s) (by rw [hz]; exact (q s hs).2)⟩
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  have pos := (ev_and.mpr ⟨p, lo⟩).mono fun q => (pow_pos q.1 m).trans_le q.2
  have cost : T ≲[b] 1 := by ugrow [p, pos, tiny, hi]
  have c₁ := shape_mild (c := c) (b := b) (fun i => by vgrow [cm])
  have rm := r₁.add ((Mild.const cost).mul c₁)
  have af : Ev (ContDiff ℝ ∞ (affineTest v r T c s)) := by
    filter_upwards [h.axial, r₁.sm, c₁.sm] with i h m n
      using (h.U_smooth m s).add (contDiff_const.mul (h.resp_smooth m n s))
  have ag := (k.mildU g₁ hs).sm
  obtain ⟨a, da⟩ := ev_exists.mp dr
  have tr {z : Hy ℝ} (hz : Ev (z ∈ strip)) {l : ℕ}
      (q : Ev (Ahead (T*x^12) (affineTest v r T c s) l z)) :
      Ev (Ahead (T*x^32) (U w g s) l z) := by
    refine ahead_transfer (b := b) (ε := T*x^31) (by ugrow [tiny, p, pos])
      (by ugrow [tiny, p, pos]) (by ugrow [p, pos]) af ag ?_ q
    have dif := h.gapJ (a := a) m p lo (by ugrow [cost, tiny]) k rm g₁
      (fun y hy => by ugrow [(ev_and.mpr ⟨dv, hy⟩).mono fun p => p.1 _ p.2])
      (fun y hy => by ugrow [(ev_and.mpr ⟨da, hy⟩).mono fun p => p.1 _ p.2]) hs hz
    refine ((h.shear_gap k rm g₁ hs hz dif).add
      ((h.quadratic r₁ c₁ T hs hz).mono (by ugrow [hi, pos, p, tiny]))).congr ?_
    exact .of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  obtain ⟨m, n⟩ := ev_and.mp ((ev_and.mpr ⟨ahead, hs⟩).mono fun p => p.1 _ p.2)
  exact ev_and.mpr ⟨ev_forall.mpr fun z => ev_imp.mpr fun hz =>
    tr (hz.mono in_strip) (ev_imp.mp (ev_forall.mp m z) hz),
    tr (.of_forall ⟨by norm_num, le_rfl⟩) n⟩

variable {L : Hy ℝ} {k : ℕ} {n : Hy ℕ}

private theorem unpack (size : L ≲[b] 1) (high : Huge k (Nat.cast n))
    (ctl : Ev (Control n L S δ v r)) :
    Calm b v S δ ∧ Mild b r := by
  have safe := ctl.mono Control.safe
  have cost (i : ℕ) : Ev (i ≤ n) := (high _ (Std.const (i:ℝ))).mono fun p =>
    le_of_lt (Nat.cast_lt.mp p)
  refine ⟨⟨safe, ?_, ?_, ?_⟩, ctl.mono Control.smooth, ?_⟩
  · ugrow [safe.mono Safe.time, ctl.mono Control.time, size]
  · ugrow [safe.mono Safe.delta, ctl.mono Control.delta, ctl.mono Control.inv, size]
  · intro z hz i
    refine (JetAt.of_bound (k := n) size ?_).of_le (cost i)
    filter_upwards [ctl, hz] with u c hz using
      ⟨c.safe.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤)),
        c.bv z hz⟩
  · intro z hz i
    refine (JetAt.of_bound (k := n) size ?_).of_le (cost i)
    filter_upwards [ctl, hz] with u c hz using
      ⟨c.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤)), c.br z hz⟩

private theorem limit_threshold (m : ℕ) (high : Huge k (Nat.cast n)) :
    Ev (Threshold m n) := by
  unfold Threshold
  simp only [ev_forall, ev_imp]
  intro L S δ T x v r big p small lo hi ctl
  have large := high.mono big
  let b := Budget.poly k L
  have size : L ≲[b] 1 := large.same_poly.1
  have tiny : x ≺[b] 1 := by
    refine large.strict_poly_iff.mpr fun d hd => ?_
    filter_upwards [high d hd, large 1 (.const _), p, small] with u high large p small
    have lp := zero_lt_one.trans large
    rw [abs_one, abs_of_pos p]
    calc
      _ < L^(n:ℝ) * x := mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow_of_exponent_lt large high) p
      _ ≤ 1 := by
        rw [Real.rpow_natCast]
        exact (mul_le_mul_of_nonneg_left small (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
  have pos := (ev_and.mpr ⟨p, lo⟩).mono fun q => (pow_pos q.1 m).trans_le q.2
  obtain ⟨h, r₁⟩ := unpack size high ctl
  have mp := p.mono fun p => pow_pos p m
  obtain ⟨c, ok⟩ := ev_exists.mp (h.avoid r₁ p tiny pos m (by ugrow [lo, pos, mp]))
  obtain ⟨cm, ahead⟩ := ev_and.mp ok
  refine ev_exists.mpr ⟨c, ev_and.mpr ⟨cm, ?_⟩⟩
  refine ev_forall.mpr fun w => ev_forall.mpr fun g =>
    ev_imp.mpr fun fit => ev_imp.mpr fun dv => ev_imp.mpr fun dr => ?_
  obtain ⟨k, g₁⟩ := unpack size high fit
  exact transfer p tiny lo hi h k r₁ g₁ (fit.mono Control.even) cm dv dr ahead

private theorem produce (m k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ Threshold m n := by
  have high : Huge k (Nat.cast (fresh k)) := huge_fresh
  apply ev_const.mp
  filter_upwards [high 0 (.const _), limit_threshold m high] with i pos threshold
    using ⟨fresh k, Nat.cast_pos.mp pos, threshold⟩

end Extraction

public theorem threshold (m : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ Threshold m n :=
  Extraction.produce m 0

end Perturbation

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro
