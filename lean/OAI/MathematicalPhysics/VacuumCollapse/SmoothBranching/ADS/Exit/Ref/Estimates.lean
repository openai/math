module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Estimates for the fluence arguments

Toolbox used for the fluence arguments. Works in either direction
on segments; all integrals here are oriented.

* Integrating magnitude comparisons under pointwise hypotheses.
  `Through` for continuity, `Trail` for C¹, `Weight` for
  testing against nonnegative comparators.
* A short bisection argument (`slow`) for turning local
  infinitesimal-scale control into finite-scale control.
  In particular some simple Gronwall estimates
  (`Trail.gronwall`, `Trail.gronwall_bdd`).
* Second moment estimates (`Light`), including Hardy's inequality
  (`hardy_transfer` is for the P-vs-Q argument).
* The last part proves a pointwise-in-angle div-curl estimate with
  L² in the tick: `Hodge.Form`, `Hodge.Form.light`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref

open scoped FilterAll RealArith Ultra.Grow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed
open MeasureTheory (volume)

variable {a b x y z : Hy ℝ}

/-- On the unoriented segment. -/
def In (a b x : Hy ℝ) : Prop := Ev (x ∈ uIcc a b)

lemma In.start : In a b a := Ev.of_forall left_mem_uIcc
lemma In.stop : In a b b := Ev.of_forall right_mem_uIcc

lemma In.symm (h : In a b x) : In b a x := by
  filter_upwards [h] with i hi
  rw [uIcc_comm]
  exact hi

lemma In.trans (h : In x y z) (hx : In a b x) (hy : In a b y) : In a b z :=
  filter_all _ => uIcc_subset_uIcc ¡hx ¡hy ¡h

lemma In.of_icc (h : Ev (x ∈ Icc a b)) : In a b x :=
  filter_all _ => mem_uIcc_of_le (¡h).1 (¡h).2

lemma In.of_le (ha : Ev (a ≤ x)) (hb : Ev (x ≤ b)) : In a b x :=
  .of_icc (ha.and hb)

lemma In.icc (h : In a b x) (hab : Ev (a ≤ b)) : Ev (x ∈ Icc a b) := by
  filter_upwards [h, hab] with i h hab
  rwa [uIcc_of_le hab] at h

lemma In.bound (hy : In a b y) (hx : In a b x) : y - x ≲ b - a :=
  .of_abs_le (filter_all _ => abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc ¡hx ¡hy))

lemma in_all {p : Hy (ℝ → Prop)} (h : ∀ x : Hy ℝ, In a b x → Ev (p x)) :
    Ev (∀ x ∈ uIcc a b, p x) :=
  ev_forall.mpr fun x => ev_imp.mpr (h x)

/-! ### Regularity through a segment -/

variable {E : Type*} [NormedAddCommGroup E] {f g : Hy (ℝ → E)} {e d : Hy (ℝ → ℝ)}

/-- Continuity through a segment. -/
def Through (a b : Hy ℝ) (f : Hy (ℝ → E)) : Prop :=
  ∀ x : Hy ℝ, In a b x → Ev (ContinuousAt f x)

namespace Through

lemma symm (h : Through a b f) : Through b a f :=
  fun x hx => h x hx.symm

lemma cut (h : Through a b f) (hx : In a b x) (hy : In a b y) : Through x y f :=
  fun z hz => h z (hz.trans hx hy)

lemma all (h : Through a b f) : Ev (∀ x ∈ uIcc a b, ContinuousAt f x) :=
  in_all h

lemma on (h : Through a b f) : Ev (ContinuousOn f (uIcc a b)) :=
  h.all.mono fun h _ hx => (h _ hx).continuousWithinAt

lemma int (h : Through a b f) : Ev (IntervalIntegrable f volume a b) :=
  h.on.mono fun h => h.intervalIntegrable

lemma const {c : Hy E} : Through a b (fun _ => c) :=
  fun _ _ => filter_all _ => continuousAt_const

lemma add (hf : Through a b f) (hg : Through a b g) :
    Through a b (fun t => f t + g t) :=
  fun t ht => filter_all _ => (¡(hf t ht)).add ¡(hg t ht)

lemma sub (hf : Through a b f) (hg : Through a b g) :
    Through a b (fun t => f t - g t) :=
  fun t ht => filter_all _ => (¡(hf t ht)).sub ¡(hg t ht)

lemma norm (h : Through a b f) : Through a b (fun t => ‖f t‖) :=
  fun t ht => filter_all _ => (¡(h t ht)).norm

lemma abs (h : Through a b e) : Through a b (fun t => |e t|) := h.norm

lemma mul (he : Through a b e) (hd : Through a b d) :
    Through a b (fun t => e t * d t) :=
  fun t ht => filter_all _ => (¡(he t ht)).mul ¡(hd t ht)

lemma sq (he : Through a b e) : Through a b (fun t => e t ^ 2) :=
  fun t ht => filter_all _ => (¡(he t ht)).pow 2

lemma max (he : Through a b e) :
    ∃ x : Hy ℝ, In a b x ∧ ∀ y : Hy ℝ, In a b y → Ev (e y ≤ e x) := by
  have : Ev (∃ x ∈ uIcc a b, IsMaxOn e (uIcc a b) x) :=
    filter_all _ => isCompact_uIcc.exists_isMaxOn nonempty_uIcc ¡he.on
  obtain ⟨x, hx⟩ := ev_exists.mp this
  exact ⟨x, hx.left, fun _ hy => filter_all _ => (¡hx.right) ¡hy⟩

end Through

section
variable [NormedSpace ℝ E]
open intervalIntegral

lemma Through.add_int (hf : Through a b f) (hg : Through a b g) :
    Ev (∫ t in a..b, f t + g t = (∫ t in a..b, f t) + ∫ t in a..b, g t) :=
  filter_all _ => integral_add ¡hf.int ¡hg.int

lemma Through.sub_int (hf : Through a b f) (hg : Through a b g) :
    Ev (∫ t in a..b, f t - g t = (∫ t in a..b, f t) - ∫ t in a..b, g t) :=
  filter_all _ => integral_sub ¡hf.int ¡hg.int

lemma Through.split (hf : Through a b f) (hx : In a b x) :
    Ev (∫ t in a..b, f t = (∫ t in a..x, f t) + ∫ t in x..b, f t) :=
  filter_all _ => (integral_add_adjacent_intervals
    ¡(hf.cut .start hx).int ¡(hf.cut hx .stop).int).symm

lemma int_congr (h : ∀ t : Hy ℝ, In a b t → Ev (f t = g t)) :
    Ev (∫ t in a..b, f t = ∫ t in a..b, g t) :=
  filter_all _ => integral_congr (fun _ ht => (¡(in_all h)) _ ht)

/-- C¹ through a segment. -/
def Trail (a b : Hy ℝ) (f : Hy (ℝ → E)) : Prop :=
  ∀ x : Hy ℝ, In a b x → Ev (ContDiffAt ℝ 1 f x)

namespace Trail

lemma symm (h : Trail a b f) : Trail b a f :=
  fun x hx => h x hx.symm

lemma cut (h : Trail a b f) (hx : In a b x) (hy : In a b y) : Trail x y f :=
  fun z hz => h z (hz.trans hx hy)

lemma through (h : Trail a b f) : Through a b f :=
  fun x hx => filter_all _ => (¡(h x hx)).continuousAt

lemma th_der (h : Trail a b f) : Through a b (deriv f) :=
  fun x hx => filter_all _ =>
    ((¡(h x hx)).derivWithin (m := 0) (by simp)).continuousAt

lemma diff (h : Trail a b f) (hx : In a b x) : Ev (DifferentiableAt ℝ f x) :=
  filter_all _ => (¡(h x hx)).differentiableAt one_ne_zero

lemma sub (hf : Trail a b f) (hg : Trail a b g) :
    Trail a b (fun t => f t - g t) :=
  fun x hx => filter_all _ => (¡(hf x hx)).sub ¡(hg x hx)

lemma sub_der (hf : Trail a b f) (hg : Trail a b g) (hx : In a b x) :
    Ev (deriv (fun t => f t - g t) x = deriv f x - deriv g x) :=
  filter_all _ => deriv_fun_sub ¡(hf.diff hx) ¡(hg.diff hx)

lemma ftc [CompleteSpace E] (hf : Trail a b f) : Ev (f b - f a = ∫ t in a..b, deriv f t) :=
  filter_all _ =>
    (integral_deriv_eq_sub' _ rfl ¡(in_all fun _ hx => hf.diff hx) ¡hf.th_der.on).symm

end Trail

end

/-! ### Weights: nonnegative functions for comparison -/

open intervalIntegral

structure Weight (a b : Hy ℝ) (e : Hy (ℝ → ℝ)) : Prop where
  cont : Through a b e
  nn {x : Hy ℝ} : In a b x → Ev (0 ≤ e x)

lemma Through.weight (hf : Through a b f) : Weight a b (fun t => ‖f t‖) :=
  ⟨hf.norm, fun _ => .of_forall (norm_nonneg _)⟩

lemma Through.sq_weight (he : Through a b e) : Weight a b (fun t => e t ^ 2) :=
  ⟨he.sq, fun _ => .of_forall (sq_nonneg _)⟩

namespace Weight

lemma const (hx : Ev (0 ≤ x)) : Weight a b (fun _ => x) :=
  ⟨.const, fun _ => hx⟩

lemma abs (x : Hy ℝ) : Weight a b (fun _ => |x|) :=
  .const (.of_forall (abs_nonneg _))

lemma add (he : Weight a b e) (hd : Weight a b d) :
    Weight a b (fun t => e t + d t) :=
  ⟨he.cont.add hd.cont, fun hx => filter_all _ => add_nonneg ¡(he.nn hx) ¡(hd.nn hx)⟩

lemma mul (he : Weight a b e) (hd : Weight a b d) :
    Weight a b (fun t => e t * d t) :=
  ⟨he.cont.mul hd.cont, fun hx => filter_all _ => mul_nonneg ¡(he.nn hx) ¡(hd.nn hx)⟩

lemma sq (he : Weight a b e) : Weight a b (fun t => e t ^ 2) :=
  he.cont.sq_weight

lemma cut (he : Weight a b e) (hx : In a b x) (hy : In a b y) : Weight x y e :=
  ⟨he.cont.cut hx hy, fun hz => he.nn (hz.trans hx hy)⟩

lemma all_nn (he : Weight a b e) : Ev (∀ t ∈ uIcc a b, 0 ≤ e t) :=
  in_all fun _ ht => he.nn ht

lemma narrow (he : Weight a b e) (hx : In a b x) (hy : In a b y) :
    (∫ t in x..y, e t) ≲ ∫ t in a..b, e t := by
  refine .of_abs_le ?_
  filter_upwards [he.cont.int, he.all_nn, hx, hy] with i hi h hx hy
  refine abs_integral_mono_interval ?_ ?_ hi
  · exact Ioc_subset_Ioc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => h t (uIoc_subset_uIcc ht))

variable [NormedSpace ℝ E] {B : Budget}

private lemma aux_le {u v : ℝ} {r : ℝ → ℝ} {g : ℝ → E} (hr : IntervalIntegrable r volume u v)
    (h : ∀ t ∈ uIcc u v, ‖g t‖ ≤ r t) :
    ‖∫ t in u..v, g t‖ ≤ |∫ t in u..v, r t| := by
  rcases le_total u v with huv|huv
  · rw [uIcc_of_le huv] at h
    exact (norm_integral_le_of_norm_le huv
      (.of_forall fun t ht => h t ⟨ht.1.le, ht.2⟩) hr).trans (le_abs_self _)
  · rw [integral_symm, norm_neg, integral_symm (f := r), abs_neg]
    rw [uIcc_comm, uIcc_of_le huv] at h
    exact (norm_integral_le_of_norm_le huv
      (.of_forall fun t ht => h t ⟨ht.1.le, ht.2⟩) hr.symm).trans (le_abs_self _)

private lemma of_rel (he : Weight a b e) (C : Hy ℝ)
    (h : Ev (∀ t ∈ uIcc a b, |‖f t‖| ≤ C * |e t|)) :
    ‖∫ t in a..b, f t‖ ≲ C * ∫ t in a..b, e t := by
  refine .of_abs_le ?_
  filter_upwards [he.cont.int, he.all_nn, h] with i hi hn h
  rw [abs_of_nonneg (norm_nonneg _), ← integral_const_mul]
  refine aux_le (hi.const_mul _) (fun t ht => ?_)
  have hh := h t ht
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hn t ht)] at hh

lemma compareB (he : Weight a b e)
    (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≲[B] e t) :
    ‖∫ t in a..b, f t‖ ≲[B] ∫ t in a..b, e t := by
  obtain ⟨C, hc, -, hh⟩ := B.uniform (fun t => t ∈ uIcc a b) (fun t => ‖f t‖) e h
  exact (B.of_bound (he.of_rel C hh)).trans ((B.bound_one.mpr hc).mul_left .rfl)

lemma compare (he : Weight a b e)
    (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≲ e t) :
    ‖∫ t in a..b, f t‖ ≲ ∫ t in a..b, e t :=
  Budget.bound_base.mp (he.compareB fun t ht => Budget.bound_base.mpr (h t ht))

lemma compareL (he : Weight a b e)
    (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≺₀[B] e t) :
    ‖∫ t in a..b, f t‖ ≺₀[B] ∫ t in a..b, e t := by
  obtain ⟨C, hc, -, hh⟩ := B.uniform_little (fun t => t ∈ uIcc a b) (fun t => ‖f t‖) e h
  ugrow [he.of_rel C hh, hc]

end Weight

lemma int_const (a b x : Hy ℝ) :
    Ev ((∫ _ in a..b, x) = (b - a) * x) :=
  .of_forall (integral_const _)

lemma int_mul_left (a b x : Hy ℝ) (e : Hy (ℝ → ℝ)) :
    Ev ((∫ t in a..b, x * e t) = x * ∫ t in a..b, e t) :=
  .of_forall (integral_const_mul _ _)

section
variable [NormedSpace ℝ E] {B : Budget}

lemma int_supB (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≲[B] x) :
    ‖∫ t in a..b, f t‖ ≲[B] (b - a) * x := by
  refine ((Weight.abs x).compareB (fun t ht => (h t ht).trans
    (B.of_bound (abs_same x).2))).trans ?_
  exact (.of_ev_eq (int_const a b |x|) : Budget.Bound B _ _).trans
    (.mul .rfl (.abs .rfl))

lemma int_boundB (hlen : b - a ≲[B] 1)
    (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≲[B] x) :
    ‖∫ t in a..b, f t‖ ≲[B] x :=
  (int_supB h).trans (hlen.mul_left .rfl)

lemma int_sup (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≲ x) :
    ‖∫ t in a..b, f t‖ ≲ (b - a) * x :=
  Budget.bound_base.mp (int_supB fun t ht => Budget.bound_base.mpr (h t ht))

lemma int_bound (hlen : b - a ≲ 1) (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≲ x) :
    ‖∫ t in a..b, f t‖ ≲ x :=
  Budget.bound_base.mp (int_boundB (Budget.bound_base.mpr hlen)
    fun t ht => Budget.bound_base.mpr (h t ht))

lemma int_supL (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≺₀[B] x) :
    ‖∫ t in a..b, f t‖ ≺₀[B] (b - a) * x := by
  have w : Weight a b (fun _ => |x|) := .abs _
  have k := w.compareL (f := f) (B := B) fun t ht => by ugrow [h t ht]
  ugrow [k, int_const a b |x|]

lemma int_strict (hlen : b - a ≲[B] 1) (h : ∀ t : Hy ℝ, In a b t → ‖f t‖ ≺[B] x) :
    ‖∫ t in a..b, f t‖ ≺[B] x := by
  ugrow [int_supL fun t ht => (h t ht).little, (h a .start).nz, hlen]

end

lemma norm_eq {u v : Hy E} (h : Ev (u = v)) : ‖u‖ ≐ ‖v‖ :=
  .of_ev_eq (h.mono (congrArg norm))

section
variable [NormedSpace ℝ E] [CompleteSpace E] {B : Budget}

lemma Trail.changeB (hf : Trail a b f)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≲[B] x) :
    ‖f b - f a‖ ≲[B] (b - a) * x :=
  (B.of_bound (norm_eq hf.ftc).1).trans (int_supB h)

lemma Trail.change (hf : Trail a b f)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≲ x) :
    ‖f b - f a‖ ≲ (b - a) * x :=
  (norm_eq hf.ftc).1.trans (int_sup h)

lemma Trail.changeL (hf : Trail a b f)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≺₀[B] x) :
    ‖f b - f a‖ ≺₀[B] (b - a) * x := by
  ugrow [norm_eq hf.ftc, int_supL h]

end

/-! ### Gronwall

First, a local-to-global lemma for slow variation. If a function gains
an unbounded factor across a segment of bounded length, it must gain
such a factor even across some infinitesimal subsegment.
-/

private lemma bisect (h : e a ≺ e b) (n : ℕ) :
    ∃ x y : Hy ℝ, In a b x ∧ In a b y ∧ e x ≺ e y ∧ Ev ((y - x) * 2 ^ n = b - a) := by
  induction n with
  | zero => exact ⟨a, b, .start, .stop, h, filter_all _ => by rw [pow_zero, mul_one]⟩
  | succ n ih =>
    obtain ⟨x, y, hx, hy, hg, hw⟩ := ih
    let z : Hy ℝ := (x + y) / 2
    have hz : In a b z :=
      filter_all _ => ⟨by dsimp [z]; rarith [(¡hx).1, (¡hy).1],
                         by dsimp [z]; rarith [(¡hx).2, (¡hy).2]⟩
    by_cases hm : e z ≲ e x
    · exact ⟨z, y, hz, hy, hm.trans_strict hg, filter_all _ => by
        rw [pow_succ]; dsimp [z]; rarith [¡hw]⟩
    · exact ⟨x, z, hx, hz, hm, filter_all _ => by
        rw [pow_succ]; dsimp [z]; rarith [¡hw]⟩

lemma slow (hlen : b - a ≲ 1)
    (h : ∀ x y : Hy ℝ, In a b x → In a b y → y - x ≺ 1 → e y ≲ e x) :
    e b ≲ e a := by
  by_contra bad
  have pair (n : ℕ) :
      Ev (∃ x y, x ∈ uIcc a b ∧ y ∈ uIcc a b ∧
        |e x| * |2 ^ n| < |e y| ∧ (y - x) * 2 ^ n = b - a) := by
    obtain ⟨x, y, hx, hy, hg, hw⟩ := bisect bad n
    have hg' : Ev (|e x| * |2 ^ n| < |e y|) := by ugrow [hg]
    exact filter_all _ => ⟨x, y, ¡hx, ¡hy, ¡hg', ¡hw⟩
  obtain ⟨N, hn, hp⟩ := overspill _ pair
  have huge : 1 ≺ (2 : ℝ) ^ N := by
    intro hsmall
    obtain ⟨C, hc⟩ := bound_one_iff.mp hsmall
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt C one_lt_two
    exact ev_const.mp (filter_all _ =>
      hn'.not_ge ((pow_le_pow_right₀ one_le_two ¡(near_atTop.mp hn n)).trans
        ((le_abs_self _).trans ¡hc)))
  obtain ⟨x, hx⟩ := ev_exists.mp hp
  obtain ⟨y, hy⟩ := ev_exists.mp hx
  have hw : y - x ≺ 1 := by ugrow [hy.right.right.right, huge, hlen]
  show False
  ugrow [h x y hy.left hy.right.left hw, huge, hy.right.right.left]

namespace Trail

variable [NormedSpace ℝ E] [CompleteSpace E] {δ : Hy ℝ}

/-- On an infinitesimal interval the solution term is absorbed at the maximizer. -/
private lemma short (hf : Trail a b f) (he : Weight a b e) (hlen : b - a ≺ 1)
    (ha : ‖f a‖ ≲ δ) (herr : (∫ t in a..b, e t) ≲ δ)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≲ ‖f t‖ + e t) :
    ‖f b‖ ≲ δ := by
  obtain ⟨x, hx, hmax⟩ := hf.through.norm.max
  have dy : ‖f x - f a‖ ≲ ∫ t in a..x, ‖f t‖ + e t :=
    (norm_eq (hf.cut .start hx).ftc).1.trans
      (((hf.through.weight.add he).cut .start hx).compare fun t ht => h t (ht.trans .start hx))
  have mx : ‖∫ t in a..x, ‖f t‖‖ ≲ (x - a) * ‖f x‖ :=
    int_sup fun t ht => by ugrow [hmax t (ht.trans .start hx)]
  have mx' : (∫ t in a..x, ‖f t‖) ≺₀ ‖f x‖ := by
    ugrow [mx, (hx.bound .start).trans_strict hlen]
  have err := (he.narrow .start hx).trans herr
  have dy' := dy.trans (.of_ev_eq
    ((hf.through.norm.cut .start hx).add_int (he.cont.cut .start hx)))
  have tri : Ev (‖f x‖ ≤ ‖f x - f a‖ + ‖f a‖) := .of_forall (norm_le_norm_sub_add _ _)
  refine (Bound.of_le (.of_forall (norm_nonneg _)) (hmax b .stop)).trans ?_
  ugrow [ha, mx', err, dy', tri]

/-- Gronwall with an additive error, small in L¹. -/
lemma gronwall (hf : Trail a b f) (he : Weight a b e) (hlen : b - a ≲ 1)
    (ha : ‖f a‖ ≲ δ) (herr : (∫ t in a..b, e t) ≲ δ)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≲ ‖f t‖ + e t)
    (z : Hy ℝ) (hz : In a b z) : ‖f z‖ ≲ δ := by
  have key : ‖f z‖ + |δ| ≲ ‖f a‖ + |δ| := by
    apply slow (e := fun t => ‖f t‖ + |δ|) ((hz.bound .start).trans hlen)
    intro x y hx hy hs
    have hx := hx.trans .start hz
    have hy := hy.trans .start hz
    refine .add ((hf.cut hx hy).short (he.cut hx hy) hs ?_ ?_
      (fun t ht => h t (ht.trans hx hy))) ?_
    · ugrow []
    · exact ((he.narrow hx hy).trans herr).trans (by ugrow [])
    · ugrow []
  ugrow [key, ha]

lemma gronwall_const (hf : Trail a b f) (hlen : b - a ≲ 1)
    (ha : ‖f a‖ ≲ δ)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≲ ‖f t‖ + |δ|) :
    ∀ z : Hy ℝ, In a b z → ‖f z‖ ≲ δ :=
  hf.gronwall (.abs δ) hlen ha (by ugrow [int_const a b |δ|, hlen]) h

/-- Boundedness with integrable coefficient defect. -/
lemma gronwall_bdd (hf : Trail a b f) (he : Weight a b e) (hlen : b - a ≲ 1)
    (ha : ‖f a‖ ≲ 1) (herr : (∫ t in a..b, e t) ≺ 1)
    (h : ∀ t : Hy ℝ, In a b t → ‖deriv f t‖ ≲ (1 + e t) * (1 + ‖f t‖)) :
    ∀ z : Hy ℝ, In a b z → ‖f z‖ ≲ 1 := by
  obtain ⟨x, hx, hmax⟩ := hf.through.norm.max
  let M : Hy ℝ := 1 + ‖f x‖
  have kM : Ev (M = 1 + ‖f x‖) := .of_forall rfl
  have w₁ : Weight a b (fun _ => 1) := .const (.of_forall zero_le_one)
  have w₂ : Weight a b (fun t => M * e t) :=
    (Weight.const (show Ev (0 ≤ M) by ugrow [kM])).mul he
  have hsmall : ‖f x‖ ≲ 1 + |M * ∫ t in a..b, e t| := by
    refine hf.gronwall (w₁.add w₂) hlen ?_ ?_ ?_ x hx
    · exact ha.trans (by ugrow [])
    · refine (Bound.of_ev_eq (w₁.cont.add_int w₂.cont)).trans (.add ?_ ?_)
      · have hb : (∫ _ in a..b, (1 : ℝ)) ≲ 1 := by ugrow [int_const a b 1, hlen]
        exact hb.trans (by ugrow [])
      · ugrow [int_mul_left a b M e]
    · intro t ht
      have ht' : 1 + ‖f t‖ ≲ M := by ugrow [hmax t ht, kM]
      exact (h t ht).trans (by ugrow [ht', he.nn ht, w₂.nn ht])
  have bound : ‖f x‖ ≲ 1 := by ugrow [hsmall, kM, herr]
  intro z hz
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (hmax z hz)).trans bound

end Trail

/-! ### Second moments -/

private lemma cs_aux {a b : ℝ} (hab : a ≤ b) {e d : ℝ → ℝ}
    (he : IntervalIntegrable (fun t => e t ^ 2) volume a b)
    (hd : IntervalIntegrable (fun t => d t ^ 2) volume a b)
    (hed : IntervalIntegrable (fun t => e t * d t) volume a b) :
    (∫ t in a..b, e t * d t) ^ 2 ≤ (∫ t in a..b, e t ^ 2) * ∫ t in a..b, d t ^ 2 := by
  have h : discrim (∫ t in a..b, e t ^ 2) (2 * ∫ t in a..b, e t * d t)
      (∫ t in a..b, d t ^ 2) ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    rw [mul_comm _ (x * x), mul_right_comm 2 _ x, ← integral_const_mul,
      ← integral_const_mul (2 * x), ← integral_add (he.const_mul _) (hed.const_mul _),
      ← integral_add ((he.const_mul _).add (hed.const_mul _)) hd]
    exact integral_nonneg_of_forall hab (fun t => by rarith [sq_nonneg (x * e t + d t)])
  unfold discrim at h
  rarith [h]

lemma Through.cs (he : Through a b e) (hd : Through a b d) :
    (∫ t in a..b, e t * d t) ^ 2 ≲ (∫ t in a..b, e t ^ 2) * ∫ t in a..b, d t ^ 2 := by
  apply Bound.of_le (.of_forall (sq_nonneg _))
  filter_upwards [he.sq.int, hd.sq.int, (he.mul hd).int] with i h₁ h₂ h₃
  rcases le_total a b with h|h
  · exact cs_aux h h₁ h₂ h₃
  · rw [integral_symm b a, integral_symm b a, integral_symm b a, neg_sq, neg_mul_neg]
    exact cs_aux h h₁.symm h₂.symm h₃.symm

variable {B : Budget}

/-- A weight with small second moment. -/
structure Light (B : Budget) (a b : Hy ℝ) (e : Hy (ℝ → ℝ)) : Prop extends Weight a b e where
  light : (∫ t in a..b, e t ^ 2) ≺[B] 1

namespace Light

lemma mono (he : Light B a b e) (hd : Weight a b d)
    (h : ∀ t : Hy ℝ, In a b t → d t ≲[B] e t) :
    Light B a b d := by
  have k := he.sq.compareB (B := B) (f := fun t => d t ^ 2)
    (fun t ht => ((h t ht).pow 2).abs)
  exact ⟨hd, by ugrow [k, he.light]⟩

lemma cut (he : Light B a b e) (hx : In a b x) (hy : In a b y) : Light B x y e :=
  ⟨he.toWeight.cut hx hy, by ugrow [he.light, he.sq.narrow hx hy]⟩

lemma add (he : Light B a b e) (hd : Light B a b d) :
    Light B a b (fun t => e t + d t) := by
  have k := (he.sq.add hd.sq).compare (f := fun t => (e t + d t) ^ 2) (fun _ _ => by ugrow [])
  exact ⟨he.toWeight.add hd.toWeight,
    by ugrow [k, he.sq.cont.add_int hd.sq.cont, he.light, hd.light]⟩

lemma of_pointwise (he : Weight a b e) (hlen : b - a ≲[B] 1)
    (h : ∀ t : Hy ℝ, In a b t → e t ≺[B] 1) : Light B a b e := by
  have k := int_strict (f := fun t => e t ^ 2) (x := 1) hlen fun t ht => by ugrow [h t ht]
  exact ⟨he, by ugrow [k]⟩

lemma abs (hlen : b - a ≲[B] 1) (hx : x ≺[B] 1) : Light B a b (fun _ => |x|) :=
  .of_pointwise (.abs _) hlen (fun _ _ => by ugrow [hx])

lemma product (he : Light B a b e) (hd : Through a b d)
    (h : (∫ t in a..b, d t ^ 2) ≲[B] 1) :
    (∫ t in a..b, e t * d t) ≺[B] 1 := by
  ugrow [he.cont.cs hd, h, he.light]

lemma l1 (he : Light B a b e) (hlen : b - a ≲[B] 1) :
    (∫ t in a..b, e t) ≺[B] 1 := by
  simpa only [mul_one] using he.product (d := fun _ => 1) .const
    (by ugrow [int_const a b (1 ^ 2), hlen])

end Light

/-! ### Primitives -/

variable [NormedSpace ℝ E] [CompleteSpace E]

lemma smooth_prim {f : ℝ → E} {a x : ℝ} (hi : IntervalIntegrable f volume a x)
    (hc : ContDiffAt ℝ 0 f x) :
    ContDiffAt ℝ 1 (fun t => ∫ u in a..t, f u) x ∧
    HasDerivAt (fun t => ∫ u in a..t, f u) (f x) x := by
  obtain ⟨s, hs, hcont⟩ := contDiffAt_zero.mp hc
  obtain ⟨l, r, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hcont := hcont.mono hsub
  have hd (y) (hy : y ∈ Ioo l r) : HasDerivAt (fun t => ∫ u in a..t, f u) (f y) y := by
    have hseg : uIcc x y ⊆ Ioo l r :=
      fun _ hz => ⟨(lt_min hx.1 hy.1).trans_le hz.1, hz.2.trans_lt (max_lt hx.2 hy.2)⟩
    exact integral_hasDerivAt_right (hi.trans (hcont.mono hseg).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hy))
  refine ⟨ContDiffOn.contDiffAt ?_ (isOpen_Ioo.mem_nhds hx), hd x hx⟩
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hcont.congr (fun y hy => (hd y hy).deriv))⟩

lemma trail_prim (hf : ∀ t : Hy ℝ, In a b t → Ev (ContDiffAt ℝ 0 f t)) :
    Trail a b (fun t => ∫ u in a..t, f u) ∧
    ∀ t : Hy ℝ, In a b t → Ev (deriv (fun x => ∫ u in a..x, f u) t = f t) := by
  have hc : Through a b f := fun t ht => filter_all _ => (¡(hf t ht)).continuousAt
  exact ⟨fun t ht => filter_all _ => (smooth_prim ¡(hc.cut .start ht).int ¡(hf t ht)).1,
    fun t ht => filter_all _ => (smooth_prim ¡(hc.cut .start ht).int ¡(hf t ht)).2.deriv⟩

lemma Trail.prim (hf : Trail a b f) :
    Trail a b (fun t => ∫ u in a..t, f u) ∧
    ∀ t : Hy ℝ, In a b t → Ev (deriv (fun x => ∫ u in a..x, f u) t = f t) :=
  trail_prim (fun t ht => filter_all _ => (¡(hf t ht)).of_le (by simp))

/-! ### Hardy's inequality -/

private lemma hardy_id {v : ℝ → ℝ} {s t : ℝ} (h : HasDerivAt v s t) (ht : t ≠ 0) :
    HasDerivAt (fun t => v t ^ 2 / t) (2 * (v t / t) * s - (v t / t) ^ 2) t := by
  simp only [pow_two]
  have der := (h.mul h).div (hasDerivAt_id' t) ht
  refine der.congr_deriv ?_
  rw [Pi.mul_apply, div_eq_mul_inv, ← inv_pow]
  rarith [mul_inv_cancel₀ ht * (2 * s * v t * t⁻¹)]

private lemma hardy_sq {v e : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ContinuousOn e (uIcc a b))
    (h : ∀ t ∈ uIcc a b, HasDerivAt v (e t) t) :
    (∫ t in a..b, (v t / t) ^ 2) ≤ 4 * (∫ t in a..b, e t ^ 2) + 2 * (v a ^ 2 / a) := by
  have ht (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  have hu : ContinuousOn (fun t => v t / t) (uIcc a b) :=
    ContinuousOn.div (fun t hs => (h t hs).continuousAt.continuousWithinAt) continuousOn_id ht
  let d := fun t => 2 * (v t / t) * e t - (v t / t) ^ 2
  have hd : ContinuousOn d (uIcc a b) := ((continuousOn_const.mul hu).mul he).sub (hu.pow _)
  have hft : (∫ t in a..b, d t) = v b ^ 2 / b - v a ^ 2 / a :=
    integral_eq_sub_of_hasDerivAt (fun t hs => hardy_id (h t hs) (ht t hs))
      hd.intervalIntegrable
  have he2 : IntervalIntegrable (fun t => e t ^ 2) volume a b := (he.pow 2).intervalIntegrable
  have le : (∫ t in a..b, (v t / t) ^ 2) ≤ 4 * (∫ t in a..b, e t ^ 2) -
      2 * (∫ t in a..b, d t) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (he2.const_mul _) (hd.intervalIntegrable.const_mul _)]
    refine integral_mono_on hab (hu.pow 2).intervalIntegrable
      ((he2.const_mul _).sub (hd.intervalIntegrable.const_mul _)) ?_
    intro t _
    dsimp [d]
    rarith [sq_nonneg (2 * e t - v t / t)]
  rw [hft] at le
  rarith [le, div_nonneg (sq_nonneg (v b)) (ha.trans_le hab).le]

/-- Vector-valued Hardy inequality, with initial value term. -/
lemma hardy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : ℝ → E}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 f t) :
    (∫ t in a..b, (‖f t‖ / t) ^ 2) ≤
      4 * (∫ t in a..b, ‖deriv f t‖ ^ 2) + 2 * (‖f a‖ ^ 2 / a) := by
  have hc : ContinuousOn f (uIcc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hd (t) (ht : t ∈ uIcc a b) : ContDiffAt ℝ 0 (deriv f) t :=
    (hf t ht).derivWithin (by simp)
  have hd' : ContinuousOn (deriv f) (uIcc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let v (t : ℝ) := ‖f a‖ + ∫ u in a..t, ‖deriv f u‖
  have h (t) (ht : t ∈ uIcc a b) : HasDerivAt v ‖deriv f t‖ t := by
    obtain ⟨s, hs, hs'⟩ := contDiffAt_zero.mp (hd t ht)
    exact (smooth_prim
      ((hd'.mono (uIcc_subset_uIcc_left ht)).norm.intervalIntegrable)
      (contDiffAt_zero.mpr ⟨s, hs, hs'.norm⟩)).2.const_add _
  have va : v a = ‖f a‖ := by dsimp [v]; rw [integral_same, add_zero]
  rw [← va]
  refine le_trans ?_ (hardy_sq ha hab hd'.norm h)
  have cv : ContinuousOn v (uIcc a b) :=
    fun t ht => (h t ht).continuousAt.continuousWithinAt
  have hn (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  refine integral_mono_on hab ((hc.norm.div continuousOn_id hn).pow 2).intervalIntegrable
    ((cv.div continuousOn_id hn).pow 2).intervalIntegrable ?_
  intro t ht
  have hpos := (ha.trans_le ht.1).le
  refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hpos)
    (div_le_div_of_nonneg_right ?_ hpos) _
  have hsub := uIcc_subset_uIcc_left (mem_uIcc_of_le ht.1 ht.2)
  have hi : (∫ u in a..t, deriv f u) = f t - f a :=
    integral_deriv_eq_sub (fun u hu => (hf u (hsub hu)).differentiableAt one_ne_zero)
      (hd'.mono hsub).intervalIntegrable
  refine (norm_le_norm_sub_add (f t) (f a)).trans ?_
  rw [add_comm, ← hi]
  exact add_le_add le_rfl (norm_integral_le_integral_norm ht.1)

lemma In.pos (hx : In a b x) (ha : Ev (0 < a)) (hab : Ev (a ≤ b)) : Ev (0 < x) :=
  filter_all _ => (¡ha).trans_le (¡(hx.icc hab)).1

lemma Weight.div (he : Weight a b e) (ha : Ev (0 < a)) (hab : Ev (a ≤ b)) :
    Weight a b (fun t => e t / t) :=
  ⟨fun t ht => filter_all _ =>
      (¡(he.cont t ht)).div continuousAt_id (¡(ht.pos ha hab)).ne',
    fun ht => filter_all _ => div_nonneg ¡(he.nn ht) (¡(ht.pos ha hab)).le⟩

lemma Trail.hardy (hf : Trail a b f) (ha : Ev (0 < a)) (hab : Ev (a ≤ b))
    (init : ‖f a‖ ^ 2 / a ≺[B] 1)
    (hd : Light B a b (fun t => ‖deriv f t‖)) :
    Light B a b (fun t => ‖f t‖ / t) := by
  have h : (∫ t in a..b, (‖f t‖ / t) ^ 2) ≲
      4 * (∫ t in a..b, ‖deriv f t‖ ^ 2) + 2 * (‖f a‖ ^ 2 / a) :=
    .of_le (filter_all _ => integral_nonneg_of_forall ¡hab (fun _ => sq_nonneg _))
      (filter_all _ => Ref.hardy ¡ha ¡hab ¡(in_all hf))
  exact ⟨hf.through.weight.div ha hab, by ugrow [h, init, hd.light]⟩

/-- Transfer Hardy estimate: if `f'=t•g'` up to a small error and
`g` is small in L², then so is `f/t`. The lower boundary term must
be small as well. -/
lemma hardy_transfer (ha : Ev (0 < a)) (hab : Ev (a ≤ b)) (hlen : b - a ≲[B] 1)
    (hf : Trail a b f) (hg : Trail a b g)
    (init : ‖f a - a • g a‖ ^ 2 / a ≺[B] 1)
    (err : ∀ t : Hy ℝ, In a b t → ‖deriv f t - t • deriv g t‖ ≺[B] 1)
    (light : Light B a b (fun t => ‖g t‖)) :
    Light B a b (fun t => ‖f t‖ / t) := by
  let r : Hy (ℝ → E) := fun t => f t - t • g t
  have hr : Trail a b r :=
    hf.sub (fun t ht => filter_all _ => contDiffAt_id.smul ¡(hg t ht))
  have err' : Light B a b (fun t => ‖deriv r t + g t‖) := by
    refine .of_pointwise (hr.th_der.add hg.through).weight hlen (fun t ht => ?_)
    have k : Ev (deriv r t + g t = deriv f t - t • deriv g t) := by
      filter_upwards [hf.diff ht, hg.diff ht] with i h₁ h₂
      have der := h₁.hasDerivAt.sub ((hasDerivAt_id' t).smul h₂.hasDerivAt)
      change HasDerivAt r _ _ at der
      rw [der.deriv, one_smul, ← sub_sub, sub_add_cancel]
    ugrow [err t ht, norm_eq k]
  have dl : Light B a b (fun t => ‖deriv r t‖) := by
    refine (err'.add light).mono hr.th_der.weight fun t _ =>
      .of_le (.of_forall (norm_nonneg _)) ?_
    exact filter_all _ => by
      simpa only [add_sub_cancel_left] using norm_le_norm_add_norm_sub (deriv r t + g t) (deriv r t)
  have rl := hr.hardy ha hab init dl
  refine (rl.add light).mono (hf.through.weight.div ha hab) (fun t ht => ?_)
  have tri : Ev (‖f t‖ ≤ ‖r t‖ + ‖t‖ * ‖g t‖) :=
    filter_all _ => by rw [← norm_smul]; exact norm_le_norm_sub_add _ _
  ugrow [tri, ht.pos ha hab]

end
end

/-!
# A pointwise div-curl estimate with logarithmic loss

Used for transferring the angular derivatives of the parallel
frame along compact generators. Two parts:

1. At an interior point, one derivative of a one-form is bounded via
   just its div, curl and value, with logarithmic dependence on the
   higher derivatives.
2. Same with an L² norm in an additional variable (tick), via testing.

The first part uses radial averages of the derivative. One can
estimate their derivative w.r.t. log scale using div and curl only.
-/

noncomputable section

open Filter Set Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed
open MeasureTheory

namespace Hodge

variable {n : ℕ}

/-! ### Test functions supported on the unit ball -/

-- Coordinates carry the sup norm throughout.

local notation "Space" n : arg => Fin n → ℝ

def K : Set (Space n) := Metric.closedBall 0 1

lemma compactK : IsCompact (K (n := n)) := isCompact_closedBall _ _

section Ordinary
open SmoothBranching.Extensions
variable {w g : (Space n) → ℝ}

structure Test (w : (Space n) → ℝ) : Prop where
  cd (x) : ContDiffAt ℝ ∞ w x
  off (x) (hx : x ∉ K) : w x = 0

namespace Test

lemma supp (h : Test w) : tsupport w ⊆ K :=
  closure_minimal (fun x hx => by_contra fun hn => hx (h.off x hn)) compactK.isClosed

lemma diff (h : Test w) (x) : DifferentiableAt ℝ w x :=
  (h.cd x).differentiableAt (by simp)

lemma cont (h : Test w) : ContinuousOn w K :=
  fun x _ => (h.diff x).continuousAt.continuousWithinAt

lemma partials (h : Test w) (i : Fin n) : Test (pd i w) := by
  refine ⟨fun x => (h.cd x).pd i (by simp), fun x hx => ?_⟩
  have he : fderiv ℝ w x = 0 := by
    by_contra hn
    exact hx (h.supp (tsupport_fderiv_subset ℝ (subset_closure hn)))
  rw [pd, he]
  rfl

lemma int (h : Test w) (hg : ContinuousOn g K) :
    Integrable (fun x => w x * g x) := by
  apply (integrableOn_iff_integrable_of_support_subset _).mp
    ((h.cont.mul hg).integrableOn_compact compactK)
  exact fun x hx => by_contra fun hn => hx (by rw [Pi.mul_apply, h.off x hn, zero_mul])

lemma expand (h : Test w) (g : (Space n) → ℝ) :
    (∫ y in K, w y * g y) = ∫ y, w y * g y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [h.off y hy, zero_mul])

lemma ibp (h : Test w) (hg : ∀ y ∈ K, ContDiffAt ℝ 1 g y) (i : Fin n) :
    (∫ y in K, w y * pd i g y) = - ∫ y in K, pd i w y * g y := by
  have gc : ContinuousOn g K := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have pc : ContinuousOn (pd i g) K := fun y hy =>
    ((hg y hy).pd i (m := 0) (by simp)).continuousAt.continuousWithinAt
  rw [h.expand (pd i g), (h.partials i).expand g]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h.partials i).int gc) (h.int pc) (h.int gc)
    (fun y _ => h.diff y) (fun y hy => (hg y (h.supp hy)).differentiableAt one_ne_zero)

end Test

/-! ### A radial kernel -/

def rr (y : Space n) : ℝ := ∑ i, y i ^ 2

def bulb (t : ℝ) : ℝ := expNegInvGlue (1 - t)

def φ (y : Space n) : ℝ := bulb (rr y)

def vec (k : Fin n) (y : Space n) : ℝ := φ y * y k

lemma bulb_cd : ContDiff ℝ ∞ bulb :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

lemma rr_cd : ContDiff ℝ ∞ (rr (n := n)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

lemma φ_test : Test (φ (n := n)) := by
  refine ⟨fun _ => (bulb_cd.comp rr_cd).contDiffAt, fun x hx => ?_⟩
  apply expNegInvGlue.zero_of_nonpos
  apply sub_nonpos.mpr
  by_contra! h
  apply hx
  rw [K, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have : (x i) ^ 2 ≤ rr x := Finset.single_le_sum (f := fun j => (x j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← abs_one (α := ℝ), ← sq_le_sq, one_pow]
  exact this.trans h.le

lemma vec_test (k : Fin n) : Test (vec k) :=
  ⟨fun y => (φ_test.cd y).mul (contDiff_apply ℝ ℝ k).contDiffAt,
    fun y hy => by rw [vec, φ_test.off y hy, zero_mul]⟩

lemma φ_mass : 0 < ∫ y in K, φ (n := n) y := by
  have c : Continuous (φ (n := n)) := continuous_iff_continuousAt.mpr
    fun y => (φ_test.cd y).continuousAt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero φ_test.off]
  refine integral_pos_of_integrable_nonneg_nonzero (x := 0) c
    (c.integrable_of_hasCompactSupport (compactK.of_isClosed_subset
      (isClosed_tsupport _) φ_test.supp))
    (fun _ => expNegInvGlue.nonneg _) ?_
  exact (expNegInvGlue.pos_of_pos (by simp [rr])).ne'

lemma φ_pd (y : Space n) (j : Fin n) :
    pd j φ y = (2 * y j) * deriv bulb (rr y) := by
  have rr_pd : pd j rr y = 2 * y j := by
    unfold rr
    simp only [pow_two]
    rw [pd_fun_sum (fun i _ => (differentiableAt_apply i y).mul (differentiableAt_apply i y))]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [pd_fun_mul (differentiableAt_apply j y) (differentiableAt_apply j y), pd_proj, ite_eq_left rfl]
      rarith
    · intro i _ hij
      rw [pd_fun_mul (differentiableAt_apply i y) (differentiableAt_apply i y), pd_proj, ite_eq_right hij]
      rarith
  change pd j (bulb ∘ rr) y = _
  rw [pd_comp (bulb_cd.differentiable (by simp) _) (rr_cd.differentiable (by simp) y), rr_pd]
  conv_lhs => rw [← mul_one (2 * y j), ← smul_eq_mul, map_smul, fderiv_apply_one_eq_deriv]
  rfl

lemma vec_symm (j k : Fin n) : pd j (vec k) = pd k (vec j) := by
  funext y
  unfold vec
  rw [pd_fun_mul (φ_test.diff y) (differentiableAt_apply k y),
      pd_fun_mul (φ_test.diff y) (differentiableAt_apply j y),
      pd_proj, pd_proj, φ_pd, φ_pd]
  simp only [eq_comm (a := k) (b := j)]
  rarith

lemma vec_symm2 (i j k : Fin n) :
    pd j (pd i (vec k)) = pd k (pd i (vec j)) := by
  funext y
  have c (l) : ContDiffAt ℝ 2 (vec l) y := ((vec_test l).cd y).of_le (by decide)
  rw [pd_comm (c k) j i, pd_comm (c j) k i, vec_symm j k]

/-! ### Pairing with a rescaled test function -/

def scan (x : Space n) (w g : (Space n) → ℝ) (r : ℝ) : ℝ :=
  ∫ y in K, w y * g (x + r • y)

def Reg (x : Space n) (r : ℝ) (g : (Space n) → ℝ) : Prop :=
  ∀ y ∈ K, ContDiffAt ℝ ∞ g (x + r • y)

variable {x : Space n} {r : ℝ}

lemma Reg.pder (hg : Reg x r g) (i : Fin n) : Reg x r (pd i g) :=
  fun y hy => (hg y hy).pd i (by simp)

lemma Reg.cd (hg : Reg x r g) (y) (hy : y ∈ K) :
    ContDiffAt ℝ 1 (fun y => g (x + r • y)) y :=
  ((hg y hy).of_le (by simp)).comp y
    (contDiffAt_const.add (contDiffAt_id.const_smul r))

lemma Reg.int (hg : Reg x r g) (hw : Test w) :
    IntegrableOn (fun y => w y * g (x + r • y)) K :=
  (hw.cont.mul (fun y hy => (hg.cd y hy).continuousAt.continuousWithinAt)).integrableOn_compact
    compactK

lemma scan_sub (hw : Test w) {f : (Space n) → ℝ} (hf : Reg x r f) (hg : Reg x r g) :
    scan x w (fun z => f z - g z) r = scan x w f r - scan x w g r := by
  simp only [scan, mul_sub]
  exact integral_sub (hf.int hw) (hg.int hw)

lemma scan_sum (hw : Test w) {f : Fin n → (Space n) → ℝ}
    (hf : ∀ k, Reg x r (f k)) :
    scan x w (fun z => ∑ k, f k z) r = ∑ k, scan x w (f k) r := by
  simp only [scan, Finset.mul_sum]
  exact integral_finsetSum _ fun k _ => (hf k).int hw

lemma scan_pd (hw : Test w) (hg : Reg x r g) (i : Fin n) :
    r * scan x w (pd i g) r = - scan x (pd i w) g r := by
  unfold scan
  rw [← integral_const_mul]
  refine Eq.trans ?_ (hw.ibp hg.cd i)
  apply setIntegral_congr_fun compactK.measurableSet
  intro y hy
  have c : ContDiffAt ℝ 1 (fun z => x + r • z) y :=
    contDiffAt_const.add (contDiffAt_id.const_smul r)
  dsimp only
  rw [pd_fun_comp (f := fun z => x + r • z)
        ((hg y hy).differentiableAt (by simp)) (c.differentiableAt one_ne_zero),
      pd_const_add, show pd i (fun z => r • z) y = _ from pd_fun_const_smul (f := id) r,
      pd_id, map_smul, smul_eq_mul]
  exact mul_left_comm _ _ _

lemma scan_swap (hr : r ≠ 0) (hg : Reg x r g) (i j k : Fin n) :
    scan x (pd i (vec k)) (pd j g) r =
    scan x (pd i (vec j)) (pd k g) r := by
  apply mul_left_cancel₀ hr
  rw [scan_pd ((vec_test k).partials i) hg,
      scan_pd ((vec_test j).partials i) hg, vec_symm2 i j k]

lemma scan_der (hg : Reg x r g) :
    ContDiffAt ℝ 1 (scan x φ g) r ∧
    deriv (scan x φ g) r = ∑ k, scan x (vec k) (pd k g) r := by
  let h := fun (t : ℝ) (y : Space n) => φ y * g (x + t • y)
  have cd (y) (hy : y ∈ K) : ContDiffAt ℝ 1 (fun p => h p.1 p.2) (r, y) :=
    (((φ_test.cd y).comp (r, y) contDiffAt_snd).mul
      ((hg y hy).comp (r, y) (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd)))).of_le
      (by simp)
  refine ⟨contDiffAt_setIntegral_compact (f := h) compactK cd (by simp),
    (hasDerivAt_setIntegral_compact (f := h) compactK cd).deriv.trans ?_⟩
  symm
  refine (integral_finsetSum _ (fun k _ => (hg.pder k).int (vec_test k))).symm.trans ?_
  apply setIntegral_congr_fun compactK.measurableSet
  intro y hy
  have hr : HasDerivAt (fun t => x + t • y) y r := by
    simpa only [one_smul] using (((hasDerivAt_id' r).smul_const y).const_add x)
  have de := ((((hg y hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hr).const_mul
    (φ y)).deriv
  change deriv (fun t => h t y) r = _ at de
  dsimp only
  rw [de, fderiv_apply_eq_sum_pd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

lemma scan_comm (hg : Reg x r g) (k i : Fin n) :
    scan x w (pd k (pd i g)) r = scan x w (pd i (pd k g)) r :=
  setIntegral_congr_fun compactK.measurableSet (fun y hy =>
    congrArg (w y * ·) (pd_comm ((hg y hy).of_le (by decide)) k i))

variable {F : Fin n → (Space n) → ℝ}

/-- Log derivative of the radial average of ∂ᵢFⱼ,
written entirely with div and curl in the inputs. -/
lemma identity (hr : r ≠ 0) (hF : ∀ i, Reg x r (F i)) (i j : Fin n) :
    r * deriv (scan x φ (pd i (F j))) r =
      - (scan x (pd i (vec j)) (fun y => ∑ k, pd k (F k) y) r +
        ∑ k, scan x (pd i (vec k)) (fun y => pd k (F j) y - pd j (F k) y) r) := by
  rw [(scan_der ((hF j).pder i)).2, Finset.mul_sum,
    scan_sum ((vec_test j).partials i) (fun k => (hF k).pder k),
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scan_comm (hF j) k i, scan_pd (vec_test k) ((hF j).pder k),
      scan_sub ((vec_test k).partials i) ((hF j).pder k) ((hF k).pder j),
      scan_swap hr (hF k) i j k, add_sub_cancel]

end Ordinary

/-! ### Estimates -/

open Ultra.Budget (poly subpow)
variable {H : Hy ℝ}

lemma log_int {c D : ℝ} (hc : 0 < c) (hd : 0 < D) :
    (∫ r in (0 : ℝ)..c, D / (1 + r * D)) = Real.log (1 + c * D) := by
  have hn (r) (hr : r ∈ uIcc 0 c) : 1 + r * D ≠ 0 := by
    rw [uIcc_of_le hc.le] at hr
    exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.1 hd.le)).ne'
  have de (r) (hr : r ∈ uIcc 0 c) :
      HasDerivAt (fun r => Real.log (1 + r * D)) (D / (1 + r * D)) r := by
    simpa only [one_mul] using ((((hasDerivAt_id' r).mul_const D).const_add 1).log (hn _ hr))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt de, zero_mul, add_zero, Real.log_one, sub_zero]
  exact (continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    hn).intervalIntegrable

/-- Pay the logarithm as a subpower cost. -/
lemma pay_log {c : ℝ} {A : Hy (ℝ → ℝ)}
    (h : Huge 0 H) (hc : 0 < c) (hA : Trail 0 c A)
    (small : A c ≺[subpow 0 H] 1)
    (cheap : ∀ r : Hy ℝ, In 0 c r → deriv A r ≲[poly 0 H] 1)
    (logder : ∀ r : Hy ℝ, In 0 c r → r * deriv A r ≺[subpow 0 H] 1) :
    A 0 ≺[subpow 0 H] 1 := by
  obtain ⟨m, hm, mx⟩ := hA.th_der.abs.max
  let D : Hy ℝ := H * (1 + |deriv A m|)
  have kd : Ev (D = H * (1 + |deriv A m|)) := .of_forall rfl
  have hd : Ev (0 < D) := by ugrow [kd, h.pos]
  have dl : 1 ≺[subpow 0 H] D := by ugrow [kd, h.one_strict]
  have dc : D ≲[poly 0 H] 1 := by ugrow [kd, h.same_poly.1, cheap m hm]
  obtain ⟨hh, -, hs⟩ := h.scale_eq (x := 1 + c * D)
    (by ugrow [hd, hc]) (by ugrow [dl, hc]) (by ugrow [dc])
  have lk := hh.log_subpow
  rw [hs] at lk
  have hp (r : Hy ℝ) (hr : In 0 c r) : Ev (0 < 1 + r * D) := by
    ugrow [(hr.icc (.of_forall hc.le)).left, hd]
  have wt : Weight 0 c (fun r => D / (1 + r * D)) :=
    ⟨fun r hr => filter_all _ => continuousAt_const.div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (¡(hp r hr)).ne',
      fun {r} hr => by ugrow [hp r hr, hd]⟩
  have k : A c - A 0 ≺₀[subpow 0 H] ∫ r in (0 : ℝ)..c, D / (1 + r * D) := by
    have l := wt.compareL (f := deriv A) (B := subpow 0 H) fun r hr => by
      have d : deriv A r ≺[subpow 0 H] D := by ugrow [kd, h.one_strict, mx r hr]
      ugrow [d, hp r hr, logder r hr]
    ugrow [l, hA.ftc]
  have hi : Ev ((∫ r in (0 : ℝ)..c, D / (1 + r * D)) = Real.log (1 + c * D)) :=
    filter_all _ => log_int hc ¡hd
  ugrow [k, hi, lk, small]

lemma sample (f : (Space n) → ℝ) :
    ∃ y ∈ K, |∫ y in K, f y| ≤ (volume.real (K (n := n)) + 1) * |f y| := by
  have hv : 0 < volume.real (K (n := n)) + 1 :=
    add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let u := |∫ y in K, f y| / (volume.real (K (n := n)) + 1)
  by_contra! h
  have b y (hy : y ∈ K) : ‖f y‖ < u := (lt_div_iff₀' hv).mpr (h y hy)
  have hu := (norm_nonneg _).trans_lt (b 0 (Metric.mem_closedBall_self zero_le_one))
  have k : u * (volume.real (K (n := n)) + 1) ≤ u * volume.real (K (n := n)) := by
    rw [show u * _ = _ from div_mul_cancel₀ _ hv.ne']
    exact norm_setIntegral_le_of_norm_le_const compactK.measure_lt_top fun y hy => (b y hy).le
  rarith [k, hu]

variable {x : Hy (Space n)} {r : Hy ℝ} {c : ℝ} {w : (Space n) → ℝ}

lemma shifted (hc : 0 < c) (hr : In 0 c r) {y : Hy (Space n)} (hy : Ev (y ∈ K)) :
    Ev (‖(x + r • y) - x‖ ≤ c) := by
  filter_upwards [hr.icc (.of_forall hc.le), hy] with i hr hy
  rw [K, Metric.mem_closedBall, dist_zero_right] at hy
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1 hy).trans hr.2

lemma scan_bound (hc : 0 < c) (hr : In 0 c r) (hw : Test w)
    (x : Hy (Space n)) (g : Hy ((Space n) → ℝ)) :
    ∃ z : Hy (Space n), Ev (‖z - x‖ ≤ c) ∧ scan x w g r ≲ g z := by
  have s : Ev (∃ y ∈ K, |scan x w g r| ≤
      (volume.real (K (n := n)) + 1) * |w y * g (x + r • y)|) :=
    .of_forall (sample (fun y => w y * g (x + r • y)))
  obtain ⟨y, hy⟩ := ev_exists.mp s
  refine ⟨x + r • y, shifted hc hr hy.left, ?_⟩
  obtain ⟨C, h⟩ := compactK.exists_bound_of_continuousOn hw.cont
  have k : Ev (‖w y‖ ≤ C) := hy.left.mono (fun hy => h _ hy)
  ugrow [k, hy.right]

lemma sum_small {ι : Type} (s : Finset ι) {B : Budget} {f : Hy (ι → ℝ)}
    (h : ∀ i, f i ≺[B] 1) : ∑ i ∈ s, f i ≺[B] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; ugrow [ih, h i]

lemma sum_bound {ι : Type} (s : Finset ι) {B : Budget} {f : Hy (ι → ℝ)}
    (h : ∀ i, f i ≲[B] 1) : ∑ i ∈ s, f i ≲[B] 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable {F : Hy (Fin n → (Space n) → ℝ)}

structure Local (H : Hy ℝ) (x : Hy (Space n)) (c : ℝ)
    (F : Hy (Fin n → (Space n) → ℝ)) : Prop where
  pos : 0 < c
  jet (i : Fin n) (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    SmoothJetAt (poly 0 H) 1 (F i) z
  val (i : Fin n) (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    F i z ≺[subpow 0 H] 1
  curl (k j : Fin n) (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    pd k (F j) z - pd j (F k) z ≺[subpow 0 H] 1
  div (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    ∑ k, pd k (F k) z ≺[subpow 0 H] 1

lemma Local.reg (L : Local H x c F) (hr : In 0 c r) :
    Ev (∀ i, Reg x r (F i)) := by
  refine eventually_all.mpr fun i => ?_
  change Ev (∀ y ∈ K, ContDiffAt ℝ ∞ (F i) (x + r • y))
  exact ev_forall.mpr fun _ => ev_imp.mpr fun hy => (L.jet i _ (shifted L.pos hr hy)).sm

lemma Local.trail (L : Local H x c F) (i j : Fin n) : Trail 0 c (scan x φ (pd i (F j))) :=
  fun _ hr => filter_all _ => (scan_der (((¡(L.reg hr)) j).pder i)).1

lemma Local.bound (L : Local H x c F) (hr : In 0 c r) (i j : Fin n) :
    deriv (scan x φ (pd i (F j))) r ≲[poly 0 H] 1 := by
  have d : Ev (deriv (scan x φ (pd i (F j))) r =
      ∑ k, scan x (vec k) (pd k (pd i (F j))) r) :=
    filter_all _ => (scan_der (((¡(L.reg hr)) j).pder i)).2
  refine Budget.Bound.trans (.of_ev_eq d) (sum_bound _ fun k => ?_)
  obtain ⟨z, hz, h⟩ := scan_bound L.pos hr (vec_test k) x (pd k (pd i (F j)))
  ugrow [h, (((L.jet j z hz).pd i).pd k).val]

lemma Local.small (L : Local H x c F) (i j : Fin n) :
    scan x φ (pd i (F j)) c ≺[subpow 0 H] 1 := by
  have d : Ev (c * scan x φ (pd i (F j)) c = - scan x (pd i φ) (F j) c) :=
    filter_all _ => scan_pd φ_test ((¡(L.reg .stop)) j) i
  obtain ⟨z, hz, h⟩ := scan_bound L.pos .stop (φ_test.partials i) x (F j)
  ugrow [L.val j z hz, d, h, L.pos]

lemma Local.logder (L : Local H x c F) (hr : In 0 c r) (i j : Fin n) :
    r * deriv (scan x φ (pd i (F j))) r ≺[subpow 0 H] 1 := by
  by_cases rz : Ev (r = 0)
  · ugrow [rz]
  let div : Hy ((Space n) → ℝ) := fun y => ∑ k, pd k (F k) y
  let curl : Hy (Fin n → (Space n) → ℝ) := fun k y => pd k (F j) y - pd j (F k) y
  have d : Ev (r * deriv (scan x φ (pd i (F j))) r =
      - (scan x (pd i (vec j)) div r + ∑ k, scan x (pd i (vec k)) (curl k) r)) :=
    filter_all _ => identity ¡(ev_not.mpr rz) ¡(L.reg hr) i j
  have s : ∑ k, scan x (pd i (vec k)) (curl k) r ≺[subpow 0 H] 1 := by
    refine sum_small _ fun k => ?_
    obtain ⟨z, hz, h⟩ := scan_bound L.pos hr ((vec_test k).partials i) x (curl k)
    have c : curl k z ≺[subpow 0 H] 1 := L.curl k j z hz
    ugrow [c, h]
  obtain ⟨z, hz, h⟩ := scan_bound L.pos hr ((vec_test j).partials i) x div
  have v : div z ≺[subpow 0 H] 1 := L.div z hz
  ugrow [d, s, h, v]

lemma Local.estimate (L : Local H x c F) (hu : Huge 0 H) (i j : Fin n) :
    pd i (F j) x ≺[subpow 0 H] 1 := by
  have b := pay_log hu L.pos (L.trail i j) (L.small i j)
    (fun _ hr => L.bound hr i j) (fun _ hr => L.logder hr i j)
  simp only [scan, zero_smul, add_zero, integral_mul_const] at b
  ugrow [b, φ_mass (n := n)]

/-! ### Test against the tick variable -/

/-- Local hypotheses on a tick-dependent one-form. `H` is an
unbounded positive scale. `c` is a positive standard radius.
Smallness in L² is at power rate; the high norms need only be
polynomial. -/
public structure Form (H : Hy ℝ) (x : Hy (Space n)) (c : ℝ)
    (G : Hy (Fin n → ℝ → (Space n) → ℝ)) : Prop where
  huge : Huge 0 H
  pos : 0 < c
  jet (i : Fin n) (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c))
      (t : Hy ℝ) (ht : In 0 1 t) :
    SmoothJetAt (poly 0 H) 1 (fun p => G i p.2 p.1) (z, t)
  val (i : Fin n) (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    (∫ t in (0 : ℝ)..1, G i t z ^ 2) ≺[subpow 0 H] 1
  curl (k j : Fin n) (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    (∫ t in (0 : ℝ)..1, (pd k (G j t) z - pd j (G k t) z) ^ 2) ≺[subpow 0 H] 1
  div (z : Hy (Space n)) (hz : Ev (‖z - x‖ ≤ c)) :
    (∫ t in (0 : ℝ)..1, (∑ k, pd k (G k t) z) ^ 2) ≺[subpow 0 H] 1

structure Probe (H : Hy ℝ) (ψ : Hy (ℝ → ℝ)) : Prop where
  cd (t : Hy ℝ) (ht : In 0 1 t) : Ev (ContDiffAt ℝ ∞ ψ t)
  cheap (t : Hy ℝ) (ht : In 0 1 t) : ψ t ≲[poly 0 H] 1
  mass : (∫ t in (0 : ℝ)..1, ψ t ^ 2) ≲ 1

def read (ψ : ℝ → ℝ) (f : ℝ → (Space n) → ℝ) (x : Space n) :=
  ∫ t in (0 : ℝ)..1, ψ t * f t x

variable {G : Hy (Fin n → ℝ → (Space n) → ℝ)} {z : Hy (Space n)} {ψ : Hy (ℝ → ℝ)}

lemma Probe.cont (p : Probe H ψ) : Through 0 1 ψ :=
  fun t ht => filter_all _ => (¡(p.cd t ht)).continuousAt

lemma Probe.small (p : Probe H ψ) {f : Hy (ℝ → ℝ)} (hf : Through 0 1 f)
    (h : (∫ t in (0 : ℝ)..1, f t ^ 2) ≺[subpow 0 H] 1) :
    (∫ t in (0 : ℝ)..1, ψ t * f t) ≺[subpow 0 H] 1 := by
  ugrow [p.cont.cs hf, p.mass, h]

namespace Form

lemma cont (a : Form H x c G) (hz : Ev (‖z - x‖ ≤ c)) (i : Fin n) :
    Through 0 1 (fun t => G i t z) :=
  fun t ht => filter_all _ => (¡(a.jet i z hz t ht).sm).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

lemma left (a : Form H x c G) (hz : Ev (‖z - x‖ ≤ c)) (i : Fin n)
    {t : Hy ℝ} (ht : In 0 1 t) :
    AllJetAt (poly 0 H) 1 (G i t) z :=
  fun k => ((a.jet i z hz t ht).jet k).partial_left

lemma pd_cd (a : Form H x c G) (hz : Ev (‖z - x‖ ≤ c)) (i j : Fin n)
    {t : Hy ℝ} (ht : In 0 1 t) :
    Ev (ContDiffAt ℝ ∞ (fun t => pd i (G j t) z) t) := by
  filter_upwards [(a.jet j z hz t ht).sm] with _ h
  have c' : ContDiffAt ℝ ∞ (fun p => pd i (G j p.2) p.1) (z, t) :=
    contDiffAt_pds_param (f := fun y t => G j t y) h [i] (by simp)
  exact c'.comp t (contDiffAt_const.prodMk contDiffAt_id)

lemma pd_cont (a : Form H x c G) (hz : Ev (‖z - x‖ ≤ c)) (i j : Fin n) :
    Through 0 1 (fun t => pd i (G j t) z) :=
  fun _ ht => filter_all _ => (¡(a.pd_cd hz i j ht)).continuousAt

lemma integrand (a : Form H x c G) (p : Probe H ψ) (hz : Ev (‖z - x‖ ≤ c)) (i : Fin n)
    {t : Hy ℝ} (ht : In 0 1 t) :
    Ev (ContDiffAt ℝ ∞ (fun q => ψ q.2 * G i q.2 q.1) (z, t)) :=
  filter_all _ => ((¡(p.cd t ht)).comp (z, t) contDiffAt_snd).mul ¡(a.jet i z hz t ht).sm

lemma integrand_all (a : Form H x c G) (p : Probe H ψ) (hz : Ev (‖z - x‖ ≤ c)) (i : Fin n) :
    Ev (∀ t ∈ uIcc 0 1, ContDiffAt ℝ ∞ (fun q => ψ q.2 * G i q.2 q.1) (z, t)) :=
  in_all (fun _ ht => a.integrand p hz i ht)

lemma seg (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in uIcc 0 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, uIcc_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

lemma read_eq (ψ : ℝ → ℝ) (f : ℝ → (Space n) → ℝ) :
    read ψ f = fun z => ∫ t in uIcc 0 1, ψ t * f t z :=
  funext fun _ => seg _

lemma readJet (a : Form H x c G) (p : Probe H ψ) (hz : Ev (‖z - x‖ ≤ c)) (i : Fin n) :
    SmoothJetAt (poly 0 H) 1 (read ψ (G i)) z := by
  simp only [read_eq]
  constructor
  · intro k
    refine (JetAt.setIntegral_compact' (A := 1) (filter_all _ => isCompact_uIcc) ?_ ?_).mono
      (.const _)
    · exact fun _ ht => filter_all _ =>
        (¡(a.integrand p hz i ht)).of_le (WithTop.coe_le_coe.mpr le_top)
    · intro t ht
      exact (((AllJetAt.const (p.cheap t ht).abs).mul (a.left hz i ht)) k).mono (.const _)
  · intro _
    filter_upwards [a.integrand_all p hz i] with _ h
    exact contDiffAt_setIntegral_compact isCompact_uIcc h (by simp)

lemma read_pd (a : Form H x c G) (p : Probe H ψ) (hz : Ev (‖z - x‖ ≤ c)) (i j : Fin n) :
    Ev (pd i (read ψ (G j)) z = ∫ t in (0 : ℝ)..1, ψ t * pd i (G j t) z) := by
  filter_upwards [a.integrand_all p hz j] with _ h
  rw [read_eq, pd_setIntegral_compact isCompact_uIcc
    (fun t ht => (h t ht).of_le (by simp)), seg]
  exact setIntegral_congr_fun isCompact_uIcc.measurableSet (fun _ _ => pd_const_mul _)

lemma div_cont (a : Form H x c G) (hz : Ev (‖z - x‖ ≤ c)) :
    Through 0 1 (fun t => ∑ k, pd k (G k t) z) := by
  intro t ht
  have h : Ev (∀ k, ContinuousAt (fun t => pd k (G k t) z) t) :=
    eventually_all.mpr (fun k => a.pd_cont hz k k t ht)
  exact filter_all _ => tendsto_finsetSum _ (fun k _ => (¡h) k)

lemma div_eq (a : Form H x c G) (p : Probe H ψ) (hz : Ev (‖z - x‖ ≤ c)) :
    Ev (∑ k, pd k (read ψ (G k)) z = ∫ t in (0 : ℝ)..1, ψ t * ∑ k, pd k (G k t) z) := by
  have h : Ev (∀ k, pd k (read ψ (G k)) z = ∫ t in (0 : ℝ)..1, ψ t * pd k (G k t) z) :=
    eventually_all.mpr (fun k => a.read_pd p hz k k)
  have hi : Ev (∀ k, IntervalIntegrable (fun t => ψ t * pd k (G k t) z) volume 0 1) :=
    eventually_all.mpr (fun k => (p.cont.mul (a.pd_cont hz k k)).int)
  filter_upwards [h, hi] with _ h hi
  simp only [h, Finset.mul_sum]
  exact (intervalIntegral.integral_finsetSum (fun k _ => hi k)).symm

lemma read_local (a : Form H x c G) (p : Probe H ψ) :
    Local H x c (fun i => read ψ (G i)) where
  pos := a.pos
  jet i _ hz := a.readJet p hz i
  val i z hz := p.small (a.cont hz i) (a.val i z hz)
  div z hz := by ugrow [p.small (a.div_cont hz) (a.div z hz), a.div_eq p hz]
  curl k j z hz := by
    have h : Ev (pd k (read ψ (G j)) z - pd j (read ψ (G k)) z =
        ∫ t in (0 : ℝ)..1, ψ t * (pd k (G j t) z - pd j (G k t) z)) := by
      have s := (p.cont.mul (a.pd_cont hz k j)).sub_int (p.cont.mul (a.pd_cont hz j k))
      filter_upwards [s, a.read_pd p hz k j, a.read_pd p hz j k] with _ s e d
      simp only [e, d, mul_sub]
      exact s.symm
    ugrow [p.small ((a.pd_cont hz k j).sub (a.pd_cont hz j k)) (a.curl k j z hz), h]

/-- Pointwise angular derivative estimate, small in tick L². -/
public theorem light (a : Form H x c G) (i j : Fin n) :
    Light (subpow 0 H) 0 1 (fun t => |pd i (G j t) x|) := by
  have hx : Ev (‖x - x‖ ≤ c) :=
    filter_all _ => by simpa only [sub_self, norm_zero] using a.pos.le
  let I : Hy ℝ := ∫ t in (0 : ℝ)..1, (pd i (G j t) x) ^ 2
  let C : Hy ℝ := (1 + |I|)⁻¹
  have cval : Ev (C = (1 + |I|)⁻¹) := .of_forall rfl
  let ψ : Hy (ℝ → ℝ) := fun t => C * pd i (G j t) x
  have p : Probe H ψ := by
    constructor
    · exact fun _ ht => filter_all _ => contDiffAt_const.mul ¡(a.pd_cd hx i j ht)
    · intro t ht
      change C * _ ≲[poly 0 H] 1
      ugrow [cval, ((a.left hx j ht).pd i).val]
    · have k : Ev ((∫ t in (0 : ℝ)..1, ψ t ^ 2) = C ^ 2 * I) :=
        filter_all _ => by simp only [ψ, I, mul_pow, intervalIntegral.integral_const_mul]
      ugrow [cval, k]
  have s := (a.read_local p).estimate a.huge i j
  have k : Ev ((∫ t in (0 : ℝ)..1, ψ t * pd i (G j t) x) = C * I) :=
    filter_all _ => by simp only [ψ, I, mul_assoc, intervalIntegral.integral_const_mul, pow_two]
  have b : I ≺[subpow 0 H] 1 := by ugrow [s, a.read_pd p hx i j, k, cval]
  exact ⟨(a.pd_cont hx i j).weight, by simpa only [sq_abs] using b⟩

end Form
end Hodge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref
