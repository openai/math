module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbSolver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Sound ball systems

We show that chambers and sampled arrays are sound. This includes the
completeness statement with an internal limiting operation. We also give

* a characterization of chamber bounds by countably many internal tests
  (countable at the year level);
* the path-based causality implication;
* jet bounds for powers of the clock scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.LocalTactic
open Ultra Param
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ## Powers of the clock scale -/

section
variable [Clock] [ClockOK] [Scale]
variable {c t a : Hy ℝ}

omit [Clock] [ClockOK] in
private lemma typed_pow (ha : Std YY a) {x : Hy ℝ} (m : Mic 0 1 x) :
    Typed 0 0 (fun y => y ^ a) x :=
  ((Warm.of_std (P := (· = 1)) (.const 1) (.of_forall rfl)).perturb m.1).typed
    (ha.map fun a (y : ℝ) => y ^ a)
    (.of_forall (fun _ h => contDiffAt_id.rpow_const_of_ne (ne_zero_of_eq_one h)))

lemma Alive.hc_typed (ac : Alive c) : Typed 0 1 hc c := by
  intro k hk
  refine ⟨ClockOK.hc_smooth.mono fun h => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
    fun j hj => ?_⟩
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_zero, sub_zero, Real.norm_eq_abs]
  by_cases pj : Ev (0 < j)
  · exact (ac.ok.negl_iff.mp (ClockOK.hc_deriv ac (hk.of_le hj) pj) 1 (.const 1)).abs
  · simp only [Real.rpow_one]
    refine Budget.Bound.abs ((Budget.Bound.of_ev_eq ?_).trans (ac.same.1.mono level_le_sub))
    filter_upwards [ev_not.mpr pj] with i g
    rw [Nat.eq_zero_of_le_zero (not_lt.mp g), iteratedDeriv_zero]

lemma Alive.hc_pow_typed (ac : Alive c) (ha : Std YY a) :
    Typed 0 a (fun t => hc t ^ a) c := by
  let := ac.ok.fact
  have h := ac.hc_typed.const_smul_cost ((ac.same_rpow (.const (-1))).1.mono level_le_sub)
  simp only [smul_eq_mul, Real.rpow_neg_one, neg_add_cancel] at h
  have g := typed_pow ha (Mic.of_eq ((hc_pos c).mono fun p => (inv_mul_cancel₀ p.ne').symm))
  have h' := (g.comp (f := fun t => (hc c)⁻¹ * hc t) h).const_smul_cost
    ((ac.same_rpow ha).1.mono level_le_sub)
  simp only [add_zero, smul_eq_mul] at h'
  apply h'.congr
  filter_upwards [ClockOK.hc_positive] with i p
  filter_upwards with t
  rw [← Real.mul_rpow (p _).le (mul_nonneg (inv_nonneg.mpr (p _).le) (p _).le),
    mul_inv_cancel_left₀ (p _).ne']

omit [Scale] in
lemma ch_hc_pow (ha : Std YY a) :
    Ch 0 a (fun x => hc (x 0) ^ a) := by
  let m : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine Ch.mk ?_ ?_
  · filter_upwards [ClockOK.hc_positive, ClockOK.hc_smooth] with i p h
    exact (h.rpow_const_of_ne fun _ => (p _).ne').comp m.contDiff
  intro S x hx
  let := hx.ok.fact
  apply Typed.comp_centered (f := fun x : V 4 => x 0) (x := x) (hx.alive.hc_pow_typed ha)
  exact Typed.id_sub.map m

lemma Alive.hc_pow_shift (ac : Alive c) (ha : Std YY a) (h : t - c ≲[powb] 1) :
    hc t ^ a / hc c ^ a - 1 ≺[powb] 1 := by
  let := ac.ok.fact
  have g := ac.shift_hc h
  have m : Mic 0 1 (hc t / hc c) := by
    apply Mic.of_zero
    simp only [Real.norm_eq_abs]
    have e : hc t / hc c - 1 ≺[Budget.level YY] 1 := fun k => g (k.mono level_le_powb)
    ugrow [e]
  have diff : ‖(hc t / hc c) ^ a - (1 : ℝ) ^ a‖ ≲[powb] 1 * ‖hc t / hc c - 1‖ := by
    apply m.mean_value (f := fun y => y ^ a)
    intro z mz
    have f := typed_pow ha mz
    refine ⟨(f.jet (.const 1)).cd.mono fun u => u.differentiableAt (by simp), ?_⟩
    simpa only [_root_.sub_self, Real.rpow_zero] using f.fderiv.val.mono sub_le_powb
  simp only [Real.one_rpow, Real.norm_eq_abs, one_mul] at diff
  have e : Ev ((hc t / hc c) ^ a - 1 = hc t ^ a / hc c ^ a - 1) :=
    ClockOK.hc_positive.mono fun p => congrArg (· - _) (Real.div_rpow (p _).le (p _).le _)
  ugrow [g, diff, e]

end

/-! ## Countable intersections and countable unions of internal conditions -/

section Positive
variable {X Y : Type}

/-- Intersection of an internal family of conditions indexed by standard naturals
(year level). -/
def AllTests (p : Hy X → Prop) : Prop :=
  ∃ f : Hy (ℕ → X → Prop), ∀ x : Hy X, p @x ↔ ∀ n : Hy ℕ, Std YY n → Ev (f n x)

/-- Union version. -/
def SomeTest (p : Hy X → Prop) : Prop :=
  ∃ f : Hy (ℕ → X → Prop), ∀ x : Hy X, p @x ↔ ∃ n : Hy ℕ, Std YY n ∧ Ev (f n x)

variable {p q : Hy X → Prop}

lemma AllTests.congr (hp : AllTests p) (e : ∀ x : Hy X, p x ↔ q x) : AllTests q :=
  (show p = q from funext fun _ => propext (e _)) ▸ hp

lemma AllTests.ev (p : Hy (X → Prop)) : AllTests (fun x => Ev (p x)) :=
  ⟨fun _ => p, fun _ => ⟨fun h _ _ => h, fun h => h 0 (.const _)⟩⟩

lemma AllTests.and (hp : AllTests p) (hq : AllTests q) :
    AllTests (fun x => p @x ∧ q @x) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  refine ⟨fun n x => f n x ∧ g n x, fun x => ?_⟩
  simp only [hf, hg, ev_and, forall_and]

lemma AllTests.locality (hp : AllTests p) : Local YY p := by
  obtain ⟨_, h⟩ := hp
  rw [funext (fun x => propext (h @x))]
  show_local

lemma SomeTest.locality (hp : SomeTest p) : Local YY p := by
  obtain ⟨_, h⟩ := hp
  rw [funext (fun x => propext (h @x))]
  show_local

lemma AllTests.comp (hp : AllTests p) (t : Hy (Y → X)) : AllTests (fun y => p (t y)) :=
  let ⟨f, h⟩ := hp
  ⟨fun n y => f n (t y), fun _ => h _⟩

lemma SomeTest.comp (hp : SomeTest p) (t : Hy (Y → X)) : SomeTest (fun y => p (t y)) :=
  let ⟨f, h⟩ := hp
  ⟨fun n y => f n (t y), fun _ => h _⟩

lemma AllTests.forall_hy {p : Hy X → Hy Y → Prop}
    (h : AllTests (fun z : Hy (X × Y) => p z.1 z.2)) :
    AllTests (fun x => ∀ y : Hy Y, p @x @y) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun n x => ∀ y, f n (x, y), fun x =>
    ⟨fun h n hn => ev_forall.mpr fun y => (hf (x, y)).mp (h y) n hn,
     fun h y => (hf (x, y)).mpr fun n hn => (h n hn).all y⟩⟩

lemma SomeTest.ev (p : Hy (X → Prop)) : SomeTest (fun x => Ev (p x)) :=
  ⟨fun _ => p, fun _ => ⟨fun h => ⟨0, .const _, h⟩, fun ⟨_, _, h⟩ => h⟩⟩

lemma SomeTest.and (hp : SomeTest p) (hq : SomeTest q) :
    SomeTest (fun x => p @x ∧ q @x) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  refine ⟨fun n x => f n.unpair.1 x ∧ g n.unpair.2 x, fun x => ?_⟩
  simp only [hf, hg, ev_and]
  constructor
  · rintro ⟨⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩
    refine ⟨i.pair j, hi.map₂ hj Nat.pair, ?_⟩
    simp only [Nat.unpair_pair]
    exact ⟨ei, ej⟩
  · rintro ⟨n, hn, ei, ej⟩
    exact ⟨⟨_, hn.map (·.unpair.1), ei⟩, ⟨_, hn.map (·.unpair.2), ej⟩⟩

lemma SomeTest.imp (hp : SomeTest p) (hq : AllTests q) :
    AllTests (fun x => p @x → q @x) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  refine ⟨fun n x => f n.unpair.1 x → g n.unpair.2 x, fun x => ?_⟩
  simp only [hf, hg, ev_imp]
  constructor
  · exact fun h n hn e => h ⟨_, hn.map (·.unpair.1), e⟩ _ (hn.map (·.unpair.2))
  · rintro h ⟨i, hi, e⟩ j hj
    have h := h _ (hi.map₂ hj Nat.pair)
    simp only [Nat.unpair_pair] at h
    exact h e

lemma SomeTest.std_nat : SomeTest (fun n : Hy ℕ => Std YY n) :=
  ⟨fun i n => i = n, fun n => ⟨fun h => ⟨n, h, .of_forall rfl⟩, fun ⟨_, hi, e⟩ => hi.congr e⟩⟩

lemma SomeTest.congr (hp : SomeTest p) (e : ∀ x : Hy X, p x ↔ q x) : SomeTest q :=
  (show p = q from funext fun _ => propext (e _)) ▸ hp

lemma SomeTest.level_bound (f g : Hy (X → ℝ)) :
    SomeTest (fun x => f x ≲[Budget.level YY] g x) := by
  refine ⟨fun i x => |f x| ≤ (i + 1) * |g x|, fun x => ?_⟩
  constructor
  · rintro ⟨C, ⟨D, hD, eD⟩, _, e⟩
    refine ⟨⌈D⌉₊, hD.map (_), ?_⟩
    filter_upwards [e, eD] with i h e
    exact h.trans (mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans e).trans
        ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _))
  · rintro ⟨i, hi, e⟩
    refine ⟨i + 1, ?_, .of_forall (by intro; positivity), e⟩
    exact (Budget.bound_one _).mp (hi.map fun i => (i + 1 : ℝ)).level_bound

private lemma exists_loss {d : Hy ℝ} (hd : Std YY d) (pd : Ev (0 < d)) :
    ∃ n : Hy ℕ, Std YY n ∧ Ev (1 / (n + 1 : ℝ) < d) :=
  (hd.map (fun d (n : ℕ) => 1 / (n + 1 : ℝ) < d)).ev_exists.mp
    (pd.mono fun p => exists_nat_one_div_lt p)

lemma SomeTest.inner : SomeTest Inner := by
  refine ⟨fun n x => rad (sp x) ≤ Rcpu - 1 / (n + 1 : ℝ), fun x => ?_⟩
  constructor
  · rintro ⟨r, hr, e⟩
    obtain ⟨n, hn, g⟩ := exists_loss (hr.map (Rcpu - ·)) (e.mono fun h => sub_pos.mpr h.1)
    refine ⟨n, hn, ?_⟩
    filter_upwards [e, g] with i e g
    exact e.2.trans (le_sub_comm.mp g.le)
  · rintro ⟨n, hn, e⟩
    exact ⟨_, hn.map (fun n => Rcpu - 1 / (n + 1 : ℝ)), e.mono fun h =>
      ⟨sub_lt_self _ (by positivity), h⟩⟩

lemma SomeTest.late [Clock] : SomeTest Late := ⟨fun n t => Param.Y ≤ yr t + n, fun _ => Iff.rfl⟩

lemma SomeTest.alive [Clock] [ClockOK] (t h : Hy (X → ℝ)) :
    SomeTest (fun x => @Alive _ ⟨h x⟩ (t x)) :=
  ((late.comp t).and ((SomeTest.ev (fun x => 0 < h x)).and
    ((level_bound h (hc ∘ t)).and (level_bound (hc ∘ t) h)))).congr
      fun x => letI : Scale := ⟨h x⟩; alive_iff.symm

lemma AllTests.cost [Clock] [ClockOK] (t h a f : Hy (X → ℝ)) :
    AllTests (fun x => letI : Scale := ⟨h x⟩; Alive (t x) → f x ≲[sub] hh ^ (a x)) := by
  have base : AllTests (fun x =>
      ∀ n : Hy ℕ, Std YY n → Ev (|f x| ≤ h x ^ (a x - 1 / (n + 1 : ℝ)))) :=
    ⟨fun n x => |f x| ≤ h x ^ (a x - 1 / (n + 1 : ℝ)), fun _ => Iff.rfl⟩
  refine ((SomeTest.alive t h).imp base).congr fun x => imp_congr_right fun ht => ?_
  let : Scale := ⟨h x⟩
  rw [ht.ok.bound_iff]
  constructor
  · intro b d hd pd
    obtain ⟨n, hn, g⟩ := exists_loss hd pd
    filter_upwards [b n hn, g, ht.ok.pos, ht.ok.lt_one] with i e g p l
    exact e.trans (Real.rpow_le_rpow_of_exponent_ge p l.le (sub_le_sub_left g.le _))
  · exact fun b n hn => b _ (hn.map (fun n => 1 / (n + 1 : ℝ))) (.of_forall (by intro; positivity))

end Positive

/-! ### Completeness -/

section
variable {E : Type} [AddCommGroup E]
variable {B : Hy ℝ → Hy E → Prop}

private lemma prefix_selector (X Y : Type) [Nonempty Y] (q : X → ℕ → Y → Prop)
    (N : ℕ) :
    ∃ f : X → Y, ∀ x n, n ≤ N → (∃ y, ∀ i ≤ n, q x i y) → q x n (f x) := by
  classical
  let m x := Nat.findGreatest (fun n => ∃ y, ∀ i ≤ n, q x i y) N
  exact ⟨fun x => Classical.epsilon fun y => ∀ i ≤ m x, q x i y,
    fun x n le h =>
      (Classical.epsilon_spec (p := fun y => ∀ i ≤ m x, q x i y)
        (Nat.findGreatest_spec (P := fun n => ∃ y, ∀ i ≤ n, q x i y) le h)) n
          (Nat.le_findGreatest le h)⟩

lemma AllTests.complete
    (pos : AllTests (fun z : Hy (ℝ × E) => B z.1 z.2))
    (zero : ∀ {a : Hy ℝ}, Std YY a → B a 0)
    (add : ∀ {a : Hy ℝ} {x y : Hy E}, Std YY a → B a x → B a y → B a (x + y))
    (mono : ∀ {a b : Hy ℝ} {x : Hy E}, Std YY a → Std YY b → Ev (b ≤ a) → B a x → B b x)
    {a d : Hy ℝ} (ha : Std YY a) (hd : Std YY d) (pd : Ev (0 < d)) :
    ∃ lim : Hy ((ℕ → E) → E), ∀ x : Hy (ℕ → E),
      (∀ n : Hy ℕ, Std YY n → B (a + n * d) (x (n + 1) - x n)) →
      ∀ n : Hy ℕ, Std YY n → B (a + n * d) (lim x - x n) := by
  have lb := pos.locality
  obtain ⟨t, ht⟩ := pos
  let q : Hy ((ℕ → E) → ℕ → E → Prop) :=
    fun x n y => ∀ i ≤ n, ∀ j ≤ n, t j (a + i * d, y - x i)
  obtain ⟨l, hl⟩ := ev_exists.mp (.of_forall (prefix_selector _ _ q (giant (YY + 1))))
  refine ⟨l, ?_⟩
  intro x step n hn
  refine (ht (a + n * d, l x - x n)).mpr fun k hk => ?_
  let m : Hy ℕ := max n k
  have hm : Std YY m := hn.map₂ hk max
  have g : Ev (q x m (l x)) := by
    have pre : Ev (∀ i ≤ m, q x i (x m)) := by
      refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun j =>
        ev_imp.mpr fun hj => ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
      exact (ht _).mp (Sound.cauchy_of_steps lb zero add mono ha hd pd step j
        ((hm.of_le hi).of_le hj) m hm ((hj.and hi).mono fun h => h.1.trans h.2))
        k ((hm.of_le hi).of_le hk)
    have high := not_std_iff.mp (not_std_giant (Nat.lt_succ_self YY)) m hm
    filter_upwards [hl, pre, high] with i h e lt
    exact h x m lt.le ⟨_, e⟩
  exact g.mono fun h => h n (le_max_left ..) k (le_max_right ..)

end

/-! ## Samples -/

namespace Samples
variable [Clock] {E F I : Type} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (S : Hy I → Prop) (τ : Hy (I → ℝ)) (π : Hy (E →ₗ[ℝ] I → F))

/-- Bound on samples. -/
def Bound (a : Hy ℝ) (x : Hy E) :=
  Scaled (∀ i : Hy I, S i → Alive (τ i) → ‖π x i‖ ≲[sub] hh ^ a)

def Path [Scale] (c : Hy ℝ) (z : Hy (ℝ → E)) :=
  ∀ i : Hy I, S i → Alive (τ i) → Zone c (τ i) → Regular (fun t => π (z t) i)

def Rescaled (d : Hy ℝ) (x y : Hy E) :=
  ∀ i : Hy I, S i → Late (τ i) → Ev (π y i = hc (τ i) ^ d • π x i)

lemma bound_allTests [ClockOK] (h : SomeTest S) :
    AllTests (fun z : Hy (ℝ × E) => Bound S τ π z.1 z.2) := by
  unfold Bound Scaled
  apply AllTests.forall_hy
  apply AllTests.forall_hy
  exact (h.comp Prod.snd).imp (AllTests.cost (X := ((ℝ × E) × ℝ) × I)
    (fun z => τ z.2) (fun z => z.1.2)
    (fun z => z.1.1.1) (fun z => ‖π z.1.1.2 z.2‖))

lemma local_path [Scale] (h : Local YY S) : Local₂ YY (Path S τ π) := by
  show_local [h]

variable {S τ π} {a b c d t : Hy ℝ} {x y : Hy E}

lemma Bound.zero : Bound S τ π a 0 := by
  apply Scaled.mk
  intro _ i h ht
  simp only [map_zero, Pi.zero_apply, norm_zero]
  ugrow []

lemma Bound.mono (hx : Bound S τ π a x) (e : Ev (b ≤ a)) :
    Bound S τ π b x := by
  exact Scaled.mk fun i h ht => (hx.now i h ht).trans (ht.ok.rpow_le e)

lemma Bound.add (hx : Bound S τ π a x) (hy : Bound S τ π a y) :
    Bound S τ π a (x + y) := by
  apply Scaled.mk
  intro _ i h ht
  simp only [map_add, Pi.add_apply]
  have e : Ev (‖π x i + π y i‖ ≤ ‖π x i‖ + ‖π y i‖) := .of_forall (norm_add_le ..)
  ugrow [e, hx.now i h ht, hy.now i h ht]

lemma Bound.smul (hx : Bound S τ π a x) (lt : Lim t) :
    Bound S τ π a (t • x) := by
  apply Scaled.mk
  intro _ i h ht
  simp only [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  ugrow [hx.now i h ht, lt.mono level_le_sub]

lemma Path.const [Scale] (ha : Std YY a) (hx : Bound S τ π a x) : Path S τ π c (fun _ => x) :=
  fun i h ht _ => by
    let := ht.ok.fact
    exact Regular.const (ht.ok.moderate_iff.mpr ⟨a, ha, hx.now i h ht⟩)

lemma Path.add [Scale] {z w : Hy (ℝ → E)} (hz : Path S τ π c z) (hw : Path S τ π c w) :
    Path S τ π c (fun t => z t + w t) :=
  fun i h ht g => by
    let := ht.ok.fact
    simpa using (hz i h ht g).add (hw i h ht g)

lemma Path.neg [Scale] {z : Hy (ℝ → E)} (hz : Path S τ π c z) :
    Path S τ π c (fun t => -z t) :=
  fun i h ht g => by simpa using (hz i h ht g).neg

variable [ClockOK]

lemma Rescaled.bound (g : Rescaled S τ π (-d) x y)
    (hd : Std YY d) (hx : Bound S τ π (a + d) x) : Bound S τ π a y := by
  apply Scaled.mk
  intro _ i h ht
  have e : Ev (‖π y i‖ = |hc (τ i) ^ (-d)| * ‖π x i‖) := by
    filter_upwards [g i h ht.late] with j e
    rw [e, norm_smul, Real.norm_eq_abs]
  ugrow [e, hx.now i h ht, ht.ok.pos,
    (ht.same_rpow (hd.map (-·))).1.mono level_le_sub]

lemma Rescaled.spike_path [Scale] (g : Rescaled S τ π (-d) x y)
    (hd : Std YY d) (ha : Std YY a) (hx : Bound S τ π (a + d) x) (ac : Alive c) :
    Path S τ π c (spike y x (hc c ^ d)) := by
  intro i h ht z
  let := ac.ok.fact
  have k := Path.const ha (g.bound hd hx) i h ht z
  apply (Regular.id.smul k).close
  intro t _
  by_cases e : Ev (t = hc c ^ d)
  · have n : Ev (‖π (spike y x (hc c ^ d) t) i - t • π y i‖ =
        |hc c ^ d / hc (τ i) ^ d - 1| * ‖π x i‖) := by
      filter_upwards [e, g i h ht.late, hc_pos (τ i)] with j e eq p
      unfold spike
      rw [ite_eq_left e, eq, e, smul_smul, Real.rpow_neg p.le, ← div_eq_mul_inv,
        norm_sub_rev, ← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]
    have shift := ht.hc_pow_shift hd (t := c) (by simpa using (z.moderate ac.ok).neg)
    have m := ac.ok.moderate_iff.mpr ⟨_, ha.map₂ hd (· + ·), hx.now i h ht⟩
    ugrow [n, shift, m]
  · have n : Ev (‖π (spike y x (hc c ^ d) t) i - t • π y i‖ = 0) := by
      filter_upwards [ev_not.mpr e] with j ne
      simp [spike, ne]
    ugrow [n]

/-- Soundness criterion from sample bounds. `B` is required to imply
such bounds; if `B` holds at a lower cost, better sample bounds must imply
`B` at a higher cost. -/
theorem sound {B : Hy ℝ → Hy E → Prop}
    (ls : Local YY S)
    (pos : AllTests (fun z : Hy (ℝ × E) => B z.1 z.2))
    (zero : ∀ {a : Hy ℝ}, Std YY a → B a 0)
    (add : ∀ {a : Hy ℝ} {x y : Hy E}, Std YY a → B a x → B a y → B a (x + y))
    (smul : ∀ {a t : Hy ℝ} {x : Hy E}, Std YY a → Lim t → B a x → B a (t • x))
    (bound : ∀ {a : Hy ℝ} {x : Hy E}, Std YY a → B a x → Bound S τ π a x)
    (sharp : ∀ {a b : Hy ℝ} {x : Hy E},
      Std YY a → Std YY b → B a x → Bound S τ π b x → B b x)
    (scale : ∀ {a d : Hy ℝ} {x : Hy E},
      Std YY a → Std YY d → Ev (0 < d) → B (a + d) x →
        ∃ y : Hy E, B a y ∧ Rescaled S τ π (-d) x y) :
    Sound B (Path S τ π) := by
  have mono {a b : Hy ℝ} {x : Hy E} (ha : Std YY a) (hb : Std YY b)
      (e : Ev (b ≤ a)) (hx : B a x) : B b x :=
    sharp ha hb hx ((bound ha hx).mono e)
  refine ⟨pos.locality, local_path _ _ _ ls, zero, add, smul, mono,
    fun _ ha hx => Path.const ha (bound ha hx), fun _ => Path.add, fun _ => Path.neg,
    ?_, pos.complete zero add mono, ?_, ?_⟩
  · intro _ a c z ac ha hz ap i h ht g
    let := ac.ok.fact
    apply Regular.of_approx ha (fun t l => (bound ha (hz t l)).now i h ht)
    intro d hd
    obtain ⟨w, pw, e⟩ := ap d hd
    exact ⟨_, pw i h ht g, fun t l => by simpa using (bound hd (e t l).2).now i h ht⟩
  · intro a d x ha hd pd hx
    obtain ⟨y, hy, sc⟩ := scale ha hd pd hx
    exact ⟨y, hy, fun _ ac => sc.spike_path hd ha (bound (ha.map₂ hd (· + ·)) hx) ac⟩
  · intro a d x y ha hd pd hx hy conn
    have raw : B a (y - x) := by
      simpa [sub_eq_add_neg] using add ha hy (smul ha (Std.const (-1 : ℝ)).level_bound hx)
    refine sharp ha (ha.map₂ hd (· + ·)) raw (Scaled.mk ?_)
    intro _ i h ht
    let := ht.ok.fact
    obtain ⟨z, p, m, e⟩ := conn _ ht
    have r := (p i h ht (Zone.refl ht.ok _)).sharpen ha
      (fun t l => (bound ha (m t l)).now i h ht)
    refine (Budget.Bound.of_ev_eq ?_).trans (r.lip (u := hc (τ i) ^ d)
      (Std.const (0 : ℝ)).level_bound hd pd (by simpa using (ht.same_rpow hd).1.mono level_le_sub))
    filter_upwards [e] with j e
    rw [e.1, e.2, map_sub, Pi.sub_apply]

/-- Sampled arrays. `S` selects the samples; `τ` assigns each a time;
`π` is an internal linear map reading all the samples off a value.
`Adm` might e.g. encode smoothness conditions. It must be possible to
rescale an admissible value by a negative power of the clock scale, on
selected samples with late time. No conditions on what this does at
other samples, except that the result must be admissible. -/
theorem sound_array (τ : Hy (I → ℝ)) (π : Hy (E →ₗ[ℝ] I → F))
    {Adm : Hy E → Prop} (hs : SomeTest S) (hadm : AllTests Adm)
    (zero : Adm 0)
    (add : ∀ {x y : Hy E}, Adm x → Adm y → Adm (x + y))
    (smul : ∀ {t : Hy ℝ} {x : Hy E}, Lim t → Adm x → Adm (t • x))
    (scale : ∀ {d : Hy ℝ} {x : Hy E}, Std YY d → Ev (0 < d) → Adm x →
      ∃ y : Hy E, Adm y ∧ Rescaled S τ π (-d) x y) :
    Sound (fun a x => Adm x ∧ Bound S τ π a x) (Path S τ π) := by
  refine sound hs.locality ((hadm.comp Prod.snd).and (bound_allTests _ _ _ hs))
    (fun _ => ⟨zero, .zero⟩)
    (fun _ hx hy => ⟨add hx.1 hy.1, hx.2.add hy.2⟩)
    (fun _ ht hx => ⟨smul ht hx.1, hx.2.smul ht⟩)
    (fun _ hx => hx.2) (fun _ _ hx g => ⟨hx.1, g⟩) ?_
  intro a d x _ hd pd hx
  obtain ⟨y, hy, sc⟩ := scale hd pd hx.1
  exact ⟨y, ⟨hy, sc.bound hd hx.2⟩, sc⟩

end Samples

/-! ## Chambers -/

section Chamber
variable [Clock] [ClockOK]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [ClockOK] in
private lemma ch_iff (p a : Hy ℝ) (f : Hy (V 4 → E)) :
    Ch p a f ↔ Ev (ContDiff ℝ ∞ f) ∧
      Scaled (∀ x : Hy (V 4), Inner x → ∀ j : Hy ℕ, Std YY j →
        Alive (x 0) → ‖iteratedFDeriv ℝ j f x‖ ≲[sub] hh ^ (a - j * p)) := by
  refine ⟨fun h => ⟨h.cd, .mk fun x i j s ac => ?_⟩, fun ⟨cd, h⟩ => Ch.mk cd ?_⟩
  · exact (h.typed ⟨ac, i⟩ j s).iter (.of_forall le_rfl)
  · exact fun x hx _ hk =>
      ⟨cd.mono (fun g => g.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        fun j hj => h.now x hx.inner j (hk.of_le hj) hx.alive⟩

lemma ch_allTests :
    AllTests (fun z : Hy (ℝ × ℝ × (V 4 → E)) => Ch z.1 z.2.1 z.2.2) := by
  simp only [ch_iff]
  apply AllTests.and
  · exact AllTests.ev (fun z : ℝ × ℝ × (V 4 → E) => ContDiff ℝ ∞ z.2.2)
  unfold Scaled
  apply AllTests.forall_hy
  apply AllTests.forall_hy
  apply (SomeTest.inner.comp Prod.snd).imp
  apply AllTests.forall_hy
  apply (SomeTest.std_nat.comp Prod.snd).imp
  exact AllTests.cost (X := (((ℝ × ℝ × (V 4 → E)) × ℝ) × V 4) × ℕ)
    (fun z => z.1.2 0) (fun z => z.1.1.2)
    (fun z => z.1.1.1.2.1 - z.2 * z.1.1.1.1)
    (fun z => ‖iteratedFDeriv ℝ z.2 z.1.1.1.2.2 z.1.2‖)

theorem Ch.sound {p : Hy ℝ} (hp : Ev (0 ≤ p)) :
    Sound (Ch (F := E) p) ChPath := by
  let τ : Hy (V 4 → ℝ) := fun x => x 0
  let π : Hy ((V 4 → E) →ₗ[ℝ] V 4 → E) := LinearMap.id
  let P : [Scale] → Hy ℝ → Hy (ℝ → V 4 → E) → Prop := ChPath
  let Q : [Scale] → Hy ℝ → Hy (ℝ → V 4 → E) → Prop := Samples.Path Inner τ π
  have eq : @P = @Q := by
    funext S c z
    exact propext ⟨fun h x i a => h x ⟨a, i⟩, fun h x g => h x g.2 g.1⟩
  change Sound _ P
  rw [eq]
  refine Samples.sound SomeTest.inner.locality
    (ch_allTests.comp (fun z => (p, z))) (fun _ => .zero)
    (fun _ => Ch.add) (fun _ ht h => h.const_smul ht)
    (fun _ h => Scaled.mk (fun _ i a => h.val ⟨a, i⟩))
    (fun ha hb h g => h.sharpen ha hb hp (fun x k => g.now x k.2 k.1)) ?_
  intro a d x _ hd _ hx
  have f := ((ch_hc_pow (hd.map (-·))).mono_p hp).smul hx
  refine ⟨_, f.mono_cost (.of_forall (by intro; simp)), fun _ _ _ => .of_forall rfl⟩

omit [ClockOK] in
/-- Automatic causality. `path` can use extra constraints on fields:
it is only needed on paths taking on just the two values
(let these constraints respect internal equality as usual). -/
theorem ChPath.causal [Scale] [Fact Scale.Ok] [NormedAddCommGroup F]
    {p a c : Hy ℝ} (ha : Std YY a) {f g : Hy (V 4 → E)} (hg : Ch p a g)
    (op : Hy ((V 4 → E) → F))
    (path : ∀ z : Hy (ℝ → V 4 → E),
      (∀ t : Hy ℝ, Lim t → Ev (f = z t) ∨ Ev (g = z t)) →
      ChPath c z → Regular (fun t => op (z t)))
    (diff : ∀ x : Hy (V 4), InCh x → Zone c (x 0) → ‖f x - g x‖ ≺[powb] 1) :
    ‖op f - op g‖ ≺[powb] 1 := by
  let z : Hy (ℝ → V 4 → E) := fun t => if t = 0 then f else g
  have val (t : Hy ℝ) : Ev (f = z t) ∨ Ev (g = z t) := by
    by_cases e : Ev (t = 0)
    · exact Or.inl (e.mono fun e => (ite_eq_left e).symm)
    · exact Or.inr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)
  have pg : ChPath c (fun _ => g) := .const ha hg
  have pz : ChPath c z := by
    apply pg.close
    intro x hx zn t _
    rcases val t with e | e
    · have k : Ev (‖f x - g x‖ = ‖z t x - g x‖) :=
        e.mono fun he => congrArg (fun h : V 4 → E => ‖h x - g x‖) he
      ugrow [k, diff x hx zn]
    · have k : Ev (‖z t x - g x‖ = 0) := by
        filter_upwards [e] with i e
        rw [e, sub_self, norm_zero]
      ugrow [k]
  have h := (path z (fun t _ => val t) pz).puncture
    (path (fun _ => g) (fun _ _ => Or.inr (.of_forall rfl)) pg)
    (Std.const (0 : ℝ)).level_bound
  simp only [z, ite_true] at h
  apply h
  intro t _ ne
  have e : Ev (‖op (if t = 0 then f else g) - op g‖ = 0) := by
    filter_upwards [ne] with i ne
    rw [ite_eq_right ne, sub_self, norm_zero]
  ugrow [e]

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
