module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysAngular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Angular estimates on slices

We need borderline cubic control where just one slot has angular width. In a
patch of scale `R` away from marks we use angular derivatives (`turn`, denoted
Y below). The basic inequalities on S³ are `TurnEst`. Here we price scalar
pieces for use at the inactive edge.

Informally an ordinary piece has L² ≤ 1. It can additionally have:

* **payment** (a full spatial derivative, at cost `p ≥ 1/R`),
* **regularity** (two angular derivatives, at cost `T ≥ 1`), or both.

Pieces after localization or cancellation may be cheaper than ordinary.
Key application: pair a paying factor with any other, one of them regular.
Then the L² product costs ≤ √p/R (times powers of T), and is even cheaper
if either piece is cheap. When the paying factor is itself regular, this
uses a *pointwise* bound with the same scaling. For this we control
envelopes for Y² with one full derivative (so e.g. a multiplier with
two bounded angular derivatives and separately a Lipschitz bound is
admissible: we don't charge a third derivative).

We also give the ball bound for use in local RMS estimates of regular slots.

Navigation:

* `Piece`: spatial slice of a localized unit piece.
  `Piece.ball` is the ball bound, `Piece.pair` the product bound.
  `Blanket` provides enough mixed derivative control to get the pointwise
  estimate even with decorations (`Coat`s).
* `Tone`: raw input before localization. If regular, we ask for bounds on
  words of cone generators Z to all orders, but allowing a large fixed loss.
* `Ink`: local coefficient, with bounds on specified derivatives.
  Localization with a cutoff of class `Pigment` gives a `Spot`; for the regular
  case we show how turns and momentum operators act on a whole class `Paint`.
* `Tone.piece4`: localized pieces satisfy the slice estimates,
  recovering the large loss by log-convexity on each spatial slice.
  The spacetime pair bound including discount is `Piece4.pair`.
* `Spot.der_echo`: also recovery for cone generators, by spacetime
  log-convexity.

Compare the cubic reasoning in ADS Xray on exterior patches at large
frequency times radius. Here we need only angular/spatial derivatives to
obtain the key Sobolev and product bounds, leaving a separate stripe
argument for the null gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Ultra.Grow

section

open Filter MeasureTheory
open Ultra Gauge Leak.Rays
open scoped ContDiff

lemma summing {X E ι : Type*} [AddCommMonoid E] {P : Hy (X → E) → Prop}
    {s : Finset ι} {g : Hy (ι → X → E)}
    (zero : P 0) (add : ∀ {u v : Hy (X → E)}, P u → P v → P (fun x => u x + v x))
    (h : ∀ i ∈ s, P (g i)) :
    P (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma two : 2 ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))

abbrev Slice := Hy (S3 → ℂ)
abbrev Mass (b : Budget) (f : Slice) (s : Hy ℝ) :=
  f ≲g[b, L2 area3] s

def Grad (b : Budget) (f : Slice) (s : Hy ℝ) :=
  ∀ j : Fin 3, Mass b (Qderiv j f) s

structure Soft (b : Budget) (T p : Hy ℝ) (pay : Prop) (g : Slice) : Prop where
  cm : Ev (Cm S3 1 g)
  mass : Mass b g T
  grad : pay → Grad b g (T * p)

/-- A finite envelope. -/
def Blanket (b : Budget) (T p : Hy ℝ) (pay : Prop) (f : Slice) :=
  ∃ (ι : Type) (_ : Fintype ι) (g : Hy (ι → S3 → ℂ)),
    (∀ k, Soft b T p pay (g k)) ∧ Ev (∀ y, ‖f y‖ ≤ ∑ k, ‖g k y‖)

variable {b : Budget} {T p : Hy ℝ} {pay : Prop} {f g : Slice}

lemma Soft.blanket (h : Soft b T p pay f) : Blanket b T p pay f :=
  ⟨Unit, inferInstance, fun _ => f, fun _ => h, .of_forall (by simp)⟩

namespace Blanket

lemma mass (h : Blanket b T p pay f) : Mass b f T := by
  obtain ⟨ι, _, g, hg, h⟩ := h
  refine (GBound.lsum (T := Finset.univ) fun k _ => (hg k).mass.lnorm).lle ?_
  exact h.mono fun h y => (h y).trans (le_abs_self _)

lemma smaller (h : Blanket b T p pay f) (e : Ev (∀ x, ‖g x‖ ≤ ‖f x‖)) :
    Blanket b T p pay g :=
  let ⟨_, _, _, hk, h⟩ := h
  ⟨_, inferInstance, _, hk, (e.and h).mono fun z x => (z.1 x).trans (z.2 x)⟩

lemma zero : Blanket b T p pay 0 :=
  ⟨Empty, inferInstance, 0, fun k => k.elim, .of_forall (by simp)⟩

lemma congr (h : Blanket b T p pay f) (e : Ev (f = g)) : Blanket b T p pay g :=
  h.smaller (e.mono fun e => by rw [e]; exact fun _ => le_rfl)

lemma add (h : Blanket b T p pay f) (k : Blanket b T p pay g) :
    Blanket b T p pay (fun x => f x + g x) := by
  obtain ⟨ι, _, u, hu, h⟩ := h
  obtain ⟨κ, _, v, hv, k⟩ := k
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u v, ?_, ?_⟩
  · rintro (i|i)
    exact hu _
    exact hv _
  filter_upwards [h, k] with _ h k y
  rw [Fintype.sum_sum_type]
  exact (norm_add_le _ _).trans (add_le_add (h y) (k y))

lemma sum {ι : Type*} {s : Finset ι} {g : Hy (ι → S3 → ℂ)}
    (h : ∀ i ∈ s, Blanket b T p pay (g i)) :
    Blanket b T p pay (fun y => ∑ i ∈ s, g i y) := by
  exact summing zero add h

end Blanket

lemma Mass.scale {a : Hy ℝ} (ha : a ≲[b] 1) (h : Mass b f T) :
    Mass b (a • f) T := by simpa only [one_mul] using L_ev.smul ha h

lemma Soft.scale {a : Hy ℝ} (ha : a ≲[b] 1) (h : Soft b T p pay f) :
    Soft b T p pay (a • f) where
  cm := h.cm.mono fun h => (show Cm S3 1 (fun _ => a) from cm_const).smul h
  mass := h.mass.scale ha
  grad d j := ((h.grad d j).scale ha).congr (h.cm.mono fun h =>
    funext fun x => (frD_const_smul (x := x) S3.frame h.cmAt a j).symm)

lemma Blanket.mul {χ : Slice} (k : ∀ x : Hy S3, ‖χ x‖ ≲[b] 1)
    (h : Blanket b T p pay f) : Blanket b T p pay (fun x => χ x * f x) := by
  obtain ⟨a, ha, ha', ak⟩ := b.uniform (fun _ => True) (fun x => ‖χ x‖) (fun _ => 1)
    fun x _ => k x
  simp only [true_implies, abs_norm, abs_one, mul_one] at ak
  obtain ⟨ι, _, g, hg, h⟩ := h
  refine ⟨ι, inferInstance, fun i => a • g i, fun i => (hg i).scale (b.bound_one.mpr ha), ?_⟩
  filter_upwards [ha', ak, h] with _ a0 k h y
  rw [norm_mul]
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg a0.le, ← Finset.mul_sum]
  exact mul_le_mul (k y) (h y) (norm_nonneg _) a0.le

/-! ## Product rules -/

section
variable {c : ESU} {R : ℝ} {f g : S3 → ℂ}

lemma turn_add (hf : Cm S3 1 f) (hg : Cm S3 1 g) (i : Fin 3) :
    turn c R i (fun x => f x + g x) = fun x => turn c R i f x + turn c R i g x := by
  funext
  simp only [turn, Qderiv, frD_add _ hf.cmAt hg.cmAt, smul_add, Finset.sum_add_distrib]

lemma turn_mul (hf : Cm S3 1 f) (hg : Cm S3 1 g) (i : Fin 3) :
    turn c R i (fun x => f x * g x) = fun x => turn c R i f x * g x + f x * turn c R i g x := by
  funext
  simp only [turn, Qderiv, frD_mul _ hf.cmAt hg.cmAt, smul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

lemma turn_cm [Angular] {m n : WithTop ℕ∞} (hf : Cm S3 n f)
    (i : Fin 3) (hm : m + 1 ≤ n) (hinf : m ≤ ∞) :
    Cm S3 m (turn c R i f) := by
  exact Cm.sum fun j _ => (((Angular.cm c R i).apply j).of_le hinf).smul
    (hf.frD S3.isDFrame j hm)

end

variable {c : Hy ESU} {R : Hy ℝ} {reg : Prop}

/-- A unit piece for a spatial slice. -/
structure Piece (b : Budget) (c : Hy ESU) (R T p : Hy ℝ) (pay reg : Prop)
    (f : Slice) : Prop where
  cm : Ev (Cm S3 2 f)
  sub : Ev (∀ y, f y ≠ 0 → dist y c.2 ≤ 0.001 * R)
  mass : Mass b f 1
  grad : pay → Grad b f p
  plain : reg → Blanket b T p pay f
  once : reg → ∀ i, Blanket b T p pay (turn c R i f)
  twice : reg → ∀ i j, Blanket b T p pay (turn c R i (turn c R j f))

/-- Admissible multiplier. -/
structure Coat (b : Budget) (c : Hy ESU) (R p : Hy ℝ) (χ : Slice) : Prop where
  cm : Ev (Cm S3 2 χ)
  val (y : Hy S3) : ‖χ y‖ ≲[b] 1
  q (j : Fin 3) (y : Hy S3) : ‖Qderiv j χ y‖ ≲[b] p
  once (i : Fin 3) (y : Hy S3) : ‖turn c R i χ y‖ ≲[b] 1
  twice (i j : Fin 3) (y : Hy S3) : ‖turn c R i (turn c R j χ) y‖ ≲[b] 1

lemma Mass.mul_left (k : ∀ y : Hy S3, ‖g y‖ ≲[b] 1) (h : Mass b f T) :
    Mass b (fun y => g y * f y) T :=
  h.ldom fun y => by simp only [norm_mul]; exact (k y).mul_left .rfl

lemma Mass.mul_right (k : ∀ y : Hy S3, ‖g y‖ ≲[b] p) (h : Mass b f 1) :
    Mass b (fun y => g y * f y) p := by
  simpa only [mul_one] using h.lscale (g := fun y => g y * f y) (s := p)
    (fun y => by simp only [norm_mul]; exact (k y).mul .rfl)

private lemma lower {f : S3 → ℂ} (h : Cm S3 2 f) : Cm S3 1 f := h.of_le one_le_two

private lemma lower' [Angular] {f : S3 → ℂ} {c : ESU} {R : ℝ}
    (h : Cm S3 2 f) {i : Fin 3} : Cm S3 1 (turn c R i f) :=
  turn_cm h i le_rfl (by simp)

namespace Piece

lemma add [Angular] (h : Piece b c R T p pay reg f) (k : Piece b c R T p pay reg g) :
    Piece b c R T p pay reg (fun x => f x + g x) where
  cm := (h.cm.and k.cm).mono fun w => w.1.add w.2
  sub := (h.sub.and k.sub).mono fun w y => by
    contrapose!; intro e
    rw [not_ne_iff.mp (mt (w.1 y) (not_le_of_gt e)), not_ne_iff.mp (mt (w.2 y) (not_le_of_gt e)), zero_add]
  mass := h.mass.ladd k.mass
  grad d j := ((h.grad d j).ladd (k.grad d j)).congr
    ((h.cm.and k.cm).mono fun w =>
      funext fun _ => (frD_add _ (lower w.1).cmAt (lower w.2).cmAt _).symm)
  plain r := (h.plain r).add (k.plain r)
  once r i := ((h.once r i).add (k.once r i)).congr
    ((h.cm.and k.cm).mono fun w => (turn_add (lower w.1) (lower w.2) i).symm)
  twice r i j := ((h.twice r i j).add (k.twice r i j)).congr
    ((h.cm.and k.cm).mono fun w => by
      rw [turn_add (lower w.1) (lower w.2), turn_add (lower' w.1) (lower' w.2)])

lemma coat [Angular] (h : Piece b c R T p pay reg f) {χ : Slice} (k : Coat b c R p χ) :
    Piece b c R T p pay reg (fun x => χ x * f x) where
  cm := (k.cm.and h.cm).mono fun w => w.1.mul w.2
  sub := h.sub.mono fun w y e => w y (right_ne_zero_of_mul e)
  mass := h.mass.mul_left k.val
  grad d j := ((h.mass.mul_right (k.q j)).ladd ((h.grad d j).mul_left k.val)).congr
    ((k.cm.and h.cm).mono fun w =>
      funext fun _ => (frD_mul _ (lower w.1).cmAt (lower w.2).cmAt _).symm)
  plain r := (h.plain r).mul k.val
  once r i := (((h.plain r).mul (k.once i)).add ((h.once r i).mul k.val)).congr
    ((k.cm.and h.cm).mono fun w => (turn_mul (lower w.1) (lower w.2) i).symm)
  twice r i j := by
    apply ((((h.plain r).mul (k.twice i j)).add
      ((h.once r i).mul (k.once j))).add
      (((h.once r j).mul (k.once i)).add ((h.twice r i j).mul k.val))).congr
    filter_upwards [k.cm, h.cm] with _ a b
    rw [turn_mul (lower a) (lower b)]
    rw [turn_add ((lower' a).mul (lower b)) ((lower a).mul (lower' b)),
      turn_mul (lower' a) (lower b), turn_mul (lower a) (lower' b)]

lemma congr (h : Piece b c R T p pay reg f) (e : Ev (f = g)) :
    Piece b c R T p pay reg g where
  cm := (h.cm.and e).mono fun w => w.2 ▸ w.1
  sub := (h.sub.and e).mono fun w => w.2 ▸ w.1
  mass := h.mass.congr e
  grad d j := (h.grad d j).congr (e.mono fun e => congrArg (Qderiv j) e)
  plain r := (h.plain r).congr e
  once r i := (h.once r i).congr (e.mono fun e => by rw [e])
  twice r i j := (h.twice r i j).congr (e.mono fun e => by rw [e])

private lemma turn_zero (c : ESU) (R : ℝ) (i : Fin 3) :
    turn c R i (0 : S3 → ℂ) = 0 := by funext; simp [turn, Qderiv, frD_zero]

lemma zero : Piece b c R T p pay reg 0 where
  cm := .of_forall cm_const
  sub := .of_forall (by simp)
  mass := .lzero
  grad _ _ := GBound.lzero.congr (.of_forall (frD_zero _ _).symm)
  plain _ := .zero
  once _ _ := Blanket.zero.congr (.of_forall (turn_zero ..).symm)
  twice _ _ _ := Blanket.zero.congr (.of_forall (by intro; rw [turn_zero, turn_zero]))

lemma sum [Angular] {ι : Type*} {s : Finset ι} {g : Hy (ι → S3 → ℂ)}
    (h : ∀ i ∈ s, Piece b c R T p pay reg (g i)) :
    Piece b c R T p pay reg (fun y => ∑ i ∈ s, g i y) := by
  exact summing zero add h

end Piece

abbrev size (f : S3 → ℂ) := lpNorm f 2 area3

lemma size_le {f : S3 → ℂ} {a : ℝ} (h : L2 area3 f a) : size f ≤ a := by
  unfold size
  by_cases m : MemLp f 2 area3
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) m.aestronglyMeasurable]
    simpa [Real.sqrt_eq_rpow] using Real.sqrt_le_iff.mpr ⟨h.lnonneg, h.lintegral_sq⟩
  · rw [lpNorm_of_not_memLp m]
    exact h.lnonneg

lemma Mass.bound (h : Mass b f T) : size f ≲[b] T :=
  let ⟨_, k, l⟩ := h
  (Budget.Bound.of_le (.of_forall lpNorm_nonneg) (k.mono size_le)).trans l

lemma size_sq {f : S3 → ℂ} (hf : Continuous f) :
    size f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂area3 := by
  rw [size, lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.aestronglyMeasurable]
  simpa [Real.sqrt_eq_rpow] using
    Real.sq_sqrt (integral_nonneg (μ := area3) (fun x => sq_nonneg ‖f x‖))

lemma integ {E : Type} [NormedAddCommGroup E] {f : S3 → E}
    (hf : Continuous f) : Integrable f area3 :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma size_ball {f : S3 → ℂ} (hf : Continuous f) : L2 area3 f (size f) :=
  (ball.lof_integrable_sq (integ (hf.norm.pow 2))).lmono
    (Real.sqrt_le_iff.mpr ⟨lpNorm_nonneg, (size_sq hf).ge⟩)

lemma Mass.self (hf : Ev (Continuous f)) : Mass b f (size f) :=
  GBound.of_ball (hf.mono size_ball)

lemma sum_cost {ι : Type*} [Fintype ι] {f : Hy (ι → ℝ)}
    (h : ∀ i, f i ≲[b] T) : (∑ i, f i) ≲[b] T := by
  classical
  suffices ∀ s : Finset ι, (∑ i ∈ s, f i) ≲[b] T from this _
  intro s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma rate (h : Mass b f T) {s : Hy ℝ} (hs : T / R ≲[b] s) (g : Grad b f s) :
    level R f ≲[b] size f * s :=
  Budget.Bound.mul .rfl
    ((sum_cost fun j => (g j).bound).add ((h.bound.div_same .rfl).trans hs))

lemma rateY (h : Piece b c R T p pay reg f) (r : reg) :
    levelY c R f ≲[b] size f * T :=
  Budget.Bound.mul .rfl (sum_cost fun i => sum_cost fun j => (h.twice r i j).mass.bound)

namespace Piece
open scoped FilterAll

lemma continuous (h : Piece b c R T p pay reg f) : Ev (Continuous f) :=
  h.cm.mono Cm.continuous

lemma est [Angular] (h : Piece b c R T p pay reg f) (e : Ev (Edge c R)) :
    ∃ C : ℝ, Ev (TurnEst C c R f) :=
  let ⟨C, _, k⟩ := Angular.est
  ⟨C, filter_all _ => k c R ¡e f ¡h.cm ¡h.sub⟩

lemma ball [Angular] (h : Piece b c R T p pay reg f) (e : Ev (Edge c R)) (r : reg)
    {d : Hy ℝ} (q : Hy S3) (hd : Ev (0 < d)) :
    (∫ x in Metric.closedBall q d, ‖f x‖ ^ 2 ∂area3)
      ≲[b] (d/R)^2 * (size f * T) := by
  obtain ⟨C, k⟩ := h.est e
  exact (Budget.Bound.of_le (.of_forall (integral_nonneg fun _ => sq_nonneg _))
    (filter_all _ => (¡k).ball q d ¡hd)).trans
    ((Budget.Bound.mul_left (.const _) .rfl).mul (rateY h r))

private lemma coverAux {ι : Type} [Fintype ι] (u : ι → ℂ) (i : ι) :
    ‖u i‖ ≤ ‖∑ a, (‖u a‖ : ℂ)‖ := by
  simp only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  exact Finset.single_le_sum (f := fun a => ‖u a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- All second turns have a common envelope. -/
private lemma bundled (h : Piece b c R T p pay reg f) (r : reg) :
    ∃ (ι : Type) (_ : Fintype ι) (g : Hy (ι → S3 → ℂ)),
      (∀ k, Soft b T p pay (g k)) ∧ Ev (∀ i j x,
        ‖turn c R i (turn c R j f) x‖ ≤ ∑ k, ‖g k x‖) := by
  let u : Hy (Fin 3 × Fin 3 → S3 → ℂ) := fun a x => ‖turn c R a.1 (turn c R a.2 f) x‖
  obtain ⟨ι, F, g, hg, k⟩ := Blanket.sum (s := Finset.univ) (g := u) (fun a _ =>
    (h.twice r a.1 a.2).smaller (.of_forall (by simp [u])))
  refine ⟨ι, F, g, hg, ?_⟩
  filter_upwards [k] with _ k i j x
  exact (coverAux (ι := Fin 3 × Fin 3) (fun a => turn c R a.1 (turn c R a.2 f) x)
    (i, j)).trans (k x)

/-- Pointwise bound when a paying piece is regular.
Every gain in the L² norm contributes to a gain here. -/
lemma point [Angular] (h : Piece b c R T p pay reg f) (e : Ev (Edge c R))
    (hp : 1 / R ≲[b] p) (d : pay) (r : reg) (y : Hy S3) :
    ‖f y‖ ^ 4 ≲[b] p ^ 2 / R ^ 4 * (size f * T ^ 2) := by
  obtain ⟨C, s⟩ := h.est e
  obtain ⟨ι, _, g, hg, k⟩ := h.bundled r
  have m : Ev (∀ i, Cm S3 1 (g i)) :=
    eventually_all.mpr (fun i => (hg i).cm)
  refine (Budget.Bound.of_le (.of_forall (by intro; positivity))
    (filter_all _ => (¡s).point g ¡m ¡k y)).trans ?_
  have v := rate h.mass hp (h.grad d)
  have sc : T / R ≲[b] T*p := by ugrow [hp]
  have w : (∑ k, √(level R (g k))) ≲[b] √|T ^ 2 * p| :=
    sum_cost fun i => by
      ugrow [rate (hg i).mass sc ((hg i).grad d), (hg i).mass.bound]
  ugrow [v, w]

/-- Slice product estimate, with discount in either factor. -/
lemma pair [Angular] {q : Hy ℝ} {pay' reg' : Prop} (h : Piece b c R T p pay reg f)
    (k : Piece b c R T q pay' reg' g) (e : Ev (Edge c R))
    (hp : 1/R ≲[b] p) (d : pay) (r : reg ∨ reg') :
    size (fun x => f x * g x)^4 ≲[b]
      p^2/R^4 * (size f * size g * T^2) := by
  rcases r with r|r
  · have z := Mass.self (b := b) k.continuous
    let a : Hy ℝ := p^2/R^4 * (size f * T^2)
    have t : Mass b (fun x => f x * g x) (√(√|a|) * size g) :=
      z.lscale fun x => by
        simp only [norm_mul]
        apply Budget.Bound.mul _ .rfl
        unfold a
        ugrow [h.point e hp d r x]
    have l := t.bound
    unfold a at l
    ugrow [l, k.mass.bound]
  · obtain ⟨C, s⟩ := k.est e
    have w : size (fun x => f x * g x)^2 ≲[b] C/R^2 * levelY c R g * level R f :=
      Budget.Bound.of_le (.of_forall (sq_nonneg _)) <| by
        filter_upwards [h.cm, k.cm, s] with _ h k s
        rw [size_sq (h.mul k).continuous]
        simpa only [norm_mul, mul_pow, mul_comm] using s.pair f (lower h)
    ugrow [w, rate h.mass hp (h.grad d), rateY k r, h.mass.bound, k.mass.bound]

end Piece

/-! ## Recovering charged angular bounds from high raw widths

Often high order bounds come with an expensive but fixed power loss.
Then after a small bandwidth enlargement the whole loss can be removed:
log-convexity by skew-adjointness competes against the high-order bound
if a low order estimate would fail. -/

/-- In a tree of norms with log-convexity on each letter chain, bad nodes
would propagate (with accelerating or constant successive ratios). -/
lemma extrapolate {ι : Type*} {a k : Hy ℝ} (B : List ι → Hy ℝ)
    (lo : B [] ≲[b] a)
    (hi : ∀ᶠ n in atTop, ∀ w : List ι, w.length = n → B w ≲[b] a*k^n)
    (conv : ∀ i w, (B (i :: w))^2 ≲[b] B w * B (i :: i :: w))
    (v : List ι) : B v ≲[b] a*k^v.length := by
  induction v with
  | nil => simpa using lo
  | cons i v ih =>
    by_contra bad
    change a*k^(i :: v).length ≺[b] B (i :: v) at bad
    have fast (m : ℕ) : ∃ w : List ι, w.length = m + v.length ∧
        a*k^(w.length+1) ≺[b] B (i :: w) ∧ B w*k ≺[b] B (i :: w) := by
      induction m with
      | zero =>
        refine ⟨v, by simp, bad, ?_⟩
        simp only [List.length_cons, pow_succ, ← mul_assoc] at bad
        exact (ih.mul .rfl).trans_strict bad
      | succ m ih =>
        obtain ⟨w, l, bad', fast⟩ := ih
        have nxt : B (i::w) * k ≺[b] B (i::i::w) := by ugrow [fast, conv i w]
        refine ⟨_, Nat.succ_add _ _ ▸ congrArg Nat.succ l, ?_, nxt⟩
        simp only [pow_succ, ← mul_assoc, List.length_cons] at bad' ⊢
        exact (bad'.bound.mul .rfl).trans_strict nxt
    obtain ⟨n, hi⟩ := eventually_atTop.mp hi
    obtain ⟨w, l, bad', _⟩ := fast n
    exact bad' (hi (w.length+1) (by omega) _ rfl)

/-- Iterate from the right. -/
def roll (c : ESU) (R : ℝ) : List (Fin 3) → (S3 → ℂ) → S3 → ℂ
  | [] => id
  | i :: w => turn c R i ∘ roll c R w

section integration

variable {f g : S3 → ℂ} {c : ESU} {R : ℝ}

lemma roll_cm [Angular] (hf : Cm S3 ∞ f) (w : List (Fin 3)) :
    Cm S3 ∞ (roll c R w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact turn_cm ih i (by simp) le_rfl

open scoped ComplexConjugate

lemma turn_clm (hf : Cm S3 1 f) (i : Fin 3) (L : ℂ →L[ℝ] ℂ) :
    turn c R i (fun x => L (f x)) = fun x => L (turn c R i f x) := by
  funext
  simp only [turn, Qderiv, frD_clm _ hf.cmAt, map_sum, map_smul]

lemma turn_convex [Angular] (hf : Cm S3 ∞ f) (i : Fin 3) :
    size (turn c R i f)^2 ≤ size f * size (turn c R i (turn c R i f)) := by
  let g := turn c R i f
  have hg := roll_cm (c := c) (R := R) hf [i]
  change Cm S3 ∞ g at hg
  let v := turn c R i g
  have cv : Continuous v := (roll_cm hf [i, i]).continuous
  have kb : L1 area3 (fun x => conj (f x) * v x) (size f * size v) :=
    (size_ball hf.continuous).lcs (size_ball cv) (by simp)
  have hc : Cm S3 1 (fun x => conj (f x)) :=
    hf.one.postcomp Complex.conjCLE.contDiff
  have h := Angular.integral c R i _ (hc.mul hg.one)
  rw [turn_mul hc hg.one] at h
  have ht : turn c R i (fun x => conj (f x)) = fun x => conj (g x) :=
    turn_clm hf.one i Complex.conjCLE.toContinuousLinearMap
  simp only [ht, Complex.conj_mul', ← Complex.ofReal_pow] at h
  rw [integral_add, integral_complex_ofReal, ← size_sq hg.continuous] at h
  · have t := kb.lintegral
    rw [← neg_eq_of_add_eq_zero_right h] at t
    simpa using t
  · exact integ (Complex.continuous_ofReal.comp (hg.continuous.norm.pow 2))
  · exact integ (hc.continuous.mul cv)

end integration

/-- High angular estimates with a low one give estimates at all orders. -/
lemma roll_mass [Angular] (hf : Ev (Cm S3 ∞ f)) (lo : Mass b f p)
    (hi : ∀ᶠ n in atTop, ∀ w : List (Fin 3), w.length = n →
      Mass b (roll c R w f) (p * T^n))
    (v : List (Fin 3)) : Mass b (roll c R v f) (p * T^v.length) := by
  refine (Mass.self (hf.mono fun h => (roll_cm h v).continuous)).trans ?_
  exact extrapolate (fun w => size (roll c R w f)) lo.bound
    (hi.mono fun _ g w e => (g w e).bound)
    (fun i w => .of_le (.of_forall (sq_nonneg _))
      (hf.mono fun h => turn_convex (roll_cm h w) i)) v

/-! ### Commuting through the turns -/

lemma turn_smul {f : S3 → ℂ} {a : S3 → ℝ} {c : ESU} {R : ℝ}
    (ha : Cm S3 1 a) (hf : Cm S3 1 f) (i : Fin 3) :
    turn c R i (fun x => a x • f x) = fun x => turn c R i a x • f x + a x • turn c R i f x := by
  funext x
  simp only [turn, Qderiv, frD_smul _ ha.cmAt hf.cmAt, Finset.sum_smul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_add, smul_assoc, smul_comm (a x)]

lemma commute [Angular] {f : S3 → ℂ} {c : ESU} {R : ℝ} (hf : Cm S3 ∞ f) (i j : Fin 3) :
    Qderiv j (turn c R i f) = fun x => turn c R i (Qderiv j f) x + ∑ k,
      (Qderiv j (Y c R i) x k • Qderiv k f x +
       Y c R i x k • ∑ l, (-2 * eps3 j k l) • Qderiv l f x) := by
  funext x
  have hy := (Angular.cm c R i).one
  have hq k := (hf.Qderiv k).one
  unfold Qderiv turn
  rw [frD_sum _ (fun k _ => ((hy.apply k).smul (hq k)).cmAt), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frD_smul _ (hy.apply k).cmAt (hq k).cmAt, frD_apply _ hy.cmAt,
    ← Qderiv_bracket (hf.of_le two).cmAt, smul_sub]
  abel

section one

private structure First (b : Budget) (c : Hy ESU) (R T : Hy ℝ) (more : Prop)
    (f : Slice) : Prop where
  cm : Ev (Cm S3 1 f)
  mass : Mass b f T
  more : more → ∀ i, Mass b (turn c R i f) T

variable {more : Prop}

private lemma First.congr (h : First b c R T more f) (e : Ev (f = g)) :
    First b c R T more g where
  cm := (h.cm.and e).mono fun w => w.2 ▸ w.1
  mass := h.mass.congr e
  more m i := (h.more m i).congr (e.mono fun e => congrArg _ e)

private lemma First.add (h : First b c R T more f) (k : First b c R T more g) :
    First b c R T more (fun x => f x + g x) where
  cm := (h.cm.and k.cm).mono fun w => w.1.add w.2
  mass := h.mass.ladd k.mass
  more m i := ((h.more m i).ladd (k.more m i)).congr
    ((h.cm.and k.cm).mono fun w => (turn_add w.1 w.2 i).symm)

private lemma First.zero : First b c R T more 0 where
  cm := .of_forall cm_const
  mass := .lzero
  more _ i := GBound.lzero.congr (.of_forall (Piece.turn_zero _ _ i).symm)

lemma Mass.rmul_left {a : Hy (S3 → ℝ)} (k : ∀ y : Hy S3, a y ≲[b] 1)
    (h : Mass b f T) : Mass b (fun y => a y • f y) T :=
  h.ldom fun y => by simp only [norm_smul, Real.norm_eq_abs]; exact (k y).abs.mul_left .rfl

private lemma First.smul {a : Hy (S3 → ℝ)} (ha : Ev (Cm S3 1 a))
    (k : ∀ y : Hy S3, a y ≲[b] 1) (l : ∀ i, ∀ y : Hy S3, turn c R i a y ≲[b] 1)
    (h : First b c R T more f) :
    First b c R T more (fun y => a y • f y) where
  cm := (ha.and h.cm).mono fun w => w.1.smul w.2
  mass := h.mass.rmul_left k
  more m i := ((h.mass.rmul_left (l i)).ladd ((h.more m i).rmul_left k)).congr
    ((ha.and h.cm).mono fun w => (turn_smul w.1 w.2 i).symm)

private lemma First.const_smul (h : First b c R T more f) (a : ℝ) :
    First b c R T more (fun y => a • f y) :=
  h.smul (.of_forall cm_const) (fun _ => .const a) (fun _ _ => by
    simp [turn, Qderiv, frD_const]; exact .zero)

variable [Angular]

lemma cheapY (e : Ev (Edge c R)) (w : List (Fin 3)) (i j : Fin 3) (y : Hy S3) :
    Qderivs w (Y c R i) y j ≲[b] 1 :=
  let ⟨_, k⟩ := Angular.cost w
  b.of_bound (.of_at _ (e.mono fun e => by
    simpa using (norm_le_pi_norm _ j).trans (k _ _ e i y).1))

private lemma First.timesY (h : First b c R T more f)
    (e : Ev (Edge c R)) (w : List (Fin 3)) (i j : Fin 3) :
    First b c R T more (fun x => Qderivs w (Y c R i) x j • f x) := by
  have cm : Ev (Cm S3 1 (Qderivs w (Y c R i))) :=
    .of_forall ((Angular.cm c R i).Qderivs w).one
  refine h.smul (cm.mono fun g => g.apply j) (cheapY e w i j) ?_
  intro k y
  apply sum_cost
  intro l
  simp only [smul_eq_mul]
  refine (cheapY e [] k l y).mul_left ?_
  exact (Budget.Bound.of_ev_eq (cm.mono fun g => frD_apply _ g.cmAt j l)).trans
    (cheapY e (l::w) i j y)

private lemma joint (e : Ev (Edge c R)) (hf : Ev (Cm S3 ∞ f)) (i : Fin 3)
    (h : ∀ j, First b c R T more (Qderiv j f))
    (t : ∀ j, First b c R T more (turn c R i (Qderiv j f))) (j : Fin 3) :
    First b c R T more (Qderiv j (turn c R i f)) := by
  refine First.congr ?_ (hf.mono fun hf => (commute hf i j).symm)
  exact (t j).add (summing First.zero First.add fun k _ =>
    ((h k).timesY e [j] i k).add
    ((summing First.zero First.add fun l _ => (h l).const_smul _).timesY e [] i k))

lemma roll_grad (e : Ev (Edge c R)) (hf : Ev (Cm S3 ∞ f))
    (h : ∀ j w, w.length ≤ 2 → Mass b (roll c R w (Qderiv j f)) T)
    (w : List (Fin 3)) (hw : w.length ≤ 2) : Grad b (roll c R w f) T := by
  have aux (j : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 1) :
      First b c R T True (roll c R w (Qderiv j f)) :=
    ⟨hf.mono fun hf => (roll_cm (hf.Qderiv j) w).one,
      h j w (hw.trans (by decide)), fun _ i => h j (i::w) (Nat.succ_le_succ hw)⟩
  have x i := joint e hf i (fun j => aux j [] (by decide)) (fun j => aux j [i] le_rfl)
  intro k
  match w with
  | [] => exact h k [] hw
  | [i] => exact (x i k).mass
  | [i, j] =>
    have m : Ev (Cm S3 ∞ (turn c R j f)) := hf.mono fun g => roll_cm g [j]
    have n k : Ev (Cm S3 1 (turn c R i (Qderiv k (turn c R j f)))) :=
      m.mono fun g => (roll_cm (g.Qderiv k) [i]).one
    exact (joint (more := False) e m i
      (fun k => ⟨(x j k).cm, (x j k).mass, False.elim⟩)
      (fun k => ⟨n k, (x j k).more trivial i, False.elim⟩) k).mass
  | _::_::_::_ => simp at hw

end one

def High (b : Budget) (c : Hy ESU) (R K a : Hy ℝ) (f : Slice) : Prop :=
  ∀ᶠ n in atTop, ∀ w : List (Fin 3), w.length = n → Mass b (roll c R w f) (a * K^n)

variable [Angular] {K : Hy ℝ}

lemma High.low (h : High b c R K p f) (hf : Ev (Cm S3 ∞ f)) (lo : Mass b f p)
    (hk : 1 ≲[b] K) (w : List (Fin 3)) (hw : w.length ≤ 2) :
    Mass b (roll c R w f) (K^2 * p) := by
  refine (roll_mass hf lo h w).trans ?_
  rw [show 2 = w.length + (2-w.length) by omega]
  have g := hk.pow (2-w.length)
  simp only [one_pow] at g
  simp only [pow_add]
  exact (Budget.Bound.mul .rfl <| by
    simpa only [mul_one] using (Budget.Bound.refl (K^w.length)).mul g).trans
      (.of_ev_eq (.of_forall (mul_comm ..)))

/-- Raw high widths give a piece, which can subsequently be combined and
masked (`Piece.add`, `Piece.coat`). -/
lemma piece (e : Ev (Edge c R)) (hk : 1 ≲[b] K) (hf : Ev (Cm S3 ∞ f))
    (sub : Ev (∀ y, f y ≠ 0 → dist y c.2 ≤ 0.001 * R))
    (lo : Mass b f 1) (grad : pay → Grad b f p)
    (hi : reg → High b c R K 1 f)
    (dhi : reg → pay → ∀ j, High b c R K p (Qderiv j f)) :
    Piece b c R (K^2) p pay reg f := by
  have aux (r : reg) (w : List (Fin 3)) (hw : w.length ≤ 2) :
      Blanket b (K^2) p pay (roll c R w f) :=
    Soft.blanket ⟨hf.mono fun hf => (roll_cm hf w).one,
      by simpa only [mul_one] using (hi r).low hf lo hk w hw,
      fun d => roll_grad e hf (fun j => (dhi r d j).low (hf.mono (·.Qderiv j)) (grad d j) hk) w hw⟩
  exact ⟨hf.mono (·.of_le two), sub, lo, grad, fun r => aux r [] (by decide),
    fun r i => aux r [i] (by simp), fun r i j => aux r [i, j] le_rfl⟩

end

section
open ADS.Extensions

open _root_.Filter Topology Ultra Gauge RM Leak Leak.Rays
open scoped ContDiff

/-! ## Patch localization

On the patch, each turn is a linear combination of cone generators `Z`.
We turn high Z-bounds into high bounds for the localized function, both
with turns and with Z. For the latter we use momenta (so integration by
parts is straightforward). -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local smoothness with bounds on E derivatives at scale R. -/
structure Ink (b : Budget) (R : Hy ℝ) (n : ℕ∞ω) (a : Hy ℝ)
    (f : Hy (ESU → E)) (x : Hy ESU) : Prop where
  cm : Ev (CmAt ESU n f x)
  cost (w : List (Fin 4)) : w.length ≤ n → ‖Ederivs w f x‖ ≲[b] a / R^w.length

variable {b : Budget} {R a d : Hy ℝ} {n m : ℕ∞ω} {x : Hy ESU}

namespace Ink

variable {f g : Hy (ESU → E)}

lemma lesser (hf : Ink b R n a f x) (h : m ≤ n) : Ink b R m a f x :=
  ⟨hf.cm.mono (·.of_le h), fun w l => hf.cost w (l.trans h)⟩

lemma trans (hf : Ink b R n a f x) (h : a ≲[b] d) : Ink b R n d f x :=
  ⟨hf.cm, fun w l => (hf.cost w l).trans (h.div_same .rfl)⟩

lemma val (hf : Ink b R n a f x) : ‖f x‖ ≲[b] a := by
  simpa using hf.cost [] (by simp)

lemma deriv (hf : Ink b R n a f x) (j : Fin 4) (h : m + 1 ≤ n) :
    Ink b R m (a/R) (Ederiv j f) x where
  cm := hf.cm.mono (·.frD ESU.isDFrame j h)
  cost w l := by
    simpa only [List.length_append, List.length_singleton, pow_succ', div_div,
      Ederivs, frDs_snoc] using hf.cost (w ++ [j])
      (by simpa using (add_le_add_left l 1).trans h)

lemma congr (hf : Ink b R n a f x) (e : Ev (g =ᶠ[𝓝 x] f)) : Ink b R n a g x where
  cm := (hf.cm.and e).mono fun h => h.1.congr_of_eventuallyEq h.2
  cost w l := (Budget.Bound.norm_ev_eq (e.mono fun h => frDs_congr _ _ h)).trans (hf.cost w l)

lemma const {z : Hy E} (h : ‖z‖ ≲[b] a) : Ink b R n a (fun _ => z) x where
  cm := .of_forall cmAt_const
  cost w _ := by
    by_cases hw : w = []
    · subst w; simpa
    simp only [Ederivs, frDs_const _ hw]
    exact .norm_zero_bound

lemma zero : Ink b R n a (0 : Hy (ESU → E)) x := const .norm_zero_bound

lemma add (hf : Ink b R n a f x) (hg : Ink b R n a g x) :
    Ink b R n a (fun y => f y + g y) x where
  cm := (hf.cm.and hg.cm).mono fun h => h.1.add h.2
  cost w l := (Budget.Bound.norm_ev_eq ((hf.cm.and hg.cm).mono fun h =>
    ESU.isDFrame.frDs_add w (h.1.of_le l) (h.2.of_le l))).trans
    ((hf.cost w l).norm_add (hg.cost w l))

lemma clm (hf : Ink b R n a f x) (L : E →L[ℝ] F) :
    Ink b R n a (fun y => L (f y)) x where
  cm := hf.cm.mono (·.postcomp L.contDiff.contDiffAt)
  cost w l := (Budget.Bound.norm_ev_eq (hf.cm.mono fun h =>
    ESU.isDFrame.frDs_clm w (h.of_le l) L)).trans <|
    .norm_of_le (.of_forall (L.le_opNorm _)) (Budget.Bound.mul_left (.const _) (hf.cost w l))
lemma bilin (hf : Ink b R n a f x) {g : Hy (ESU → F)} (hg : Ink b R n d g x)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Ink b R n (a*d) (fun y => L (f y) (g y)) x where
  cm := (hf.cm.and hg.cm).mono fun h => h.1.bilin h.2 L
  cost w l := by
    refine (Budget.Bound.norm_ev_eq ((hf.cm.and hg.cm).mono fun h =>
      ESU.isDFrame.frDs_bilin w (h.1.of_le l) (h.2.of_le l) L)).trans
      (.norm_of_le (.of_forall (norm_sum_le ..)) (sum_cost fun s =>
        .norm_of_le (.of_forall (L.le_opNorm₂ ..)) ?_))
    have x := hf.cost s.left ((Nat.cast_le.mpr s.left_sub.length_le).trans l)
    have y := hg.cost s.right ((Nat.cast_le.mpr s.right_sub.length_le).trans l)
    simpa only [div_mul_div_comm, ← pow_add, s.length_add] using
      (Budget.Bound.mul_left (.const ‖L‖) x).mul y

lemma mul {f g : Hy (ESU → ℂ)} (hf : Ink b R n a f x) (hg : Ink b R n d g x) :
    Ink b R n (a*d) (fun y => f y * g y) x :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ ℂ)

end Ink

abbrev Signal := Hy (ESU → ℂ)

variable [Request] [Design] [Scene] {c : Hy ESU} {s t : Signal}

abbrev Near (c : Hy ESU) (R : Hy ℝ) (x : Hy ESU) :=
  Ev (cdist x c ≤ 0.001 * R)

def Here (c : Hy ESU) (R : Hy ℝ) (s : Signal) :=
  ∀ x : Hy ESU, ¬ Near c R x → Ev (s =ᶠ[𝓝 x] 0)

structure Pigment (b : Budget) (c : Hy ESU) (R d : Hy ℝ) (s : Signal) : Prop where
  here : Here c R s
  ink (x : Hy ESU) : Near c R x → Ink b R ∞ d s x

lemma Here.deriv (hs : Here c R s) (j : Fin 4) : Here c R (Ederiv j s) := by
  intro x hx
  filter_upwards [hs x hx] with _ h
  simpa only [frD_zero] using h.frD ESU.frame j

lemma Here.mul (hs : Here c R s) (t : Signal) : Here c R (fun x => t x * s x) :=
  fun x hx => (hs x hx).mono fun h => h.mono fun y e => by simp [e]

lemma Here.add (hs : Here c R s) (ht : Here c R t) : Here c R (fun x => s x + t x) :=
  fun x hx => ((hs x hx).and (ht x hx)).mono fun h =>
    (h.1.and h.2).mono fun y e => by simp [e.1, e.2]

lemma Here.congr (hs : Here c R s) (e : Ev (s = t)) : Here c R t :=
  fun x hx => ((hs x hx).and e).mono fun h => (h.2.symm.eventuallyEq).trans h.1

lemma Here.zero : Here c R 0 := fun _ _ => .of_forall .rfl

namespace Pigment

lemma localInk (hs : Pigment b c R a s) (x : Hy ESU) : Ink b R ∞ a s x := by
  by_cases hx : Near c R x
  · exact hs.ink x hx
  exact Ink.zero.congr (hs.here x hx)

lemma cm (hs : Pigment b c R a s) : Ev (Cm ESU ∞ s) :=
  ev_forall.mpr fun x => (hs.localInk x).cm

lemma deriv (hs : Pigment b c R a s) (j : Fin 4) :
    Pigment b c R (a/R) (Ederiv j s) :=
  ⟨hs.here.deriv j, fun x hx => (hs.ink x hx).deriv _ (by simp)⟩

lemma times (hs : Pigment b c R a s) (h : ∀ x, Near c R x → Ink b R ∞ d t x) :
    Pigment b c R (d*a) (fun x => t x * s x) :=
  ⟨hs.here.mul t, fun x hx => (h x hx).mul (hs.ink x hx)⟩

lemma trans (hs : Pigment b c R a s) (h : a ≲[b] d) :
    Pigment b c R d s :=
  ⟨hs.here, fun x hx => (hs.ink x hx).trans h⟩

end Pigment
section
variable [Stripe] [ZAPI]

lemma inkZ (e : Ev (Edge c R)) (hx : Near c R x) (k : ZIdx) :
    Ink b R ∞ R (Z k) x where
  cm := .of_forall (ZAPI.cm k).cmAt
  cost w _ := by
    cases w with
    | nil =>
      simp only [List.length_nil, pow_zero, div_one]
      refine Budget.Bound.norm_of_le (x := 50*R)
        (f := Z k x) ?_ (Budget.Bound.mul_left (.const 50) .rfl)
      filter_upwards [hx, e] with _ h e
      linarith only [h, e.pos, e.hi, Stripe.Z_width k x,
        (le_abs_self _).trans (Stripe.width_dist x c)]
    | cons i w =>
      refine ((ZAPI.coeff (b := b) k).bound _ _).trans
        (.of_le (.of_forall zero_le_one) ?_)
      filter_upwards [e] with _ e
      exact (one_le_div (pow_pos e.pos _)).mpr
        (pow_le_of_le_one e.pos.le e.top (by simp))
lemma inkZi (e : Ev (Edge c R)) (hx : Near c R x) (k : ZIdx) (i : Fin 4) :
    Ink b R ∞ R (fun y => Z k y i) x :=
  (inkZ e hx k).clm (ContinuousLinearMap.proj i)

lemma inkZdiv (e : Ev (Edge c R)) (hx : Near c R x) (k : ZIdx) :
    Ink b R ∞ 1 (fun y => vfDiv (Z k) y / 2) x := by
  have h : Ink b R ∞ 1 (vfDiv (Z k)) x :=
    summing (P := fun f => Ink b R ∞ 1 f x) Ink.zero Ink.add fun i _ =>
      ((inkZi e hx k i).deriv i (by simp)).trans
        (.of_ev_eq (e.mono fun e => div_self e.pos.ne'))
  simp only [div_eq_mul_inv]
  exact h.clm ((ContinuousLinearMap.mul ℝ ℝ).flip (2:ℝ)⁻¹)

end
abbrev row (u : ℝ) (s : ESU → E) (q : S3) := s (u, q)

def strike {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] :
    List ZIdx → (ESU → E) → (ESU → E)
  | [] => id
  | k :: w => vfMom (Z k) ∘ strike w

omit [Request] [Design] [Scene] in
lemma strike_snoc (w : List ZIdx) (k : ZIdx) (f : ESU → ℂ) :
    strike w (vfMom (Z k) f) = strike (w ++ [k]) f := by
  induction w with
  | nil => rfl
  | cons l w ih => exact congrArg (vfMom (Z l)) ih

def Palette (b : Budget) (K a : Hy ℝ) (s : Signal) : Prop :=
  ∀ w, Ev (Cm ESU ∞ (strike w s)) ∧ ∀ u : Hy ℝ, Mass b (row u (strike w s)) (a*K^w.length)

variable {K : Hy ℝ}

omit [Request] [Design] [Scene] in
lemma Palette.mom (h : Palette b K a s) (k : ZIdx) :
    Palette b K (a*K) (vfMom (Z k) s) := by
  intro w
  simpa only [strike_snoc, List.length_append, List.length_singleton, pow_succ',
    mul_assoc] using h (w ++ [k])

/-- Localized finite combinations with a size index. -/
inductive Paint [Request] [Design] [Scene] (b : Budget) (c : Hy ESU) (R K : Hy ℝ) : Hy ℝ → Signal → Prop
  | zero {a : Hy ℝ} : Paint b (@c) (@R) (@K) a 0
  | add {a : Hy ℝ} {s t : Signal} : Paint b (@c) (@R) (@K) a s → Paint b (@c) (@R) (@K) a t →
      Paint b (@c) (@R) (@K) a (fun x => s x + t x)
  | touch {s t : Signal} {a d : Hy ℝ} : Pigment b c R a s → Palette b K d t →
      Paint b (@c) (@R) (@K) (a*d) (fun x => s x * t x)
  | congr {a : Hy ℝ} {s t : Signal} : Paint b (@c) (@R) (@K) a s → Ev (s = t) → Paint b (@c) (@R) (@K) a t
  | trans {s : Signal} {a d : Hy ℝ} : Paint b (@c) (@R) (@K) a s → a ≲[b] d → Paint b (@c) (@R) (@K) d s

namespace Paint

lemma here (h : Paint b c R K (@a) (@s)) : Here c R s := by
  induction h with
  | zero => exact .zero
  | add _ _ h k => exact h.add k
  | trans _ _ h => exact h
  | congr _ e h => exact h.congr e
  | @touch s t _ _ h _ =>
    exact (h.here.mul t).congr (.of_forall (funext fun _ => mul_comm ..))

lemma cm (h : Paint b c R K (@a) (@s)) : Ev (Cm ESU ∞ s) := by
  induction h with
  | zero => exact .of_forall cm_const
  | add _ _ h k => exact (h.and k).mono fun w => w.1.add w.2
  | trans _ _ h => exact h
  | congr _ e h => filter_upwards [e, h] with _ e h; rwa [← e]
  | touch h k => exact (h.cm.and (k []).1).mono fun w => w.1.mul w.2

lemma mass (h : Paint b c R K (@a) (@s)) (u : Hy ℝ) : Mass b (row u s) a := by
  induction h with
  | zero => exact .lzero
  | add _ _ h k => exact h.ladd k
  | trans _ e h => exact h.trans e
  | congr _ e h => exact h.congr (e.mono fun e => congrArg (row u) e)
  | @touch s t a d h k =>
    have h' : Mass b (row u t) d := by simpa [strike] using (k []).2 u
    refine h'.lscale fun y => ?_
    simp only [row, norm_mul]
    exact (h.localInk _).val.mul .rfl
lemma ink (h : Paint b c R K (@a) (@s)) (k : ∀ x, Near c R x → Ink b R ∞ 1 t x) :
    Paint b c R K a (fun y => t y * s y) := by
  induction h with
  | zero => exact zero.congr (.of_forall (by intro; funext; simp))
  | add _ _ h k => exact (h.add k).congr (.of_forall (by simp [mul_add]))
  | trans _ e h => exact h.trans e
  | congr _ e h => exact h.congr (e.mono fun e => by dsimp only; rw [e])
  | touch g h =>
    simpa only [one_mul, mul_assoc] using touch (g.times k) h

lemma times (h : Paint b c R K (@a) (@s)) (z : ℂ) :
    Paint b c R K a (fun x => z * s x) :=
  h.ink (fun _ _ => Ink.const (.const _))

lemma rink (h : Paint b c R K (@a) (@s)) {t : Hy (ESU → ℝ)}
    (k : ∀ x, Near c R x → Ink b R ∞ 1 t x) :
    Paint b c R K a (fun y => t y • s y) :=
  h.ink (fun x hx => (k x hx).clm Complex.ofRealCLM)
end Paint

section physical
variable {f g : ESU → ℂ}
omit [Request] [Design] [Scene]

lemma mom_add (hf : Cm ESU 1 f) (hg : Cm ESU 1 g) (v : ESU → V 4) :
    vfMom v (fun x => f x + g x) = fun x => vfMom v f x + vfMom v g x := by
  funext
  simp only [vfMom, vfDer, Ederiv, frD_add _ hf.cmAt hg.cmAt,
    smul_add, Finset.sum_add_distrib]
  abel

lemma mom_mul (hf : Cm ESU 1 f) (hg : Cm ESU 1 g) (v : ESU → V 4) :
    vfMom v (fun x => f x * g x) = fun x => f x * vfMom v g x +
      -Complex.I * ∑ i, (v x i • Ederiv i f x) * g x := by
  funext x
  simp only [vfMom, vfDer, Ederiv, frD_mul _ hf.cmAt hg.cmAt, smul_add,
    Finset.sum_add_distrib, mul_add, mul_smul_comm, Finset.mul_sum _ _ (f x), smul_mul_assoc]
  rw [add_assoc, add_comm]
  rfl

lemma der_mom (f : ESU → ℂ) (v : ESU → V 4) :
    vfDer v f = fun x => Complex.I * vfMom v f x + -1 * ((vfDiv v x / 2) • f x) := by
  funext x
  rw [vfMom, smul_eq_mul, ← mul_assoc]
  simp

end physical

namespace Paint

variable [Stripe] [ZAPI] (e : Ev (Edge c R)) (hk : 1 ≲[b] K)
include e hk

lemma mom (h : Paint b c R K (@a) (@s)) (k : ZIdx) :
    Paint b c R K (a*K) (vfMom (Z k) s) := by
  induction h with
  | zero =>
    exact zero.congr (.of_forall (by intro; funext; simp [vfMom, vfDer, Ederiv, frD_zero]))
  | add hs ht h k =>
    exact (h.add k).congr ((hs.cm.and ht.cm).mono fun w =>
      (mom_add w.1.one w.2.one _).symm)
  | trans _ e h => exact h.trans (e.mul .rfl)
  | congr _ e h => exact h.congr (e.mono fun e => congrArg (vfMom _) e)
  | @touch s t a d g h =>
    refine congr ?_ ((g.cm.and (h []).1).mono fun w => (mom_mul w.1.one w.2.one _).symm)
    refine ((touch g (h.mom k)).trans ?_).add (times ?_ _)
    · exact .of_ev_eq (.of_forall (mul_assoc ..).symm)
    refine summing zero add fun i _ => ?_
    have hg : Pigment b c R (R*(a/R)) (fun y => Z k y i • Ederiv i s y) :=
      (g.deriv i).times fun _ hx => (inkZi e hx k i).clm Complex.ofRealCLM
    exact (touch hg h).trans (by ugrow [hk])
lemma der (h : Paint b c R K a s) (k : ZIdx) :
    Paint b c R K (a*K) (vfDer (Z k) s) := by
  simp only [der_mom]
  have t := h.rink fun _ hx => inkZdiv e hx k
  exact ((h.mom e hk k).times _).add ((t.times _).trans (by ugrow [hk]))

lemma struck (h : Paint b c R K a s) (w : List ZIdx) :
    Paint b c R K (a*K^w.length) (strike w s) := by
  induction w with
  | nil => simpa only [List.length_nil, pow_zero, mul_one]
  | cons k w ih =>
    simp only [List.length_cons, pow_succ, ← mul_assoc]
    exact ih.mom e hk k

end Paint

omit [Request] [Design] [Scene] in
lemma turn_row {c : ESU} {R : ℝ} {f : ESU → ℂ} (h : Cm ESU 1 f)
    (i : Fin 3) (x : ESU) :
    turn c R i (row x.1 f) x.2 = ∑ j, vecT 0 (Y c R i x.2) j • Ederiv j f x := by
  rw [Fin.sum_univ_succ, vecT_zero, zero_smul, zero_add]
  simp only [turn, vecT_succ, ← Ederiv_space h.cmAt, Prod.mk.eta]

lemma turn_expansion {A : List (Fin 4) → ℝ} {i : Fin 3} {f : Hy (ZIdx → ESU → ℝ)}
    (hf : Ev (TurnCoeff A c R i f)) (h : Ev (Cm ESU ∞ s)) (hh : Here c R s) :
    Ev ((fun x => turn c R i (row x.1 s) x.2) =
      fun x => ∑ k, f k x • vfDer (Z k) s x) := by
  simp only [funext_iff]
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Near c R x
  · filter_upwards [hx, hf, h] with _ hx hf h
    rw [turn_row h.one, hf.eq x hx]
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_assoc,
      vfDer, Finset.smul_sum]
    rw [Finset.sum_comm]
  · have z : Ev (∀ j, Ederiv j s x = 0) := eventually_all.mpr fun j =>
      (hh.deriv j x hx).mono fun e => e.eq_of_nhds
    filter_upwards [z, h] with _ z h
    simp [turn_row h.one, vfDer, z]
variable [Stripe] [ZAPI] [Angular] (e : Ev (Edge c R)) (hk : 1 ≲[b] K)
include e hk

lemma Paint.bank (h : Paint b c R K a s) (i : Fin 3) :
    Paint b c R K (a*K) (fun x => turn c R i (row x.1 s) x.2) := by
  obtain ⟨A, u⟩ := Angular.coeff
  obtain ⟨f, hf⟩ := ev_exists.mp (e.mono fun e => u _ _ e i)
  refine congr (summing zero add ?_)
    ((turn_expansion hf h.cm h.here).mono Eq.symm)
  intro k _
  refine (h.der e hk k).rink fun x hx => ⟨?_, ?_⟩
  · exact (hf.and hx).mono fun g => g.1.cm x g.2 k
  intro w _
  refine b.of_bound (.of_at (A w) ?_)
  filter_upwards [hf, hx, e] with _ hf hx e
  have d := pow_pos e.pos w.length
  rw [abs_norm, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr d), ← mul_div_assoc, mul_one]
  exact (le_div_iff₀' d).mpr (hf.cost x hx k w)

lemma Paint.bankWord (h : Paint b c R K a s) (w : List (Fin 3)) :
    Paint b c R K (a*K^w.length) (fun x => roll c R w (row x.1 s) x.2) := by
  induction w with
  | nil => simpa only [List.length_nil, pow_zero, mul_one]
  | cons i w ih =>
    simp only [List.length_cons, pow_succ, ← mul_assoc]
    exact ih.bank e hk i
end

section

/-! ## Width transfer -/

open Filter Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

variable [Request] [Design] [Scene]

lemma hugeInv : Huge 0 m⁻¹ := by
  intro a ha
  obtain ⟨x, hx⟩ := std_zero_iff.mp ha
  filter_upwards [hx, log_infinite x] with _ e g
  rw [e]
  exact (g.trans_eq (Real.log_inv _).symm).trans_lt
    (((Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)).trans_lt (sub_lt_self _ one_pos)).trans
      ((inv_lt_inv₀ d_pos m_pos).mpr ((m_lt_M.trans M_lt_h).trans h_lt_d)))

lemma scaleN : Huge 0 N ∧ Budget.poly 0 N = coarse ∧ Budget.subpow 0 N = faint := by
  have e [UIdx] : N = m⁻¹ ^ alpha := by rw [N, Real.rpow_neg m_pos.le, Real.inv_rpow m_pos.le]
  simpa only [coarse, faint, e] using
    hugeInv.scale_eq_rpow (.const alpha) (.of_forall alpha_pos)

variable {a d K : Hy ℝ}

/-- Absorb any polynomial loss into a bandwidth enlargement. -/
lemma absorb (h : a ≲[coarse] d) :
    ∀ᶠ n : ℕ in atTop, a * K^n ≲[faint] d * (N*K)^n := by
  rw [← scaleN.2.1] at h
  obtain ⟨e, he, h⟩ := scaleN.1.bound_poly_iff.mp h
  obtain ⟨x, hx⟩ := std_zero_iff.mp he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  simp only [mul_pow, ← mul_assoc]
  refine Budget.Bound.mul (.of_abs_le ?_) .rfl
  filter_upwards [h, hx, scaleN.1.one_lt] with _ h e N1
  rw [e] at h
  rw [abs_mul, abs_of_pos (pow_pos N_pos n), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by simpa using Real.rpow_le_rpow_of_exponent_le N1.le hn) (abs_nonneg _))
variable {c : Hy ESU} {R p : Hy ℝ} {reg pay : Prop} {s t : Signal}

/-- Cost an unlocalized signal. Regularity adds all high-order
momentum bounds at polynomial loss. -/
structure Tone (K a : Hy ℝ) (reg : Prop) (s : Signal) : Prop where
  cm : Ev (Cm ESU ∞ s)
  mass (u : Hy ℝ) : Mass faint (row u s) a
  high : reg → ∃ d : Hy ℝ, d ≲[coarse] a ∧ Palette faint K d s

structure Spot (c : Hy ESU) (R K a : Hy ℝ) (reg : Prop) (s : Signal) : Prop where
  cm : Ev (Cm ESU ∞ s)
  mass (u : Hy ℝ) : Mass faint (row u s) a
  here : Here c R s
  high : reg → ∃ d : Hy ℝ, d ≲[coarse] a ∧ Paint faint c R K d s

lemma Tone.cut (h : Tone K a reg s) (k : Pigment faint c R d t) :
    Spot c R K (d*a) reg (fun x => t x * s x) where
  cm := (k.cm.and h.cm).mono fun w => w.1.mul w.2
  mass u := (h.mass u).lscale fun y => by
    simp only [row, norm_mul]
    exact (k.localInk _).val.mul .rfl
  here := (k.here.mul s).congr (.of_forall (funext fun _ => mul_comm ..))
  high r :=
    let ⟨_, ha, hp⟩ := h.high r
    ⟨_, Budget.Bound.mul .rfl ha, .touch k hp⟩
lemma Tone.spot (h : Tone K a reg s) (k : Pigment faint c R 1 t) :
    Spot c R K a reg (fun x => t x * s x) := by simpa only [one_mul] using h.cut k

namespace Spot

lemma add (h : Spot c R K a reg s) (k : Spot c R K a reg t) :
    Spot c R K a reg (fun x => s x + t x) where
  cm := (h.cm.and k.cm).mono fun w => w.1.add w.2
  mass u := (h.mass u).ladd (k.mass u)
  here := h.here.add k.here
  high r := by
    obtain ⟨i, hi, i'⟩ := h.high r
    obtain ⟨j, hj, j'⟩ := k.high r
    rcases faint.total i j with ij|ji
    · exact ⟨_, hj, (i'.trans ij).add j'⟩
    exact ⟨_, hi, i'.add (j'.trans ji)⟩

lemma congr (h : Spot c R K a reg s) (e : Ev (s = t)) :
    Spot c R K a reg t where
  cm := by filter_upwards [h.cm, e] with _ h e; rwa [← e]
  mass u := (h.mass u).congr (e.mono fun e => congrArg (row u) e)
  here := h.here.congr e
  high r :=
    let ⟨_, ha, k⟩ := h.high r
    ⟨_, ha, k.congr e⟩

lemma trans (h : Spot c R K a reg s) (e : a ≲[faint] d) :
    Spot c R K d reg s where
  cm := h.cm
  mass u := (h.mass u).trans e
  here := h.here
  high r :=
    let ⟨_, ha, k⟩ := h.high r
    ⟨_, ha.trans (e.mono (Budget.subpow_le_poly ..)), k⟩
variable [Angular] [Stripe] [ZAPI] (e : Ev (Edge c R)) (hk : 1 ≲[faint] K)
include e hk

lemma highY (h : Spot c R K a reg s) (r : reg) (u : Hy ℝ) :
    High faint c R (N*K) a (row u s) := by
  obtain ⟨d, hd, g⟩ := h.high r
  filter_upwards [absorb (K := K) hd] with _ h w rfl
  exact ((g.bankWord e hk w).mass u).trans h

end Spot

lemma widen (hk : 1 ≲[faint] K) : 1 ≲[faint] N*K := by
  have g : 1 ≲[faint] N := .of_le (.of_forall zero_le_one) (scaleN.1.one_lt.mono le_of_lt)
  simpa only [one_mul] using g.mul hk

lemma Here.sub (h : Here c R s) :
    Ev (∀ x, s x ≠ 0 → cdist x c ≤ 0.001*R) := by
  refine ev_forall.mpr fun x => ?_
  by_cases hx : Near c R x
  · exact hx.mono fun h _ => h
  exact (h x hx).mono fun g nz => (nz g.eq_of_nhds).elim

omit [Request] [Design] [Scene] in
lemma row_cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {s : ESU → E} (h : Cm ESU n s) (hn : n ≤ ∞) (u : ℝ) :
    Cm S3 n (row u s) :=
  h.comp (cd_const.prodMk (S3.reg.id.of_le hn))

lemma Spot.pieces [Angular] [Stripe] [ZAPI] (e : Ev (Edge c R)) (hk : 1 ≲[faint] K)
    (h : Spot c R K 1 reg s)
    (g : pay → ∀ j : Fin 3, Spot c R K p reg (Ederiv j.succ s)) (u : Hy ℝ) :
    Piece faint c R ((N*K)^2) p pay reg (row u s) := by
  have v (j : Fin 3) : Ev (row u (Ederiv j.succ s) = Qderiv j (row u s)) :=
    h.cm.mono fun h => funext fun _ => Ederiv_space h.one.cmAt j
  refine piece e (widen hk) (h.cm.mono fun h => row_cm h le_rfl u) ?_
    (h.mass u) (fun d j => ((g d j).mass u).congr (v j)) (fun r => h.highY e hk r u) ?_
  · exact h.here.sub.mono fun h y nz => (le_max_right ..).trans (h (u, y) nz)
  · exact fun r d j => ((g d j).highY e hk r u).mono fun n k w l =>
      (k w l).congr ((v j).mono fun e => congrArg _ e)
lemma Tone.pieces [Angular] [Stripe] [ZAPI] (e : Ev (Edge c R)) (hk : 1 ≲[faint] K)
    (hp : 1/R ≲[faint] p) (h : Tone K 1 reg s)
    (g : pay → ∀ j : Fin 3, Tone K p reg (Ederiv j.succ s))
    (k : Pigment faint c R 1 t) (u : Hy ℝ) :
    Piece faint c R ((N*K)^2) p pay reg (row u (fun x => t x * s x)) := by
  refine (h.spot k).pieces e hk (fun d j => ?_) u
  have v := h.cut (k.deriv j.succ)
  simp only [mul_one] at v
  exact ((v.trans hp).add ((g d j).spot k)).congr
    ((k.cm.and h.cm).mono fun w =>
      funext fun _ => (frD_mul _ w.1.one.cmAt w.2.one.cmAt _).symm)

end

section

/-! ## Spacetime use -/

open Filter Ultra Gauge RM Leak Leak.Rays
open MeasureTheory Set

section pulse

open RM.Period
variable [Period]

def ear (c R : ℝ) : Set ℝ := {t | arc t c ≤ R}

def tick (c R : ℝ) : ℝ → ℝ := (ear c R).indicator fun _ => 1

lemma ear_ms (c R : ℝ) : MeasurableSet (ear c R) := by
  refine measurableSet_le (LipschitzWith.continuous (K := 1) ?_).measurable measurable_const
  exact LipschitzWith.of_dist_le_mul fun s t => by
    simpa [Real.dist_eq] using (arc_sub_arc_le s t c).trans (arc_le s t)

set_option backward.isDefEq.respectTransparency.types false in
lemma tick_l2 (c : ℝ) {R : ℝ} (hR : 0 ≤ R) : L2 timeVol (tick c R) √(2*R) := by
  have p : Function.Periodic (tick c R) len := by
    intro t
    simp [tick, ear, Set.indicator, arc_periodic_left c t]
  let s := c - len / 2
  have sub : ear c R ∩ Ioc s (s + len) ⊆ Icc (c - R) (c + R) := by
    rintro t ⟨h, a, b⟩
    have ct : fold (c-t) = c-t := by
      rw [fold, toIcoMod_eq_self]
      constructor <;> dsimp [s] at a b <;> linarith only [a, b]
    change arc t c ≤ R at h
    rw [arc_comm, arc, ct, abs_le] at h
    constructor <;> linarith only [h]
  have k := p.intervalIntegral_add_eq 0 s

  simp only [zero_add, intervalIntegral.integral_of_le len_pos.le,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right len_pos.le), tick,
    integral_indicator (ear_ms ..), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply (ear_ms ..)] at k
  refine ball.lindicator (ball.lunit.lmono (Real.sqrt_le_sqrt ?_)) (ear_ms ..)
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, timeVol,
    measureReal_restrict_apply (ear_ms ..), k]
  exact (measureReal_mono sub measure_Icc_lt_top.ne).trans (by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    linarith)

end pulse
abbrev rhythm (f : ESU → ℂ) (u : ℝ) := size (row u f)

variable [Request] [Design] [Scene] {b : Budget} {a d : Hy ℝ}

abbrev Beat (b : Budget) (g : Hy (ℝ → ℝ)) (a : Hy ℝ) :=
  g ≲g[b, L2 timeVol] a

abbrev Echo (b : Budget) (s : Signal) (a : Hy ℝ) :=
  s ≲g[b, L2 cylVol] a

variable {s t : Signal}

lemma Echo.beat (h : Echo b s a) : Beat b (rhythm s) a := by
  obtain ⟨g, k, l⟩ := h.lslice (.of_forall inferInstance) (.of_forall inferInstance)
  apply k.lle_ae
  filter_upwards [l] with _ l
  filter_upwards [l] with u k
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg k.lnonneg]
  exact size_le k

lemma echo (h : Ev (Continuous s)) (k : Beat b (rhythm s) a) : Echo b s a := by
  refine k.lunslice_ae (.of_forall inferInstance) (.of_forall inferInstance)
    (h.mono (·.aestronglyMeasurable)) ?_
  filter_upwards [h] with _ h
  exact .of_forall fun u =>
    (size_ball (h.comp (continuous_const.prodMk continuous_id))).lmono (le_abs_self _)
variable {c : Hy ESU} {R : Hy ℝ}

lemma beatTick (e : Ev (Edge c R)) : Beat b (tick c.1 R) √R :=
  (GBound.of_ball (e.mono fun e => tick_l2 c.1 e.pos.le)).trans (by
    simp only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Budget.Bound.mul_left (.const _) .rfl)

lemma Here.tick (h : Here c R s) (e : Ev (Edge c R)) (u : Hy ℝ) :
    Ev (rhythm s u = rhythm s u * tick c.1 R u) := by
  filter_upwards [h.sub, e] with _ h e
  by_cases g : u ∈ ear c.1 R
  · simp [Edge.tick, indicator_of_mem g]
  have z : row u s = 0 := funext fun y => by
    by_contra nz
    exact g (((le_max_left ..).trans (h (u,y) nz)).trans (by linarith only [e.pos]))
  simp [rhythm, z, size]

lemma Here.echo (h : Here c R s) (e : Ev (Edge c R)) (m : Ev (Continuous s))
    (k : ∀ u : Hy ℝ, Mass b (row u s) a) :
    Echo b s (a * √R) := by
  refine Edge.echo m ((beatTick e).lscale fun u => ?_)
  simp only [Real.norm_eq_abs]
  apply Budget.Bound.abs
  exact (Budget.Bound.of_ev_eq (h.tick e u)).trans
    ((k u).bound.mul (.of_abs_le (.of_forall (by simp))))
lemma Beat.half {f g l : Hy (ℝ → ℝ)}
    (h : Beat b f a) (k : Beat b g d)
    (v : ∀ u : Hy ℝ, (l u)^2 ≲[b] f u * g u) :
    Beat b l √|a*d| := by
  apply GBound.lof_sq
  simp only [Real.sq_sqrt (abs_nonneg _)]
  refine (h.lcs k ?_).trans (.of_abs_le (.of_forall (by simp)))
  intro u
  simp only [Real.norm_eq_abs]
  ugrow [v u]

lemma Echo.pair {T p q : Hy ℝ} {pay pay' reg reg' : Prop} [Angular]
    (e : Ev (Edge c R)) (hp : 1/R ≲[b] p)
    (hs : Echo b s a) (ht : Echo b t d)
    (ms : Ev (Continuous s)) (mt : Ev (Continuous t))
    (sub : Here c R t)
    (ps : ∀ u : Hy ℝ, Piece b c R T p pay reg (row u s))
    (pt : ∀ u : Hy ℝ, Piece b c R T q pay' reg' (row u t))
    (w : pay) (r : reg ∨ reg') :
    Echo b (fun x => s x * t x) (√|p*T| / R * √(√|a*d| * √R)) := by
  let g : Hy (ℝ → ℝ) := fun u => √|rhythm s u * rhythm t u|
  have k : Beat b g √|a*d| :=
    hs.beat.half ht.beat fun u => by unfold g; ugrow []
  let l : Hy (ℝ → ℝ) := fun u => √|g u * tick c.1 R u|
  have v : Beat b l (√(√|a*d| * √R)) := by
    simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      using k.half (beatTick e) (l := l) (fun _ => by unfold l; ugrow [])
  refine echo ((ms.and mt).mono fun z => z.1.mul z.2) (v.lscale fun u => ?_)
  have pair : (rhythm (fun x => s x * t x) u)^4 ≲[b]
      p^2/R^4 * (rhythm s u * rhythm t u * T^2) :=
    (ps u).pair (pt u) e hp w r
  simp only [Real.norm_eq_abs, l, g]
  ugrow [pair, (Budget.Bound.of_ev_eq (sub.tick e u) (b := b))]
/-- A piece in spacetime. By the support condition it by default costs
√R in L². In applications we can document an additional L² discount.
The angular estimates preserve part of this discount. -/
structure Piece4 (b : Budget) (c : Hy ESU) (R T p : Hy ℝ) (pay reg : Prop) (s : Signal) : Prop where
  continuous : Ev (Continuous s)
  here : Here c R s
  piece (u : Hy ℝ) : Piece b c R T p pay reg (row u s)

structure Coat4 (b : Budget) (c : Hy ESU) (R p : Hy ℝ) (s : Signal) : Prop where
  continuous : Ev (Continuous s)
  coat (u : Hy ℝ) : Coat b c R p (row u s)

variable {T p : Hy ℝ} {pay reg : Prop}

namespace Piece4

lemma echo (h : Piece4 b c R T p pay reg s) (e : Ev (Edge c R)) : Echo b s √R := by
  simpa only [one_mul] using h.here.echo e h.continuous (fun u => (h.piece u).mass)

lemma zero : Piece4 b c R T p pay reg 0 :=
  ⟨.of_forall continuous_const, .zero, fun _ => .zero⟩

lemma congr (h : Piece4 b c R T p pay reg s) (e : Ev (s = t)) :
    Piece4 b c R T p pay reg t where
  continuous := by filter_upwards [h.continuous, e] with _ h e; rwa [← e]
  here := h.here.congr e
  piece u := (h.piece u).congr (e.mono fun e => congrArg (row u) e)

variable [Angular]
lemma coat (h : Piece4 b c R T p pay reg s) (k : Coat4 b c R p t) :
    Piece4 b c R T p pay reg (fun x => t x * s x) where
  continuous := (k.continuous.and h.continuous).mono fun w => w.1.mul w.2
  here := h.here.mul t
  piece u := (h.piece u).coat (k.coat u)

lemma add (h : Piece4 b c R T p pay reg s) (k : Piece4 b c R T p pay reg t) :
    Piece4 b c R T p pay reg (fun x => s x + t x) where
  continuous := (h.continuous.and k.continuous).mono fun w => w.1.add w.2
  here := h.here.add k.here
  piece u := (h.piece u).add (k.piece u)

lemma sum {ι : Type*} {g : Hy (ι → ESU → ℂ)} {l : Finset ι}
    (h : ∀ i ∈ l, Piece4 b c R T p pay reg (g i)) :
    Piece4 b c R T p pay reg (fun x => ∑ i ∈ l, g i x) :=
  summing zero add h

lemma pair {q : Hy ℝ} {pay' reg' : Prop} (h : Piece4 b c R T p pay reg s)
    (k : Piece4 b c R T q pay' reg' t) (e : Ev (Edge c R)) (hp : 1/R ≲[b] p)
    (hs : Echo b s (√R * a^4)) (ht : Echo b t (√R * d^4)) (w : pay) (r : reg ∨ reg') :
    Echo b (fun x => s x * t x) (√|p*T/R| * a*d) :=
  (hs.pair e hp ht h.continuous k.continuous k.here h.piece k.piece w r).trans
    (by ugrow [])

end Piece4
lemma Tone.piece4 [Angular] [Stripe] [ZAPI] {K : Hy ℝ}
    (e : Ev (Edge c R)) (hk : 1 ≲[faint] K) (hp : 1/R ≲[faint] p)
    (h : Tone K 1 reg s) (g : pay → ∀ j : Fin 3, Tone K p reg (Ederiv j.succ s))
    (k : Pigment faint c R 1 t) :
    Piece4 faint c R ((Years.N*K)^2) p pay reg (fun x => t x * s x) :=
  ⟨(h.spot k).cm.mono Cm.continuous, (h.spot k).here, h.pieces e hk hp g k⟩

end

/-! ## Recovering low-order cone derivatives

As with turns, log-convexity restores the bounds for all low-order
cone-generator derivatives, now in spacetime. Particularly we will
use the first one to measure angular width microlocally. -/

open Filter MeasureTheory Ultra Gauge RM Micro Leak Leak.Rays
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]

structure Clear [Period] (f : ESU → E) : Prop where
  per : Per f
  cm : Cm ESU ∞ f

section

variable [Period] [BaseAPI]

lemma Clear.mom [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : ESU → E} {v : ESU → V 4}
    (hf : Clear f) (hv : Clear v) : Clear (vfMom v f) where
  per := by
    have a i : Per (fun x => v x i) := fun x => congrFun (hv.per x) i
    have d i := (a i).ederiv (hv.cm.apply i).one i
    have h i := hf.per.ederiv hf.cm.one i
    intro x
    simp only [vfMom, vfDer, vfDiv, hv.per x, hf.per x, d _ x, h _ x]
  cm := by
    have g : Cm ESU ∞ (vfDer v f) :=
      Cm.sum fun i _ => (hv.cm.apply i).smul (hf.cm.Ederiv i)
    have d : Cm ESU ∞ (vfDiv v) :=
      Cm.sum fun i _ => (hv.cm.apply i).Ederiv i
    unfold vfMom
    simp only [div_eq_mul_inv]
    exact cm_const.smul (g.add ((d.mul cm_const).smul hf.cm))
end

lemma mom_apply {f : ESU → Arr I} (hf : Cm ESU 1 f)
    (v : ESU → V 4) (x : ESU) (i : I) :
    vfMom v f x i = vfMom v (fun x => f x i) x := by
  simp only [vfMom, vfDer, Ederiv, frD_apply _ hf.cmAt, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply]

private abbrev singleton (f : ESU → ℂ) (x : ESU) : Arr Unit := fun _ => f x

section
variable [Period] {f : ESU → ℂ}

private noncomputable abbrev bin (f : ESU → ℂ) := coeff (singleton f)

private noncomputable abbrev loud (f : ESU → ℂ) := wnorm 1 (bin f)

private lemma Clear.singleton (hf : Clear f) : Clear (singleton f) where
  per x := funext fun _ => hf.per x
  cm := by exact hf.cm.postcomp (contDiff_pi.mpr fun _ => contDiff_id)

variable [BaseAPI]

private lemma Clear.fit (hf : Clear f) : Fits 1 (bin f) :=
  fits_coeff (memLp_cylVol hf.singleton.cm.continuous)

private lemma Clear.square (hf : Clear f) :
    loud f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂cylVol := by
  simpa using wnorm_coeff_sq (memLp_cylVol hf.singleton.cm.continuous)
private lemma Clear.ball (hf : Clear f) : L2 cylVol f (loud f) := by
  have i := memLp_one_iff_integrable.mp (memLp_cylVol (hf.cm.continuous.norm.pow 2))
  refine (ball.lof_integrable_sq i).lmono
    (Real.sqrt_le_iff.mpr ⟨(wnorm_nonneg _ _), hf.square.ge⟩)

omit [BaseAPI] in
private lemma Clear.bin_mom [RoughAPI] (hf : Clear f)
    {v : ESU → V 4} (hv : Clear v) :
    bin (vfMom v f) = momOp v (bin f) :=
  (congrArg coeff <| funext fun x => funext fun i =>
    (mom_apply hf.singleton.cm.one v x i).symm).trans
    (momOp_coeff hv.per hv.cm.one hf.singleton.per hf.singleton.cm.one).symm

end

variable [Request] [Design] [Scene] {s : Signal} {b : Budget}
variable [BaseAPI]

private lemma fullBin (h : Ev (Clear s)) : Full (bin s) :=
  fun a => h.mono fun h =>
    fits_full_coeff_infty h.singleton.per h.singleton.cm a

private lemma loud_eq (h : Ev (Clear s)) (a : Hy ℝ) :
    Echo b s a ↔ loud s ≲[b] a := by
  constructor
  · rintro ⟨d, hd, k⟩
    refine (Budget.Bound.of_le (.of_forall (wnorm_nonneg _ _)) ?_).trans k
    filter_upwards [h, hd] with _ h hd
    exact le_of_sq_le_sq (h.square.le.trans hd.lintegral_sq) hd.lnonneg
  · exact fun k => ⟨_, h.mono (·.ball), k⟩
variable [ZAPI]

omit [BaseAPI] in
lemma clearZ (k : ZIdx) : Ev (Clear (Z k)) :=
  (ZAPI.coeff (b := faint) k).per.mono fun h => ⟨h, ZAPI.cm k⟩

lemma clearStrike [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : Hy (ESU → E)} (h : Ev (Clear f)) (w : List ZIdx) : Ev (Clear (strike w f)) := by
  induction w with
  | nil => exact h
  | cons k w ih => exact (ih.and (clearZ k)).mono fun z => z.1.mom z.2

variable [RoughAPI]

private lemma loud_convex (h : Ev (Clear s)) (k : ZIdx) :
    Ev (loud (vfMom (Z k) s)^2 ≤ loud s * loud (vfMom (Z k) (vfMom (Z k) s))) := by
  have a := (ZAPI.coeff (b := faint) k).smooth_momOp.ready.law
    (fullBin h) (fullBin (clearStrike h [k]))
  filter_upwards [h, clearZ k, a] with _ h v a
  have m := h.mom v
  simp only [strike, Function.comp_apply, id_eq, dag_momOp,
    ← h.bin_mom v, ← m.bin_mom v] at a
  have g := h.fit.self.pair_le_one (m.mom v).fit.self
  rw [← a, m.fit.pair_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at g
  exact g
lemma strike_echo (h : Ev (Clear s)) {a K : Hy ℝ} (lo : Echo b s a)
    (hi : ∀ᶠ n in atTop, ∀ w : List ZIdx, w.length = n → Echo b (strike w s) (a*K^n))
    (v : List ZIdx) : Echo b (strike v s) (a*K^v.length) :=
  (loud_eq (clearStrike h v) _).mpr <|
    extrapolate (fun w => loud (strike w s)) ((loud_eq h _).mp lo)
      (hi.mono fun _ g w e => (loud_eq (clearStrike h w) _).mp (g w e))
      (fun k w => .of_le (.of_forall (sq_nonneg _)) (loud_convex (clearStrike h w) k)) v

variable [Stripe] {c : Hy ESU} {R K a : Hy ℝ} {reg : Prop}

lemma Spot.strike_echo (e : Ev (Edge c R)) (hk : 1 ≲[faint] K)
    (h : Spot c R K a reg s) (r : reg) (p : Ev (Per s)) (v : List ZIdx) :
    Echo faint (strike v s) ((a * √R) * (Years.N*K)^v.length) := by
  refine Edge.strike_echo ((p.and h.cm).mono fun w => ⟨w.1, w.2⟩)
    (h.here.echo e (h.cm.mono Cm.continuous) h.mass) ?_ v
  obtain ⟨d, hd, g⟩ := h.high r
  filter_upwards [absorb (K := K) hd] with _ h w rfl
  have k := g.struck e hk w
  simpa only [mul_right_comm] using
    (k.here.echo e (k.cm.mono Cm.continuous) k.mass).trans (h.mul .rfl)
lemma Spot.der_echo (e : Ev (Edge c R)) (hk : 1 ≲[faint] K)
    (h : Spot c R K a reg s) (r : reg) (p : Ev (Per s)) (k : ZIdx) :
    Echo faint (vfDer (Z k) s) ((a * √R) * (Years.N*K)) := by
  have lo := h.here.echo e (h.cm.mono Cm.continuous) h.mass
  have w : Echo faint (vfMom (Z k) s) ((a * √R) * (Years.N*K)) := by
    simpa [strike] using h.strike_echo e hk r p [k]
  simp only [der_mom]
  refine (w.ldom ?_).ladd ((lo.ldom ?_).trans ?_)
  · intro x
    simp
    exact .rfl
  · intro x
    by_cases hx : Near c R x
    · simp only [neg_mul, one_mul, norm_neg, norm_smul]
      exact (inkZdiv e hx k).val.mul_left .rfl
    · refine .of_ev_eq ?_
      filter_upwards [h.here x hx] with _ z
      rw [z.eq_of_nhds]
      simp
  · ugrow [widen hk]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
