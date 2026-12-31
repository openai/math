module

public import Mathlib.RingTheory.Derivation.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Strategy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import Mathlib.Order.Filter.FilterProduct

/-!
# Scalars for the qualitative low estimate

We run the energy argument in an algebra of smooth functions
(`Poly`) over nonstandard reals (`N`), relative to a chosen
rectangular prefix of the corridor. A `Run` includes these
choices and is carried implicitly through most of the proofs.

This file sets up scalar arithmetic and this algebra, including
its partial derivatives and a support ideal. We use two levels
of losses: `x ≼ y` allows powers of A, the low geometry constant,
whereas `x ≼ₖ y` allows powers of K, the tile scale. The exponential
weight rate Λ (`lam`) exceeds every loss at the first level. This
makes absorption very easy (see `Costs.absorb`). Negligibility
(`Tiny`) is always at the second level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Weak

set_option autoImplicit false

noncomputable section

open Filter

public section

def N : Type := Germ (curU : Filter Cur) ℝ

@[no_expose] instance : _root_.Field N :=
  inferInstanceAs (_root_.Field (Germ _ _))
@[no_expose] instance : LinearOrder N :=
  inferInstanceAs (LinearOrder (Germ _ _))
instance : IsStrictOrderedRing N :=
  inferInstanceAs (IsStrictOrderedRing (Germ _ _))

-- Extra instances to short-circuit type class resolution.

instance : Ring N := by infer_instance
instance : CommSemiring N := by infer_instance
instance : Semiring N := by infer_instance
instance : CommMonoid N := by infer_instance
instance : Monoid N := by infer_instance
instance : AddCommGroup N := by infer_instance
instance : AddCommMonoid N := by infer_instance
instance : PartialOrder N := by infer_instance
instance : Preorder N := by infer_instance
instance : CharZero N := by infer_instance
instance : Nontrivial N := by infer_instance
instance : ZeroLEOneClass N := by infer_instance
instance : IsOrderedRing N := by infer_instance
instance : IsOrderedCancelAddMonoid N := by infer_instance

def nx (x : ℋ ℝ) : N := (@x : Germ (curU : Filter Cur) ℝ)

theorem nx_eq {x y : ℋ ℝ} : nx x = nx y ↔ Ev (x = y) :=
  Germ.coe_eq

theorem nx_le {x y : ℋ ℝ} : nx x ≤ nx y ↔ Ev (x ≤ y) :=
  Germ.coe_le

theorem nx_surj (x : N) : ∃ u : ℋ ℝ, nx u = x := by
  induction x using Germ.inductionOn with
  | _ f => exact ⟨f inferInstance, rfl⟩

theorem nx_lt {x y : ℋ ℝ} : nx x < nx y ↔ Ev (x < y) := by
  rw [← not_le, nx_le, ← Ev.not_iff]
  simp only [not_le]

theorem nx_zero : nx 0 = 0 := Eq.refl _
theorem nx_one : nx 1 = 1 := Eq.refl _
theorem nx_nat (n : ℕ) : nx n = n := Eq.refl _
theorem nx_ofNat (n : ℕ) [n.AtLeastTwo] :
    nx (OfNat.ofNat n) = OfNat.ofNat n := Eq.refl _
theorem nx_add (x y : ℋ ℝ) : nx (x + y) = nx x + nx y := Eq.refl _
theorem nx_sub (x y : ℋ ℝ) : nx (x - y) = nx x - nx y := Eq.refl _
theorem nx_mul (x y : ℋ ℝ) : nx (x * y) = nx x * nx y := Eq.refl _
theorem nx_div (x y : ℋ ℝ) : nx (x / y) = nx x / nx y := Eq.refl _
theorem nx_neg (x : ℋ ℝ) : nx (-x) = -nx x := Eq.refl _
theorem nx_inv (x : ℋ ℝ) : nx (x⁻¹) = (nx x)⁻¹ := Eq.refl _
theorem nx_abs (x : ℋ ℝ) : nx |x| = |nx x| := Eq.refl _
theorem nx_pow (x : ℋ ℝ) (n : ℕ) : nx (x^n) = nx x ^ n := Eq.refl _

theorem nx_sum {ι : Type} (s : Finset ι) (f : ι → ℋ ℝ) :
    nx (∑ i ∈ s, f i) = ∑ i ∈ s, nx (f i) := by
  rw [← Finset.sum_fn]
  exact map_sum (Germ.coeRingHom (curU : Filter Cur)) f s

theorem nx_prod {ι : Type} (s : Finset ι) (f : ι → ℋ ℝ) :
    nx (∏ i ∈ s, f i) = ∏ i ∈ s, nx (f i) := by
  rw [← Finset.prod_fn]
  exact map_prod (Germ.coeRingHom (curU : Filter Cur)) f s

open Lean.Parser.Tactic in
/-- Push formulas about nonstandard scalars to sequences. -/
scoped macro "pointify" loc:(location)? : tactic =>
  `(tactic| simp only [← nx_zero, ← nx_one, ← nx_ofNat, ← nx_nat,
    ← nx_add, ← nx_sub, ← nx_mul, ← nx_div, ← nx_neg, ← nx_inv, ← nx_abs, ← nx_pow,
    ← nx_sum, ← nx_prod, nx_le, nx_lt, nx_eq] $[$loc]?)

lemma root_exists {x : N} (h : 0 ≤ x) : ∃ y : N, 0 ≤ y ∧ y*y = x := by
  obtain ⟨a, rfl⟩ := nx_surj x
  refine ⟨nx (Real.sqrt a), ?_, ?_⟩
  · pointify; evt []; positivity
  · pointify at h ⊢
    evt [h]
    exact Real.mul_self_sqrt h

/-! ### Relative bounds -/

@[expose] section

structure Regime where
  step : N
  large : 2 ≤ step

/-- Comparison in magnitude, allowing an unspecified standard finite
power of the regime's parameter. -/
def Costs (r : Regime) (x y : N) : Prop :=
  ∃ n : ℕ, |x| ≤ r.step^n * |y|

end

lemma Regime.one_lt (r : Regime) : 1 < r.step := one_lt_two.trans_le r.large
lemma Regime.one_le (r : Regime) : 1 ≤ r.step := r.one_lt.le

lemma Regime.pos (r : Regime) : 0 < r.step :=
  zero_lt_one.trans_le r.one_le

variable {r : Regime} {w x y z : N}

namespace Costs

lemma of_abs (h : |x| ≤ |y|) : Costs r x y :=
  ⟨0, by simpa only [pow_zero, one_mul]⟩

lemma of_abs_le (h : |x| ≤ y) : Costs r x y :=
  of_abs (h.trans (le_abs_self _))

lemma of_le (hx : 0 ≤ x) (h : x ≤ y) : Costs r x y :=
  of_abs_le ((abs_of_nonneg hx).le.trans h)

lemma zero : Costs r 0 x := of_abs (by simp)

@[refl] lemma refl (x : N) : Costs r x x := of_abs le_rfl

lemma self : Costs r x x := refl _

lemma trans (h : Costs r x y) (g : Costs r y z) : Costs r x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  refine ⟨m+n, ?_⟩
  rw [pow_add, mul_assoc]
  exact hm.trans (mul_le_mul_of_nonneg_left hn (pow_pos r.pos _).le)

instance : Trans (Costs r) (Costs r) (Costs r) := ⟨trans⟩

lemma smaller_abs (h : Costs r y z) (hx : |x| ≤ y) : Costs r x z :=
  (of_abs_le hx).trans h

lemma smaller (h : Costs r y z) (hx : 0 ≤ x) (hle : x ≤ y) : Costs r x z :=
  (of_le hx hle).trans h

lemma abs (h : Costs r x y) : Costs r |x| y :=
  (of_abs (abs_abs _).le).trans h

lemma neg (h : Costs r x y) : Costs r (-x) y :=
  (of_abs (abs_neg _).le).trans h

lemma step : Costs r r.step 1 :=
  ⟨1, by simp [abs_of_pos r.pos]⟩

lemma two : Costs r 2 1 := step.smaller zero_le_two r.large

lemma mul (h : Costs r w x) (g : Costs r y z) : Costs r (w*y) (x*z) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  refine ⟨m+n, ?_⟩
  rw [abs_mul, abs_mul, pow_add, mul_mul_mul_comm _ _ |x|]
  exact mul_le_mul hm hn (abs_nonneg _) ((abs_nonneg _).trans hm)

lemma mul_left (h : Costs r w 1) (g : Costs r y z) : Costs r (w*y) z := by
  simpa only [one_mul] using h.mul g

lemma sq (h : Costs r x y) : Costs r (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h

lemma max (h : Costs r x z) (g : Costs r y z) : Costs r (max x y) z := by
  rcases le_total x y with hxy|hyx
  · rwa [max_eq_right hxy]
  · rwa [max_eq_left hyx]

lemma add (h : Costs r x z) (g : Costs r y z) : Costs r (x+y) z := by
  apply (two.mul_left (h.abs.max g.abs)).smaller_abs
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

lemma sub (h : Costs r x z) (g : Costs r y z) : Costs r (x-y) z := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sum {ι : Type} {s : Finset ι} {f : ι → N} (h : ∀ i, Costs r (f i) z) :
    Costs r (∑ i ∈ s, f i) z :=
  Finset.sum_induction _ (Costs r · z) (fun _ _ => add) zero (fun i _ => h i)

lemma cancel (h : Costs r (x*y) (x*z)) (hx : x ≠ 0) : Costs r y z := by
  simpa only [inv_mul_cancel_left₀ hx] using (refl x⁻¹).mul h

lemma or (r : Regime) (x y : N) : Costs r x y ∨ Costs r y x :=
  (le_total |x| |y|).imp of_abs of_abs

lemma eq_zero (h : Costs r x 0) : x = 0 := by
  obtain ⟨_, h⟩ := h
  simpa using h

lemma of_sq (h : Costs r (x^2) (y^2)) : Costs r x y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero
  rw [pow_two, pow_two] at h
  exact (or r x y).elim id (fun g => (h.trans (g.mul self)).cancel hx)

lemma self_of_sq (h : Costs r (x^2) y) (hy : Costs r 1 y) : Costs r x y :=
  of_sq (h.trans (by simpa only [pow_two, one_mul] using hy.mul (refl y)))

lemma add_cases (h : Costs r w (x+y)) : Costs r w x ∨ Costs r w y :=
  (or r x y).elim (fun g => .inr (h.trans (g.add self))) (fun g => .inl (h.trans (self.add g)))

/-- By saturation we can test against all factors beyond the regime. -/
lemma of_large (h : ∀ a : N, (∀ n : ℕ, r.step^n ≤ a) → |x| ≤ a * |y|) :
    Costs r x y := by
  unfold Costs
  by_contra! bad
  have sat (n : ℕ) : Sat fun a : ℋ ℝ => r.step^n ≤ nx a ∧ nx a * |y| < |x| := by
    obtain ⟨b, e⟩ := nx_surj r.step
    obtain ⟨u, rfl⟩ := nx_surj x
    obtain ⟨v, rfl⟩ := nx_surj y
    rw [← e]
    pointify
    exact (Sat.ev fun a => b^n ≤ a).and (Sat.ev fun a => a * |v| < |u|)
  obtain ⟨a, g⟩ := Sat.compact_nat sat fun n => by
    obtain ⟨a, e⟩ := nx_surj (r.step^n)
    refine ⟨a, fun i hi => ?_⟩
    rw [e]
    exact ⟨pow_le_pow_right₀ r.one_le hi, bad n⟩
  exact (g 0).2.not_ge (h (nx a) fun n => (g n).1)

end Costs

/-! ### Setting for the low estimate

We work on arbitrary prefixes with full lateral widths. Every point
of the slanted rectangle is covered by such a prefix, since we use
strict inequality at the outlet. No lower bounds on durations are used.
-/

@[expose] section

open Set

/-- Top for a rectangular prefix within the slanted domain. -/
structure Slice (c : Corridor) (k : ℝ) (b : X 4) : Prop where
  lt (i) : c.lo i < b i
  screen (i) : b (Fourth.screen i) = c.hi (Fourth.screen i)
  sub : Icc c.lo b ⊆ c.inner k

class Run where
  K : Scale
  Q : Scale
  bx : ℋ Patch
  Z : ℋ (Set (X 4))
  top : ℋ (X 4)
  funds : Bank K Q bx
  adm : Ev (bx.c.Admissible bx.k Z)
  slice : Ev (Slice bx.c bx.k top)

abbrev Run.c [Run] : ℋ Corridor := Run.bx.c

end

open Run Set
variable [Run]

@[expose] section

def rect : ℋ (Set (X 4)) := Icc c.lo top

abbrev box : ℋ Box := c.B

def zone : ℋ (Set (X 4)) := box.y ⁻¹' Z

def soft : Regime where
  step := nx c.A
  large := by pointify; exact funds.ok.mono fun h => h.A

def coarseRate : Regime where
  step := nx K.val
  large := by pointify; exact K.large _

abbrev rate : ℋ ℝ := Q.val
def lam : N := nx rate

scoped infix:50 " ≼ " => Costs soft
scoped infix:50 " ≼ₖ " => Costs coarseRate

def Tiny (x : N) := ¬ (1 ≼ₖ x)

end

lemma bx_le : Ev (bx.k ≤ K.val) := by
  evt [funds.size 1 (by norm_num)] with h
  simpa only [Real.rpow_one] using (le_abs_self _).trans h

lemma pow_le_lam (n : ℕ) : soft.step ^ n ≤ lam := by
  change nx c.A ^ n ≤ nx Q.val
  pointify
  evt [funds.cheap.pow n 1 (by simp)] with h
  simpa only [Real.rpow_one] using (le_abs_self _).trans h

lemma soft_step_le : soft.step ≤ lam := by simpa only [pow_one] using pow_le_lam 1

lemma lam_one : 1 ≤ lam := soft.one_le.trans soft_step_le
lemma lam_pos : 0 < lam := soft.pos.trans_le soft_step_le

lemma lam_inv : lam⁻¹ ≼ 1 :=
  Costs.of_le (inv_pos.mpr lam_pos).le (inv_le_one_of_one_le₀ lam_one)

lemma not_lam : ¬ (lam ≼ 1) := by
  rintro ⟨n, h⟩
  rw [abs_of_pos lam_pos, abs_one, mul_one] at h
  exact (pow_lt_pow_right₀ soft.one_lt (Nat.lt_succ_self n)).not_ge ((pow_le_lam _).trans h)

lemma lam_step : lam ≤ coarseRate.step := by
  exact nx_le.mpr (funds.afford.mono fun h => h.trans (Real.log_le_self K.pos.le))

lemma Costs.coarse (h : x ≼ y) : x ≼ₖ y := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ soft.pos.le (soft_step_le.trans lam_step) _) (abs_nonneg _))⟩

lemma Costs.absorb (h : lam*x ≼ x) : x = 0 := by
  by_contra hx
  have e : x * lam ≼ x * 1 := by rwa [mul_comm x lam, mul_one]
  exact not_lam (e.cancel hx)

namespace Tiny

lemma of_costs (h : Tiny y) (hxy : x ≼ₖ y) : Tiny x := fun hx => h (hx.trans hxy)

lemma zero : Tiny 0 := fun h => one_ne_zero h.eq_zero

lemma costs (h : Tiny x) : x ≼ₖ 1 := (Costs.or ..).resolve_right h

lemma mul (h : Tiny x) (g : y ≼ₖ 1) : Tiny (y*x) :=
  h.of_costs (g.mul_left Costs.self)

lemma add (h : Tiny x) (g : Tiny y) : Tiny (x+y) :=
  fun a => a.add_cases.elim h g

lemma neg (h : Tiny x) : Tiny (-x) := h.of_costs Costs.self.neg

lemma of_sq (h : Tiny (x^2)) : Tiny x :=
  fun hh => h (by simpa only [one_pow] using hh.sq)

lemma lt (h : Tiny x) (g : 1 ≼ₖ y) : |x| < |y| :=
  lt_of_not_ge fun e => h (g.trans (Costs.of_abs e))

lemma soft (h : Tiny x) (g : 1 ≼ₖ y) : x ≼ y := Costs.of_abs (h.lt g).le

lemma of_all (h : ∀ n : ℕ, |x| ≤ (coarseRate.step^n)⁻¹) : Tiny x := by
  rintro ⟨n, e⟩
  rw [abs_one] at e
  have hp := coarseRate.pos
  have e' := e.trans (mul_le_mul_of_nonneg_left (h (n+1)) (pow_pos hp _).le)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp _), one_mul] at e'
  exact (pow_lt_pow_right₀ coarseRate.one_lt (Nat.lt_succ_self n)).not_ge e'

end Tiny

end -- public

/-! ### Internal rectangle algebra

Our second sort is an algebra of smooth functions on the rectangle,
modulo exact equality. It carries derivations and an integration
functional. Working with this algebra keeps the main calculations
close to the PDE and avoids proliferating smoothness conditions.
-/

open Set Filter Topology Run

variable [Run]

@[expose] public section

/-- A nonstandard point of the rectangle. -/
structure Test where
  pt : ℋ (X 4)
  mem : Ev (pt ∈ rect)

abbrev Fields := ℋ (X 4 → ℝ)

def Reg (f : Fields) : Prop :=
  Ev (∀ x ∈ rect, ∀ᶠ y in 𝓝 x, CAt ⊤ f y)

end

def extFn (f : Fields) (p : Test) : N := nx (f p.pt)

public lemma viaTest {P : ℋ (X 4 → Prop)} (h : ∀ p : Test, Ev (P p.pt)) :
    Ev (∀ x ∈ rect, P x) :=
  Ev.forall_imp.mpr fun x hx => h ⟨x, hx⟩

variable {f g : Fields}

public section

lemma Reg.at_pt (h : Reg f) : Ev (COn ⊤ f rect) :=
  h.mono fun hf x hx => (hf x hx).self_of_nhds

lemma Reg.const (a : ℋ ℝ) : Reg (fun _ => a) :=
  Ev.all fun _ _ => Eventually.of_forall fun _ => CAt.const _

lemma Reg.add (hf : Reg f) (hg : Reg g) : Reg (f+g) := by
  evt [hf, hg]
  exact fun x hx => ((hf x hx).and (hg x hx)).mono fun _ h => h.1.add h.2

lemma Reg.mul (hf : Reg f) (hg : Reg g) : Reg (f*g) := by
  evt [hf, hg]
  exact fun x hx => ((hf x hx).and (hg x hx)).mono fun _ h => h.1.mul h.2

lemma Reg.neg (hf : Reg f) : Reg (-f) := by
  evt [hf]
  exact fun x hx => (hf x hx).mono fun _ h => h.neg

lemma Reg.pd (hf : Reg f) (i) : Reg (pd i f) := by
  evt [hf]
  exact fun x hx => (hf x hx).mono fun _ h => h.pd i le_top

end

def ring : Subalgebra N (Test → N) where
  carrier := {g | ∃ f : Fields, Reg f ∧ extFn f = g}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.mul hg, rfl⟩
  algebraMap_mem' x := by
    obtain ⟨a, rfl⟩ := nx_surj x
    exact ⟨_, Reg.const a, rfl⟩

public section

/-- Algebra of smooth internal scalars on the rectangle. -/
def Poly : Type := ↥ring

@[no_expose] instance : CommRing Poly :=
  inferInstanceAs (CommRing ↥ring)
@[no_expose] instance : Algebra N Poly :=
  inferInstanceAs (Algebra N ↥ring)

-- Extra instances as above.

instance : Ring Poly := by infer_instance
instance : CommSemiring Poly := by infer_instance
instance : Semiring Poly := by infer_instance
instance : CommMonoid Poly := by infer_instance
instance : Monoid Poly := by infer_instance
instance : AddCommGroup Poly := by infer_instance
instance : AddCommMonoid Poly := by infer_instance

def atP (p : Test) : Poly →ₐ[N] N :=
  (Pi.evalAlgHom N (fun _ : Test => N) p).comp ring.val

variable {u v : Poly}

lemma poly_ext (h : ∀ p, atP p u = atP p v) : u = v := Subtype.ext (funext h)

/-- A representative: eventually smooth near the rectangle,
correctly computing values at test points. -/
@[expose] def Rep (u : Poly) (f : Fields) : Prop :=
  Reg f ∧ ∀ p, atP p u = nx (f p.pt)

lemma Rep.reg (h : Rep u f) : Reg f := h.1

lemma Rep.eval (h : Rep u f) (p) : atP p u = nx (f p.pt) := h.2 p

lemma reps (u : Poly) : ∃ f : Fields, Rep u f := by
  obtain ⟨f, hf, e⟩ := u.2
  exact ⟨f, hf, fun p => (congrFun e p).symm⟩

def raw (u : Poly) : Fields := (reps u).choose

lemma rep (u : Poly) : Rep u (raw u) := (reps u).choose_spec

open Classical in
def inRing (f : Fields) : Poly :=
  if h : Reg f then ⟨extFn f, f, h, rfl⟩ else 0

lemma Reg.rep (h : Reg f) : Rep (inRing f) f := by
  erw [inRing, dite_eq_left h]
  exact ⟨h, fun _ => rfl⟩

lemma Rep.eq (hu : Rep u f) (hv : Rep v g) (e : Ev (EqOn f g rect)) : u = v := by
  apply poly_ext
  intro p
  rw [hu.eval, hv.eval, nx_eq]
  evt [e, p.mem] with e m
  exact e m

lemma Rep.agree (hu : Rep u f) (hv : Rep u g) : Ev (EqOn f g rect) := by
  suffices h : Ev (∀ x ∈ rect, f x = g x) from h.mono fun e _ h => e _ h
  apply viaTest
  intro p
  rw [← nx_eq, ← hu.eval, ← hv.eval]

lemma Rep.congr (hu : Rep u f) (h : Reg g) (e : Ev (EqOn f g rect)) : Rep u g :=
  hu.eq h.rep e ▸ h.rep

lemma Rep.congr_ev (hu : Rep u f) (e : Ev (f = g)) : Rep u g := by
  refine hu.congr ?_ ?_
  · evt [hu.reg, e] with h e
    rwa [← e]
  · evt [e]
    rw [e]
    exact fun _ _ => rfl

lemma Rep.zero : Rep 0 0 :=
  ⟨Reg.const 0, fun _ => rfl⟩

lemma Rep.one : Rep 1 1 :=
  ⟨Reg.const 1, fun _ => rfl⟩

lemma Rep.const (a : ℋ ℝ) :
    Rep (algebraMap N Poly (nx a)) (fun _ => a) :=
  ⟨Reg.const a, fun _ => rfl⟩

lemma Rep.add (hu : Rep u f) (hv : Rep v g) : Rep (u+v) (f+g) :=
  ⟨hu.reg.add hv.reg, fun _ => by rw [map_add, hu.eval, hv.eval]; rfl⟩

lemma Rep.mul (hu : Rep u f) (hv : Rep v g) : Rep (u*v) (f*g) :=
  ⟨hu.reg.mul hv.reg, fun _ => by rw [map_mul, hu.eval, hv.eval]; rfl⟩

lemma Rep.smul (hu : Rep u f) (a : ℋ ℝ) : Rep (nx a • u) (a • f) := by
  rw [Algebra.smul_def]
  exact (Rep.const a).mul hu

lemma Rep.neg (hu : Rep u f) : Rep (-u) (-f) :=
  ⟨hu.reg.neg, fun _ => by rw [map_neg, hu.eval]; rfl⟩

lemma Rep.sub (hu : Rep u f) (hv : Rep v g) : Rep (u-v) (f-g) := by
  simp only [sub_eq_add_neg]
  exact hu.add hv.neg

lemma Rep.sum {ι : Type} {s : Finset ι} {u : ι → Poly} {f : ι → Fields}
    (h : ∀ i, Rep (u i) (f i)) :
    Rep (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_hom_rel .zero (fun i _ _ => (h i).add)

/-! ### The support ideal -/

/-- Support in the zone Z. Closed under partials by relative openness of its complement. -/
@[expose] def Supp (u : Poly) : Prop :=
  ∀ p : Test, Ev (p.pt ∉ zone) → atP p u = 0

lemma Rep.supp (r : Rep u f) :
    Supp u ↔ Ev (∀ x ∈ rect, x ∉ zone → f x = 0) := by
  constructor
  · intro s
    apply viaTest
    intro p
    rw [Ev.imp_iff]
    intro hp
    rw [← nx_eq, ← r.eval, s p hp]
    exact nx_zero.symm
  · intro s p hp
    rw [r.eval, ← nx_zero, nx_eq]
    evt [s, hp, p.mem] with s hp m
    exact s _ m hp

namespace Supp

lemma zero : Supp 0 := fun _ _ => map_zero _

lemma add (hu : Supp u) (hv : Supp v) : Supp (u+v) := fun p hp => by
  rw [map_add, hu p hp, hv p hp, zero_add]

lemma neg (hu : Supp u) : Supp (-u) := fun p hp => by
  rw [map_neg, hu p hp, neg_zero]

lemma sub (hu : Supp u) (hv : Supp v) : Supp (u-v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

lemma mul (hu : Supp u) : Supp (v*u) := fun p hp => by
  rw [map_mul, hu p hp, mul_zero]

lemma mul' (hu : Supp u) : Supp (u*v) := by rw [mul_comm]; exact hu.mul

lemma sq (hu : Supp u) : Supp (u^2) := by rw [pow_two]; exact hu.mul

lemma sum {ι : Type} {s : Finset ι} {u : ι → Poly} (h : ∀ i, Supp (u i)) :
    Supp (∑ i ∈ s, u i) :=
  fun p hp => by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => h i p hp

end Supp

/-! ### Rectangle regularity -/

lemma rect_interior : Ev (interior rect).Nonempty := by
  evt [slice] with s
  choose x h using fun i => exists_between (s.lt i)
  exact ⟨x, mem_interior_iff_mem_nhds.mpr (pi_Icc_mem_nhds
    (fun i => (h i).1) (fun i => (h i).2))⟩

lemma rect_unique : Ev (UniqueDiffOn ℝ rect) :=
  rect_interior.mono fun h => uniqueDiffOn_convex (convex_Icc _ _) h

lemma sub_rect : Ev (rect ⊆ c.rect) :=
  slice.mono fun s _ hx => (s.sub hx).1

lemma sub_enlarge : Ev (rect ⊆ c.enlarge bx.k) := by
  evt [sub_rect, funds.ok] with s v
  exact s.trans v.bodies

lemma sub_box : Ev (rect ⊆ box.dom) := by
  evt [sub_enlarge, funds.ok] with s v
  exact s.trans v.sub

lemma box_valid : Ev box.Valid := funds.ok.mono fun v => v.box

lemma zone_off :
    Ev (∀ x ∈ rect, x ∉ zone → ∀ᶠ y in 𝓝 x, y ∉ zone) := by
  evt [sub_box, box_valid, adm] with s v a
  intro x hx hz
  exact (v.smooth_y x (s hx)).continuousAt
    (a.closed.isOpen_compl.mem_nhds hz)

/-! ### Partial derivatives -/

omit [Run] in
lemma pd_eq_of {S : Set (X 4)} {x : X 4} {u v : X 4 → ℝ}
    (hu : CAt ⊤ u x) (hv : CAt ⊤ v x) (hd : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (e : u =ᶠ[𝓝[S] x] v) (i : Fin 4) :
    pd i u x = pd i v x := by
  unfold pd
  rw [← fderivWithin_eq_fderiv hd (hu.diff le_top),
      ← fderivWithin_eq_fderiv hd (hv.diff le_top),
      e.fderivWithin_eq (e.eq_of_nhdsWithin hx)]

abbrev Der := Derivation N Poly Poly

lemma product (D : Der) (u v : Poly) : D (u*v) = D u * v + u * D v := by
  rw [D.leibniz]
  simp only [smul_eq_mul]
  rw [mul_comm v, add_comm]

end

variable {u v : Poly}

def diff0 (i : Fin 4) (u : Poly) := inRing (pd i (raw u))

lemma Rep.diff0 (h : Rep u f) (i : Fin 4) : Rep (diff0 i u) (pd i f) := by
  apply ((rep u).reg.pd i).rep.congr (h.reg.pd i)
  evt [(rep u).reg.at_pt, h.reg.at_pt, rect_unique, (rep u).agree h] with hu hv hd e
  intro x hx
  exact pd_eq_of (hu x hx) (hv x hx) (hd _ hx) hx
    ((eventually_mem_nhdsWithin).mono fun _ hy => e hy) i

def diffLinear (i : Fin 4) : Poly →ₗ[N] Poly where
  toFun := diff0 i
  map_add' u v := by
    refine (((rep u).add (rep v)).diff0 i).eq
      (((rep u).diff0 i).add ((rep v).diff0 i)) ?_
    evt [(rep u).reg.at_pt, (rep v).reg.at_pt] with hu hv
    intro x hx
    exact pd_add i ((hu x hx).diff le_top) ((hv x hx).diff le_top)
  map_smul' a u := by
    obtain ⟨b, rfl⟩ := nx_surj a
    refine (((rep u).smul b).diff0 i).eq (((rep u).diff0 i).smul b) ?_
    evt [(rep u).reg.at_pt] with hu
    intro x hx
    exact pd_clm i (b • ContinuousLinearMap.id ℝ ℝ) ((hu x hx).diff le_top)

public def diff (i : Fin 4) : Der := .mk' (diffLinear i) fun u v => by
  change diff0 i (u*v) = u * diff0 i v + v * diff0 i u
  rw [mul_comm v, add_comm]
  refine (((rep u).mul (rep v)).diff0 i).eq
    ((((rep u).diff0 i).mul (rep v)).add ((rep u).mul ((rep v).diff0 i))) ?_
  evt [(rep u).reg.at_pt, (rep v).reg.at_pt] with hu hv
  intro x hx
  exact pd_mul i ((hu x hx).diff le_top) ((hv x hx).diff le_top)

public section

lemma Rep.diff (h : Rep u f) (i : Fin 4) : Rep (diff i u) (pd i f) := h.diff0 i

lemma Supp.diff (h : Supp u) (i : Fin 4) : Supp (diff i u) := by
  apply ((rep u).diff i).supp.mpr
  evt [(rep u).reg.at_pt, rect_unique, (rep u).supp.mp h, zone_off] with hu hd s z
  intro x hx hn
  have e : raw u =ᶠ[𝓝[rect] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (z x hx hn)] with y hy hy'
    exact s y hy hy'
  rw [pd_eq_of (hu x hx) (CAt.const _) (hd _ hx) hx e, pd_const]

/-! ### Pointwise bounds -/

@[expose] def NonnegP (u : Poly) : Prop := ∀ p, 0 ≤ atP p u

lemma NonnegP.mul (h : NonnegP u) (g : NonnegP v) : NonnegP (u*v) :=
  fun p => by rw [map_mul]; exact mul_nonneg (h p) (g p)

lemma NonnegP.one : NonnegP 1 :=
  fun _ => by rw [map_one]; exact zero_le_one

lemma NonnegP.sq : NonnegP (u^2) :=
  fun _ => by rw [map_pow]; exact sq_nonneg _

lemma Rep.nonneg (r : Rep u f) :
    NonnegP u ↔ Ev (∀ x ∈ rect, 0 ≤ f x) := by
  unfold NonnegP
  simp only [r.eval, ← nx_zero, nx_le]
  refine ⟨viaTest (P := fun x => 0 ≤ f x), fun h p => ?_⟩
  evt [h, p.mem] with h m
  exact h _ m

@[expose] def Small (r : Regime) (u : Poly) := ∀ p, Costs r (atP p u) 1

abbrev Calm := Small soft
abbrev Bounded := Small coarseRate

variable {r : Regime}

namespace Small

lemma add (h : Small r u) (g : Small r v) : Small r (u+v) :=
  fun p => by rw [map_add]; exact (h p).add (g p)

lemma sub (h : Small r u) (g : Small r v) : Small r (u-v) :=
  fun p => by rw [map_sub]; exact (h p).sub (g p)

lemma neg (h : Small r u) : Small r (-u) :=
  fun p => by rw [map_neg]; exact (h p).neg

lemma mul (h : Small r u) (g : Small r v) : Small r (u*v) :=
  fun p => by rw [map_mul]; exact (h p).mul_left (g p)

lemma zero : Small r 0 := fun _ => by rw [map_zero]; exact .zero
lemma one : Small r 1 := fun _ => by rw [map_one]

lemma sum {ι : Type} {s : Finset ι} {f : ι → Poly} (h : ∀ i, Small r (f i)) :
    Small r (∑ i ∈ s, f i) :=
  fun p => by rw [map_sum]; exact .sum fun i => h i p

end Small

lemma max_abs (u : Poly) : ∃ q, ∀ p, |atP p u| ≤ |atP q u| := by
  have e : Ev (∃ q ∈ rect, ∀ p ∈ rect, |raw u p| ≤ |raw u q|) := by
    evt [rect_interior, (rep u).reg.at_pt] with n h
    have c : ContinuousOn (fun x => |raw u x|) rect :=
      fun x hx => (h x hx).continuousAt.abs.continuousWithinAt
    obtain ⟨q, m, r⟩ := isCompact_Icc.exists_isMaxOn (n.mono interior_subset) c
    exact ⟨q, m, fun _ hp => r hp⟩
  obtain ⟨q, h⟩ := Ev.exists_iff.mp e
  refine ⟨⟨q, (Ev.and_iff.mp h).1⟩, fun p => ?_⟩
  simp only [(rep u).eval]
  pointify
  evt [h, p.mem] with h m
  exact h.2 _ m

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Weak
