module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat

/-! # The quartet soft field: polynomial transport calculus

We solve for the soft field with *age* as distinguished variable (time since
emission, rescaled by the ramp width). This is a short-flight version of
Cs: we can do the evolution within a shrinking neighborhood of the gate,
as a tagged polynomial just like the hard quartet. The leading system
becomes constant-coefficient transport in the age variable, and both
boundary and interior errors can be iteratively corrected.

This module gives the general mechanism:

* `Transport`: abstract system; its Picard correction `solve` and estimates
  `Earns.accurate`. We work on the `Cube` of symbolic variables with
  four-slot tag multilinearity. Price and algebra controlled by `VG` (via the
  graded tests of Tagged).
* `Lens` is a pointwise differential stencil and commutator coefficients.
  `Frame` sets up the symbolic problem for a fast wave source with this
  operator. Its `transport` applies the abstract construction; see
  `Frame.Budget.earns`. It also produces commutator amplitudes
  `commOne` and `commTwo`. In the Writer these symbols feed pulse formation.
  See `Frame.Budget.leading` for their principal term.
* Finally we verify the equations at physical evaluation, analytically.
  Given a `Ray` satisfying chain-rule identities `Tracks`, we substitute the
  symbolic amplitude in the ray, and take the `trail` (integrate from
  T−1 to T in emission parameter). Applying the stencil gives a contact term
  from the symbolic input, plus errors from the symbolic residuals, exactly.
  See `Ray.Tracks.res`. For the commutator, `Tracks.com`, `Tracks.two`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Tagged Ultra

/-! ### Calculus in the age variable -/

variable {α : Type} {l : ℕ} {T : Test l} {r r' : Hy ℝ}

/-- Age; coordinates at emission; vertical reciprocal; harmonic.
All rescaled; the harmonic is before applying the shear matrix. -/
inductive Slot
  | age
  | q (i : Fin 4)
  | recip
  | harm (i : Fin 2)
deriving DecidableEq, Fintype

abbrev Cube := Slot → ℝ

def face (x : Cube) : Cube := Function.update x .age 0

namespace Age

theorem derivative_exists :
    ∃ D : (ℝ → ℂ) →ₗ[ℝ] ℂ, ∀ {f : ℝ → ℂ} {z}, HasDerivAt f z 0 → D f = z := by
  let S : Submodule ℝ (ℝ → ℂ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      zero_mem' := differentiableAt_const _
      add_mem' := fun h h' => DifferentiableAt.add h h'
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let φ : S →ₗ[ℝ] ℂ :=
    { toFun := fun f => deriv f.val 0
      map_add' := fun f g => deriv_add f.2 g.2
      map_smul' := fun c _ => deriv_const_smul_field c _ }
  obtain ⟨D, hD⟩ := φ.exists_extend
  refine ⟨D, fun {f z} h => ?_⟩
  exact (LinearMap.congr_fun hD ⟨f, h.differentiableAt⟩).trans h.deriv

variable {p : P Slot} {d : ℕ}

/-- Linear extension of the symbolic (ordinary-variable) partial derivative. -/
def dlin (i : Slot) (p : P Slot) : P Slot :=
  fun x t => derivative_exists.choose (fun u => p (x + u • Pi.single i 1) t)

theorem dlin_sub (i) (p q : P Slot) : dlin i (p - q) = dlin i p - dlin i q := by
  funext x t
  let f (p : P Slot) (u : ℝ) := p (x + u • Pi.single i 1) t
  exact map_sub derivative_exists.choose (f p) (f q)

theorem dlin_eq_pd (i : Slot) {x t} (h : DifferentiableAt ℝ (p · t) x) :
    dlin i p x t = pd i (p · t) x := by
  apply derivative_exists.choose_spec
  let e : Cube := Pi.single i 1
  let f (u : ℝ) := x + u • e
  have hf : HasDerivAt f e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hp : HasFDerivAt (p · t) (fderiv ℝ (p · t) x) (f 0) := by
    simpa [f] using h.hasFDerivAt
  exact hp.comp_hasDerivAt 0 hf

theorem dlin_face (p : P Slot) : dlin .age (fun x => p (face x)) = 0 := by
  funext x t
  apply derivative_exists.choose_spec
  have hf (u : ℝ) : face (x + u • Pi.single Slot.age 1) = face x := by
    funext i
    by_cases hi : i = Slot.age <;> simp [face, hi]
  simp only [hf]
  exact hasDerivAt_const _ _

variable {s : Finset (Fin 4)}

theorem dlin_eq (i) (h : Shape d s p) : dlin i p = Tagged.diff i p := by
  funext x t
  exact dlin_eq_pd i ((h.poly t).contDiffAt.differentiableAt one_ne_zero)

theorem good_dlin {p : TV (P Slot)} (hp : Good T s r p) (i : Hy Slot) :
    Good T s r (dlin i p) := by
  obtain ⟨_, _, h⟩ := hp.1
  exact (hp.diff i).cong (h.mono (fun h => (dlin_eq _ h).symm))

/-- Symbolic primitive in age (zero data at age zero). -/
def primitive (p : P Slot) : P Slot :=
  fun x t => ∑ᶠ j, Taylor.mon (.age ::ₘ j) x • Taylor.coeff (p · t) j

theorem primitive_face (p : P Slot) (x t) : primitive p (face x) t = 0 := by
  simp [primitive, face, Taylor.mon]

theorem primitive_eq (hp : Shape d s p) (x t) :
    primitive p x t =
    ∑ j ∈ Taylor.through Slot d, Taylor.mon (.age ::ₘ j) x • Taylor.coeff (p · t) j := by
  refine finsum_eq_sum_of_support_subset _ fun j h => ?_
  by_contra hj
  exact h (by simp only [Taylor.IsPolyOn.coeff_zero (hp.poly t) hj, smul_zero])

theorem primitive_cancel (hp : Shape d s p) :
    dlin .age (primitive p) = p := by
  funext x t
  let f (j : Multiset Slot) (x : Cube) :=
    Taylor.mon (.age ::ₘ j) x • Taylor.coeff (p · t) j
  have hf : ∀ j ∈ Taylor.through Slot d, DifferentiableAt ℝ (f j) x :=
    fun _ _ => (Taylor.differentiable_mon _ _).smul_const _
  rw [dlin_eq_pd]
  · simp only [primitive_eq hp]
    rw [pd_fun_sum hf]
    refine Eq.trans ?_ ((hp.poly t).eq_sum x).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_smul_const (Taylor.differentiable_mon _ _), Taylor.pd_mon_cons]
  · simp only [primitive_eq hp]
    exact DifferentiableAt.fun_sum hf

theorem good_mon {ι : Type} [Fintype ι] [DecidableEq ι]
    {j : Hy (Multiset ι)} (hj : Std l j) : GoodReal T 0 (Taylor.mon j) := by
  refine (GoodReal.const ?_).unit_mul (.powMon hj)
  exact .rational (by ustd [hj]) (.of_forall ⟨(Taylor.fact j : ℚ)⁻¹, by simp⟩)

theorem good_coeff {p : TV (P Slot)} (hp : Good T s r p)
    {j : Hy (Multiset Slot)} (hj : Std l j) :
    Good (ι := Slot) T s r (fun _ t => Taylor.coeff (p · t) j) := by
  obtain ⟨d, hd, hs⟩ := hp.1
  suffices h : Good (ι := Slot) T s r (fun _ t =>
      ∑ a ∈ Taylor.through Slot d, Taylor.dual d j a • p (Taylor.node a) t) from
    h.cong (hs.mono (fun h => funext₂ (fun _ t => ((h.poly t).coeff_eq_sum j).symm)))
  refine .sum (by ustd [hd]) ?_
  intro a ha
  have has : Std l a := std_mem (hd.map _) ha
  have hdual : T.ok 0 (Taylor.dual d j a) :=
    .rational (by ustd [hd, hj, has])
      (ha.mono fun ha => Taylor.dual_rat (Taylor.mem_through.mp ha) j)
  simp only [Complex.real_smul]
  exact (Good.const hdual).unit_mul (hp.comp (fun i => .const (.node has i)))

theorem good_primitive {p : TV (P Slot)} (hp : Good T s r p) :
    Good T s r (primitive p) := by
  obtain ⟨d, hd, hs⟩ := hp.1
  suffices h : Good T s r (fun x t =>
      ∑ j ∈ Taylor.through Slot d, Taylor.mon (.age ::ₘ j) x • Taylor.coeff (p · t) j) from
    h.cong (hs.mono (fun h => (funext₂ (primitive_eq h)).symm))
  refine .sum (by ustd [hd]) ?_
  intro j hj
  have hjs : Std l j := std_mem (hd.map _) hj
  simp only [Complex.real_smul]
  exact (good_mon (hjs.map _)).good.unit_mul (good_coeff hp hjs)

end Age

/-! ### Columns -/

open scoped Matrix

/-- Column-valued symbolic amplitude. -/
abbrev Col (α : Type) := Cube → Tags → (α → ℂ)

def scale (f : Cube → ℂ) (p : Col α) : Col α :=
  fun x t => f x • p x t

def left [Fintype α] (A : Cube → Matrix α α ℂ) (p : Col α) : Col α :=
  fun x t => A x *ᵥ p x t

def partialOp (i : Slot) (p : Col α) : Col α :=
  fun x t c => Age.dlin i (fun y u => p y u c) x t

def raise (j : Fin 4) (p : Col α) : Col α :=
  fun x t c => Tagged.shift j (fun y u => p y u c) x t

def pin (p : Col α) : Col α :=
  fun x => p (face x)

def anti (p : Col α) : Col α :=
  fun x t c => Age.primitive (fun y u => p y u c) x t

section Identities

variable (p q : Col α)

theorem scale_sub (f) : scale f (p - q) = scale f p - scale f q := by
  funext x t; exact smul_sub _ _ _

theorem left_sub [Fintype α] (A) : left A (p - q) = left A p - left A q := by
  funext x t; exact Matrix.mulVec_sub ..

theorem partialOp_sub (i) : partialOp i (p - q) = partialOp i p - partialOp i q := by
  funext x t c
  exact congrFun (congrFun
    (Age.dlin_sub i (fun y u => p y u c) (fun y u => q y u c)) x) t

theorem raise_sub (j) : raise j (p - q) = raise j p - raise j q := rfl

theorem partialOp_add (i) : partialOp i (p + q) = partialOp i p + partialOp i q :=
  (sub_eq_iff_eq_add.mp (by rw [← partialOp_sub, add_sub_cancel_right]))

theorem pin_sub : pin (p - q) = pin p - pin q := rfl

theorem pin_add : pin (p + q) = pin p + pin q := rfl

theorem pin_pin : pin (pin p) = pin p := by
  funext x; simp [pin, face]

theorem partialOp_pin : partialOp .age (pin p) = 0 := by
  funext x t c
  exact congrFun (congrFun (Age.dlin_face (fun y u => p y u c)) x) t

theorem pin_anti : pin (anti p) = 0 := by
  funext x t c; exact Age.primitive_face (fun y u => p y u c) x t

end Identities

/-- Graded goodness of a scalar polynomial on the cube. -/
def GC (T : Test l) (r : Hy ℝ) (f : TV (Cube → ℂ)) : Prop :=
  Good T ∅ r (fun x _ => f x)

/-- Graded goodness of an amplitude: symbolic degree standard, full tag
multilinearity, price at least `r`. The test can include exact requirements
such as computability. -/
def VG (T : Test l) (r : Hy ℝ) (p : TV (Col α)) : Prop :=
  ∀ c : Hy α, Good T Finset.univ r (fun x t => p x t c)

section Grade

variable {f g : TV (Cube → ℂ)} {p q : TV (Col α)}

namespace GC

theorem good (h : GC T r f) : Good T ∅ r (fun x _ => f x) := h

theorem cong (h : GC T r f) (e : T.On (f = g)) : GC T r g :=
  h.good.cong (e.mono fun h => by rw [h])

theorem lower (h : GC T r f) (e : Ev (r' ≤ r)) : GC T r' f := h.good.lower e

theorem cast (h : GC T r f) (e : Ev (r = r')) : GC T r' f := h.good.cast e

theorem const {z : TV ℂ} (h : T.ok r z) : GC T r (fun _ => z) := Good.const h

theorem real {u : TV (Cube → ℝ)} (h : GoodReal T r u) :
    GC T r (fun x => u x) := h

theorem zero : GC T r (fun _ => 0) := Good.zero

theorem one : GC T 0 (fun _ => 1) := Good.one

theorem add (hf : GC T r f) (hg : GC T r g) : GC T r (fun x => f x + g x) :=
  hf.good.add hg.good

theorem sub (hf : GC T r f) (hg : GC T r g) : GC T r (fun x => f x - g x) :=
  hf.good.sub hg.good

theorem mul (hf : GC T r f) (hg : GC T r' g) : GC T (r+r') (fun x => f x * g x) :=
  hf.good.empty_mul hg.good

theorem unit_mul (hf : GC T 0 f) (hg : GC T r g) : GC T r (fun x => f x * g x) :=
  hf.good.unit_mul hg.good

theorem mul_unit (hf : GC T r f) (hg : GC T 0 g) : GC T r (fun x => f x * g x) :=
  hf.good.mul_unit hg.good

protected theorem scale (hf : GC T r f) (hp : VG T r' p) :
    VG T (r+r') (scale f p) :=
  fun c => hf.good.empty_mul (hp c)

theorem unit_scale (hf : GC T 0 f) (hp : VG T r p) :
    VG T r (scale f p) :=
  fun c => hf.good.unit_mul (hp c)

end GC

namespace VG

theorem of_each [Finite α] (h : ∀ c : α, Good T Finset.univ r (fun x t => p x t c)) :
    VG T r p := by
  intro c
  obtain ⟨c₀, hc⟩ := finite_eq c
  exact (h c₀).cong ((Test.On.of_ev hc).mono fun hc => by rw [hc])

theorem cong (h : VG T r p) (e : T.On (p = q)) : VG T r q :=
  fun c => (h c).cong (e.mono fun h => by simp only [h])

theorem lower (h : VG T r p) (e : Ev (r' ≤ r)) : VG T r' p :=
  fun c => (h c).lower e

theorem cast (h : VG T r p) (e : Ev (r = r')) : VG T r' p :=
  fun c => (h c).cast e

theorem zero : VG (α := α) T r 0 := fun _ => .zero

theorem add (hp : VG T r p) (hq : VG T r q) : VG T r (p + q) :=
  fun c => (hp c).add (hq c)

theorem sub (hp : VG T r p) (hq : VG T r q) : VG T r (p - q) :=
  fun c => (hp c).sub (hq c)

theorem neg (hp : VG T r p) : VG T r (-p) :=
  fun c => (hp c).neg

theorem sum {ι : Type} {p : TV (ι → Col α)} {u : Hy (Finset ι)} (hs : Std l u.card)
    (hp : ∀ i : Hy ι, Ev (i ∈ u) → VG T r (p i)) :
    VG T r (∑ i ∈ u, p i) := by
  intro c
  simp only [Finset.sum_apply]
  exact Good.sum hs fun i hi => hp i hi c

theorem total {ι : Type} [Fintype ι] {p : TV (ι → Col α)}
    (hp : ∀ i : Hy ι, VG T r (p i)) :
    VG T r (∑ i, p i) :=
  sum (.const _) (fun i _ => hp i)

protected theorem left [Fintype α] {A : TV (Cube → Matrix α α ℂ)}
    (hp : VG T r' p) (h : ∀ c d : Hy α, GC T r (fun x => A x c d)) :
    VG T (r+r') (left A p) :=
  fun c => Good.sum (.const _) (fun d _ => (h c d).good.empty_mul (hp d))

theorem unit_left [Fintype α] {A : TV (Cube → Matrix α α ℂ)}
    (hp : VG T r p) (h : ∀ c d : Hy α, GC T 0 (fun x => A x c d)) :
    VG T r (left A p) :=
  (hp.left h).cast (.of_forall (zero_add _))

protected theorem partialOp (hp : VG T r p) (i : Hy Slot) :
    VG T r (partialOp i p) :=
  fun c => Age.good_dlin (hp c) i

protected theorem raise (hp : VG T r p) (i : Hy (Fin 4)) :
    VG T r (raise i p) :=
  fun c => (hp c).shift i

protected theorem pin (hp : VG T r p) : VG T r (pin p) := by
  refine fun c => (hp c).comp (u := face) ?_
  intro i
  rcases ev_or.mp (.of_forall (em (i = Slot.age))) with h|h
  · exact GoodReal.zero.cong (.of_ev (h.mono (fun h => by simp [face, h])))
  · exact (GoodReal.proj i).cong (.of_ev (h.mono (fun h => by simp [face, h])))

protected theorem anti (hp : VG T r p) : VG T r (anti p) :=
  fun c => Age.good_primitive (hp c)

theorem cancel (hp : VG T r p) : T.On (partialOp .age (anti p) = p) := by
  have h : T.On (∀ c x t, partialOp .age (anti p) x t c = p x t c) := by
    refine .of_all fun c => ?_
    obtain ⟨_, _, h⟩ := (hp c).1
    exact h.mono fun h x t => congrFun (congrFun (Age.primitive_cancel h) x) t
  exact h.mono fun h => funext fun x => funext fun t => funext fun c => h c x t

end VG

end Grade

/-! ### Picard correction

The reduced equation and contact condition:

* Interior: `∂age p + flight p = 0`.
* At age zero: `p + hit p = anchor`.

Here `flight` and `hit` are additive operators that raise the price by a
positive gap. Correct simultaneously: subtract both residuals, integrating
the first in age. After n corrections, each residual has gained n+1 gaps.
-/

structure Transport (α : Type) where
  anchor : Col α
  flight : Col α → Col α
  hit : Col α → Col α

namespace Transport
open scoped Ultra.LocalTactic

section Scalar

variable (S : Transport α)

def inside (p : Col α) : Col α :=
  partialOp .age p + S.flight p

def contact (p : Col α) : Col α :=
  pin (p + S.hit p - S.anchor)

def correction (p : Col α) : Col α :=
  anti (S.inside p) + S.contact p

def solve : ℕ → Col α
  | 0 => pin S.anchor
  | n + 1 => solve n - S.correction (solve n)

theorem inside_pin : S.inside (pin S.anchor) = S.flight (pin S.anchor) := by
  rw [inside, partialOp_pin, zero_add]

theorem contact_pin : S.contact (pin S.anchor) = pin (S.hit (pin S.anchor)) := by
  rw [contact, pin_sub, pin_add, pin_pin, add_sub_cancel_left]

def Sub (A : Col α → Col α) : Prop :=
  ∀ p q, A (p - q) = A p - A q

theorem inside_step (hf : Sub S.flight) (p)
    (h : partialOp .age (anti (S.inside p)) = S.inside p) :
    S.inside (p - S.correction p) = -S.flight (S.correction p) := by
  have e : partialOp .age (S.correction p) = S.inside p := by
    rw [correction, partialOp_add, h, contact, partialOp_pin, add_zero]
  rw [inside, partialOp_sub, e, inside, hf]
  abel

theorem contact_step (hf : Sub S.hit) (p) :
    S.contact (p - S.correction p) = -pin (S.hit (S.correction p)) := by
  have e : pin (S.correction p) = S.contact p := by
    rw [correction, pin_add, pin_anti, zero_add, contact, pin_pin]
  rw [contact, hf, pin_sub, pin_add, pin_sub, e, pin_sub, contact, pin_sub, pin_add]
  abel

end Scalar

/-- Quantitative hypotheses on the transport. -/
structure Earns (T : Test l) (r g : Hy ℝ) (S : TV (Transport α)) : Prop where
  nonneg : Ev (0 ≤ g)
  anchor : VG T r S.anchor
  flight_sub : T.On (Sub S.flight)
  hit_sub : T.On (Sub S.hit)
  flight {u : Hy ℝ} {p : TV (Col α)} :
    VG T u p → VG T (u+g) (S.flight p)
  hit {u : Hy ℝ} {p : TV (Col α)} :
    VG T u p → VG T (u+g) (S.hit p)

/-- Estimates at price r, gain g, residual price b. -/
def Accurate (T : Test l) (r g b : Hy ℝ) (S : TV (Transport α))
    (p : TV (Col α)) : Prop :=
  VG T r p ∧
  VG T (r+g) (p - pin S.anchor) ∧
  VG T b (S.inside p) ∧
  VG T b (S.contact p)

variable {S : TV (Transport α)} {g b : Hy ℝ}

theorem Earns.base (H : Earns T r g S) (hb : Ev (r+g=b)) :
    Accurate T r g b S (pin S.anchor) := by
  have hp := H.anchor.pin
  refine ⟨hp, VG.zero.cong (.of_forall (sub_self _).symm), ?_, ?_⟩
  · exact ((H.flight hp).cast hb).cong (.of_forall S.inside_pin.symm)
  · exact ((H.hit hp).pin.cast hb).cong (.of_forall S.contact_pin.symm)

theorem Earns.step (H : Earns T r g S)
    {p : TV (Col α)} {b' : Hy ℝ}
    (h : Accurate T r g b S p) (hb : Ev (r+g ≤ b)) (e : Ev (b+g = b')) :
    Accurate T r g b' S (p - S.correction p) := by
  obtain ⟨hp, hp', hi, hc⟩ := h
  have hd : VG T b (S.correction p) := hi.anti.add hc
  have hd' := hd.lower hb
  refine ⟨hp.sub (hd'.lower (H.nonneg.mono le_add_of_nonneg_right)), ?_, ?_, ?_⟩
  · exact (hp'.sub hd').cong (.of_forall (sub_right_comm ..))
  · exact ((H.flight hd).neg.cast e).cong ((H.flight_sub.and hi.cancel).mono
      fun h => (S.inside_step h.1 _ h.2).symm)
  · exact ((H.hit hd).pin.neg.cast e).cong (H.hit_sub.mono fun h => (S.contact_step h _).symm)

theorem Earns.accurate (H : Earns T r g S) (n : Hy ℕ) (hn : Std l n) :
    Accurate T r g (r + (n+1)*g) S (S.solve n) := by
  refine Local.induction (P := fun n => Accurate T r g (r + (n+1)*g) S (S.solve n)) ?_ ?_ ?_ n hn
  · show_local [T.loc]
  · simp only [solve]
    exact H.base (.of_forall (by simp))
  · intro j _ h
    simp only [solve]
    refine H.step h (H.nonneg.mono ?_) (.of_forall (by intro; push_cast; ring))
    intro _ hg
    exact add_le_add le_rfl (le_mul_of_one_le_left hg (le_add_of_nonneg_left (by positivity)))

end Transport

/-! ### The reduced operators -/

/-- Slow part of a conjugated derivative. It acts on ordinary variables,
raises tags, and has a zeroth-order part (slow phase derivative). -/
structure Direction where
  grad : Slot → Cube → ℂ
  tag : Fin 4 → Cube → ℂ
  phase : Cube → ℂ

namespace Direction

def act (d : Direction) (p : Col α) : Col α :=
  (∑ i, scale (d.grad i) (partialOp i p)) +
    (∑ j, scale (d.tag j) (raise j p)) + scale d.phase p

theorem act_sub (d : Direction) (p q : Col α) :
    d.act (p - q) = d.act p - d.act q := by
  simp only [act, partialOp_sub, raise_sub, scale_sub, Finset.sum_sub_distrib,
    ← add_sub_add_comm]

structure Grade (T : Test l) (r : Hy ℝ) (d : TV Direction) : Prop where
  grad (i : Hy Slot) : GC T r (d.grad i)
  tag (j : Hy (Fin 4)) : GC T r (d.tag j)
  phase : GC T r d.phase

theorem Grade.act {d : TV Direction} (h : Grade T r d)
    {p : TV (Col α)} (hp : VG T r' p) :
    VG T (r+r') (d.act p) := by
  unfold Direction.act
  exact .add (.add
    (.total (fun i => (h.grad i).scale (hp.partialOp i)))
    (.total (fun j => (h.tag j).scale (hp.raise j)))) (h.phase.scale hp)

theorem Grade.lower {d : TV Direction} (h : Grade T r d) (e : Ev (r' ≤ r)) :
    Grade T r' d :=
  ⟨fun i => (h.grad i).lower e, fun j => (h.tag j).lower e, h.phase.lower e⟩

def tick (H : ℂ) : Direction where
  grad i _ := if i = .age then H⁻¹ else 0
  tag _ _ := 0
  phase _ := 0

theorem tick_act (H : ℂ) (p : Col α) :
    (tick H).act p = scale (fun _ => H⁻¹) (partialOp .age p) := by
  funext x t
  simp [act, tick, scale, ite_smul]

theorem grade_tick {H : TV ℂ} (h : T.ok r H⁻¹) :
    Grade T r (tick H) :=
  ⟨fun _ => .const (.ite (fun _ => h) (fun _ => .zero)), fun _ => .zero, .zero⟩

end Direction

/-- Stencil at a point. The operator has principal part A, lower orders B,C.
For a cutoff in physical time, the commutator has coefficients m,b for the
first cutoff derivative and d for the second. All directly signed. -/
structure Lens (α : Type) where
  A : Fin 4 → Fin 4 → ℂ
  B : Fin 4 → Matrix α α ℂ
  C : Matrix α α ℂ
  m : Fin 4 → ℂ
  b : Matrix α α ℂ
  d : ℂ

def Lens.cross (L : Lens α) (i j : Fin 4) := L.A i j + L.A j i

/-- Cube formulas for soft field evolution. Observing coordinates are
(T,V,Y), indices 0 for T and 1 for V. Emission parameter t has derivative
indexed by `none`.

At a physical evaluation: `freq = t/h`, `R = h/t`, `slip = V/t`.
The remaining fast part of the conjugated derivative is multiplication
by `lam * freq` in V, by `lam * freq * slip` in t, and zero otherwise.
D is the normalized leading transport coefficient; for the commutator
we will use `ia` as normalizer. H is the ramp width.
-/
structure Frame (α : Type) where
  H : ℂ
  D : ℂ
  ia : ℂ
  lam : Cube → ℂ
  freq : Cube → ℂ
  R : Cube → ℂ
  slip : Cube → ℂ
  lens : Cube → Lens α
  dir : Option (Fin 4) → Direction

namespace Frame

section Operators

variable (F : Frame α)

def d (i : Fin 4) : Col α → Col α := (F.dir (some i)).act

theorem d_sub (i) (p q) : F.d i (p - q) = F.d i p - F.d i q :=
  Direction.act_sub ..

def front (j : Fin 4) (x : Cube) : ℂ :=
  F.lam x * (F.lens x).cross 1 j - if j = 0 then F.D else 0

variable [Fintype α]

def slow (p : Col α) : Col α :=
  (∑ i, ∑ j, scale (fun x => (F.lens x).A i j) (F.d i (F.d j p))) +
    (∑ i, left (fun x => (F.lens x).B i) (F.d i p)) +
    left (fun x => (F.lens x).C) p

/--
Interior error operator: the conjugated stencil, with output multiplied
by R for vertical normalization; remove the leading term D times slow
T derivative (thus `front`); then renormalize by H/D so the missing term
is precisely the age derivative.
-/
def flight (p : Col α) : Col α :=
  scale (fun _ => F.D⁻¹ * F.H)
    (scale F.R (F.slow p) +
     (∑ j, scale (F.front j) (F.d j p)) +
     scale F.lam (left (fun x => (F.lens x).B 1) p) +
     scale (fun x => F.lam x * F.lam x * ((F.lens x).A 1 1 * F.freq x)) p)

/--
Contact error operator. The contact terms come from differentiating
the emission integral with moving upper endpoint T; in a second
derivative in T, account for a t derivative too. Again normalize by
R, remove the leading term (now multiplication by D), normalize by
1/D.
-/
def hit (p : Col α) : Col α :=
  scale (fun _ => F.D⁻¹)
    (scale F.R
      ((∑ j, scale (fun x => (F.lens x).cross 0 j) (F.d j p)) +
       scale (fun x => (F.lens x).A 0 0) ((F.dir none).act p) +
       left (fun x => (F.lens x).B 0) p) +
     scale (fun x => F.front 0 x + F.lam x * (F.lens x).A 0 0 * F.slip x) p)

def transport (s : Col α) : Transport α :=
  ⟨scale (fun _ => F.D⁻¹) s, F.flight, F.hit⟩

theorem slow_sub (p q) : F.slow (p - q) = F.slow p - F.slow q := by
  simp only [slow, d_sub, scale_sub, left_sub, Finset.sum_sub_distrib,
    ← add_sub_add_comm]

theorem flight_sub : Transport.Sub F.flight := by
  intro p q
  simp only [flight, slow_sub, d_sub, scale_sub, left_sub, Finset.sum_sub_distrib,
    ← add_sub_add_comm]

theorem hit_sub : Transport.Sub F.hit := by
  intro p q
  simp only [hit, d_sub, scale_sub, Direction.act_sub, left_sub, Finset.sum_sub_distrib,
    ← add_sub_add_comm]

def leader (x : Cube) : ℂ :=
  F.ia⁻¹ * F.lam x * (F.lens x).m 1

def commLow (p : Col α) : Col α :=
  scale (fun x => F.ia⁻¹ * F.R x)
    ((∑ i, scale (fun x => (F.lens x).m i) (F.d i p)) + left (fun x => (F.lens x).b) p)

/-- Commutator symbol from one cutoff derivative, normalized by R/ia. -/
def commOne (p : Col α) : Col α :=
  F.commLow p + scale F.leader p

/-- Commutator symbol from two cutoff derivatives, normalized by R/(ia H). -/
def commTwo (p : Col α) : Col α :=
  scale (fun x => F.ia⁻¹ * (F.H⁻¹ * F.R x) * (F.lens x).d) p

end Operators

/-- Budget for the frame.

`front` is small even for j = 0, because D approximates
`lam * (A₁₀+A₀₁)`. A₁₁ itself has a full wavelength gain.
-/
structure Budget (T : Test l) (g : Hy ℝ) (F : TV (Frame α)) : Prop where
  gap : Ev (0 ≤ g)
  cap : Ev (g ≤ 1/8)
  H : T.ok g F.H
  Hinv : T.ok (-g) F.H⁻¹
  Dinv : T.ok 0 F.D⁻¹
  iainv : T.ok 0 F.ia⁻¹
  lam : GC T 0 F.lam
  freq : GC T (-1) F.freq
  R : GC T (3/4) F.R
  slip : GC T g F.slip
  dir (i : Hy (Option (Fin 4))) : Direction.Grade T (-1/8) (F.dir i)
  dir_zero : Direction.Grade T (-g) (F.dir (some 0))
  A (i j : Hy (Fin 4)) : GC T 0 (fun x => (F.lens x).A i j)
  B (i : Hy (Fin 4)) (c d : Hy α) : GC T 0 (fun x => (F.lens x).B i c d)
  C (c d : Hy α) : GC T 0 (fun x => (F.lens x).C c d)
  m (i : Hy (Fin 4)) : GC T 0 (fun x => (F.lens x).m i)
  b (c d : Hy α) : GC T 0 (fun x => (F.lens x).b c d)
  d0 : GC T 0 (fun x => (F.lens x).d)
  front (j : Hy (Fin 4)) : Ev (j ≠ 0) → GC T (1/8) (F.front j)
  front_zero : GC T g (F.front 0)
  vv : GC T 1 (fun x => (F.lens x).A 1 1)

namespace Budget

variable {g : Hy ℝ} {F : TV (Frame α)} (b : Budget T g F) {p : TV (Col α)}

include b

protected theorem d (hp : VG T r p) (i : Hy (Fin 4)) :
    VG T (-1/8+r) (F.d i p) :=
  (b.dir (some i)).act hp

theorem front_d (hp : VG T r p) (i : Hy (Fin 4)) :
    VG T r (scale (F.front i) (F.d i p)) := by
  rcases ev_or.mp (.of_forall (em (i = 0))) with h|h
  · have h₀ : VG T r (scale (F.front 0) (F.d 0 p)) :=
      (b.front_zero.scale (b.dir_zero.act hp)).cast (.of_forall (by intro; abel))
    exact h₀.cong ((Test.On.of_ev h).mono fun h => by simp only [h])
  · exact ((b.front i h).scale (b.d hp i)).cast (.of_forall (by intro; ring))

protected theorem leader : GC T 0 F.leader :=
  ((GC.const b.iainv).mul_unit b.lam).mul_unit (b.m 1)

protected theorem commTwo (hp : VG T r p) :
    VG T (r+g) (F.commTwo p) := by
  have h := (GC.const b.iainv).unit_mul ((GC.const b.Hinv).mul b.R)
  exact ((h.mul_unit b.d0).scale hp).lower (b.cap.mono fun _ => by linarith)

variable [Fintype α]

protected theorem slow (hp : VG T r p) :
    VG T (-1/8+(-1/8+r)) (F.slow p) := by
  unfold Frame.slow
  refine .add (.add (.total fun i => .total fun j =>
    (b.A i j).unit_scale (b.d (b.d hp j) i)) (.total ?_)) ?_
  · exact fun i => ((b.d hp i).unit_left (b.B i)).lower (.of_forall (by intro; linarith))
  · exact (hp.unit_left b.C).lower (.of_forall (by intro; linarith))

protected theorem flight (hp : VG T r p) :
    VG T (r+g) (F.flight p) := by
  unfold Frame.flight
  refine ((GC.const (b.Dinv.unit_mul b.H)).scale (r' := r) ?_).cast (.of_forall (add_comm ..))
  refine .add (.add (.add ?_ (.total (b.front_d hp))) ?_) ?_
  · exact (b.R.scale (b.slow hp)).lower (.of_forall (by intro; linarith))
  · exact b.lam.unit_scale (hp.unit_left (b.B 1))
  · have h := (b.vv.mul b.freq).cast (.of_forall (add_neg_cancel 1))
    exact ((b.lam.mul_unit b.lam).mul_unit h).unit_scale hp

protected theorem hit (hp : VG T r p) :
    VG T (r+g) (F.hit p) := by
  unfold Frame.hit
  refine (GC.const b.Dinv).unit_scale (.add ?_ ?_)
  · refine (b.R.scale (r' := -1/8+r) ?_).lower (b.cap.mono fun _ => by linarith)
    refine .add (.add (.total ?_) ?_) ?_
    · exact fun j => ((b.A 0 j).add (b.A j 0)).unit_scale (b.d hp j)
    · exact (b.A 0 0).unit_scale ((b.dir none).act hp)
    · exact (hp.unit_left (b.B 0)).lower (.of_forall (by intro; linarith))
  · have h := b.front_zero.add ((b.lam.mul_unit (b.A 0 0)).unit_mul b.slip)
    exact (h.scale hp).cast (.of_forall (add_comm ..))

theorem earns {s : TV (Col α)} (hs : VG T r s) :
    Transport.Earns T r g (F.transport s) where
  nonneg := b.gap
  anchor := (GC.const b.Dinv).unit_scale hs
  flight_sub := .of_forall F.flight_sub
  hit_sub := .of_forall F.hit_sub
  flight := b.flight
  hit := b.hit

protected theorem commLow (hp : VG T r p) :
    VG T (r+g) (F.commLow p) := by
  unfold Frame.commLow
  refine (((GC.const b.iainv).unit_mul b.R).scale (r' := -1/8+r) ?_).lower
    (b.cap.mono fun _ => by linarith)
  refine .add (.total (fun i => (b.m i).unit_scale (b.d hp i))) ?_
  exact (hp.unit_left b.b).lower (.of_forall (by intro; linarith))

protected theorem commOne (hp : VG T r p) :
    VG T r (F.commOne p) :=
  ((b.commLow hp).lower (b.gap.mono le_add_of_nonneg_right)).add (b.leader.unit_scale hp)

theorem commOne_gap (hp : VG T r p) {q : TV (Col α)}
    (hq : VG T (r+g) (p - q)) {z : TV ℂ} (hz : T.ok 0 z)
    (hd : GC T g (fun x => F.leader x - z)) :
    VG T (r+g) (F.commOne p - scale (fun _ => z) q) := by
  have hp' := (hd.scale hp).cast (.of_forall (add_comm ..))
  refine (((b.commLow hp).add hp').add ((GC.const hz).unit_scale hq)).cong (.of_forall ?_)
  intro _ _
  funext x t
  simp only [Frame.commOne, scale, Pi.add_apply, Pi.sub_apply, sub_smul, smul_sub]
  abel

/-- Leading output: to leading order the second commutator symbol is
negligible, the first acts on the input by a scalar only. -/
theorem leading {s s₀ : TV (Col α)}
    (hs : VG T r s) (hs₀ : VG T (r+g) (s - s₀))
    {z : TV ℂ} (hz : T.ok 0 z) (hd : GC T g (fun x => F.leader x - z))
    {n : Hy ℕ} (hn : Std l n) :
    VG T (r+g)
      (F.commOne ((F.transport s).solve n) - scale (fun _ => z * F.D⁻¹) (pin s₀)) ∧
    VG T (r+g) (F.commTwo ((F.transport s).solve n)) := by
  obtain ⟨hp, hp', _⟩ := (b.earns hs).accurate n hn
  have hq : VG T (r+g)
      ((F.transport s).solve n - scale (fun _ => F.D⁻¹) (pin s₀)) := by
    refine (hp'.add ((GC.const b.Dinv).unit_scale hs₀.pin)).cong (.of_forall ?_)
    intro _ _
    rw [pin_sub, scale_sub]
    exact sub_add_sub_cancel ..
  refine ⟨(b.commOne_gap hp hq hz hd).cong (.of_forall ?_), b.commTwo hp⟩
  intro _ _
  funext x t
  simp only [scale, Pi.sub_apply, mul_smul]

end Budget

end Frame

/-! ### Compatibility with jets

Here we verify in ordinary algebra that the reduced operators indeed
give the right jet contractions, both interior and boundary. We use a
common pattern for the fast phase and moving endpoint corrections.
-/

abbrev Table (α : Type) :=
  (((α → ℂ) × (Fin 4 → α → ℂ)) × (Fin 4 → Fin 4 → α → ℂ))

/-- Edge correction in a slot k: value, derivatives, and an extra term
for the kk entry. -/
def rim (k : Fin 4) (v : α → ℂ) (w : Fin 4 → α → ℂ) (z : α → ℂ) :
    Table α :=
  ((0, fun i => if i = k then v else 0),
    fun i j => (if i = k then w j else 0) + (if j = k then w i else 0) +
      (if i = k then (if j = k then z else 0) else 0))

theorem rim_smul (k) (a : ℂ) (v : α → ℂ) (w z) :
    a • rim k v w z = rim k (a • v) (a • w) (a • z) := by
  simp [rim, Pi.smul_def, smul_add, smul_ite]

def carrier (vert : ℂ) (J : Table α) : Table α :=
  J + vert • rim 1 J.1.1 J.1.2 (vert • J.1.1)

variable [Fintype α]

namespace Lens

variable (L : Lens α)

def res (J : Table α) : α → ℂ :=
  (∑ i, ∑ j, L.A i j • J.2 i j) +
  ((∑ i, L.B i *ᵥ J.1.2 i) + L.C *ᵥ J.1.1)

def com (J : Table α) : α → ℂ :=
  (∑ i, L.m i • J.1.2 i) + L.b *ᵥ J.1.1

theorem res_add (J K) : L.res (J + K) = L.res J + L.res K := by
  simp only [res, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    Prod.fst_add, Matrix.mulVec_add]
  abel

theorem com_add (J K) : L.com (J + K) = L.com J + L.com K := by
  simp only [com, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    Matrix.mulVec_add]
  abel

theorem res_smul (z : ℂ) (J) : L.res (z • J) = z • L.res J := by
  simp only [res, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst,
    Matrix.mulVec_smul, smul_add, Finset.smul_sum, smul_comm z]

theorem com_smul (z : ℂ) (J) : L.com (z • J) = z • L.com J := by
  simp only [com, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst,
    Matrix.mulVec_smul, smul_add, Finset.smul_sum, smul_comm z]

theorem com_rim (k v w z) :
    L.com (rim k v w z) = L.m k • v := by
  simp [com, rim, smul_ite]

theorem res_rim (k v w z) :
    L.res (rim k v w z) =
    (∑ j, L.cross k j • w j) + L.A k k • z + L.B k *ᵥ v := by
  simp [res, rim, smul_add, smul_ite, apply_ite (Matrix.mulVec _), Finset.sum_add_distrib,
    cross, add_smul]

end Lens

namespace Frame

section

variable (F : Frame α) (p : Col α) (x : Cube) (t : Tags)

def vert := F.lam x * F.freq x

def table : Table α :=
  ((p x t, fun i => F.d i p x t), fun i j => F.d i (F.d j p) x t)

/-- Jet inside: slow jet corrected for the fast vertical phase. -/
def hot : Table α :=
  carrier (F.vert x) (F.table p x t)

/-- Extra jet at the upper endpoint. -/
def edge : Table α :=
  rim 0 (p x t) (F.hot p x t).1.2
    ((F.dir none).act p x t + (F.vert x * F.slip x) • p x t)

theorem slow_eval :
    F.slow p x t = (F.lens x).res (F.table p x t) := by
  simp only [slow, Pi.add_apply, Finset.sum_apply, scale, left, Lens.res, table, add_assoc]

omit [Fintype α] in
theorem front_sum :
    (∑ j, F.front j x • F.d j p x t) =
      F.lam x • (∑ j, (F.lens x).cross 1 j • F.d j p x t) - F.D • F.d 0 p x t := by
  simp [front, sub_smul, mul_smul, ite_smul, Finset.sum_sub_distrib, Finset.smul_sum]

end

/-- Identities needed to use the reduced symbols at a point. -/
structure Compatible (F : Frame α) (x : Cube) : Prop where
  tick : F.dir (some 0) = Direction.tick F.H
  H : F.H ≠ 0
  D : F.D ≠ 0
  ia : F.ia ≠ 0
  freq : F.freq x * F.R x = 1

namespace Compatible

variable {F : Frame α} {x : Cube} (h : Compatible F x) (s p : Col α) (t : Tags)

include h

omit [Fintype α] in
theorem zero_dir : F.d 0 p x t = F.H⁻¹ • partialOp .age p x t := by
  rw [d, h.tick, Direction.tick_act]; rfl

theorem hot_res :
    (F.lens x).res (F.hot p x t) =
    (F.freq x * F.D * F.H⁻¹) • (F.transport s).inside p x t := by
  rw [hot, carrier, Lens.res_add, Lens.res_smul, Lens.res_rim]
  simp only [Transport.inside, transport, flight, Pi.add_apply, Finset.sum_apply,
    scale, left, slow_eval, front_sum, h.zero_dir, vert, table]
  have cancel : F.freq x * F.D * F.H⁻¹ * (F.D⁻¹ * F.H) = F.freq x := by
    field_simp [h.D, h.H]
  rw [smul_add (F.freq x * F.D * F.H⁻¹), smul_smul _ (F.D⁻¹ * F.H), cancel]
  have h₁ : F.freq x * (F.lam x * F.lam x * ((F.lens x).A 1 1 * F.freq x)) =
      F.lam x * F.freq x * ((F.lens x).A 1 1 * (F.lam x * F.freq x)) := by ring
  simp only [smul_add, smul_sub, smul_smul, h.freq, one_smul, h₁,
    mul_comm (F.freq x) (F.lam x)]
  rw [mul_assoc (F.freq x) F.D]
  abel

theorem edge_res (e : face x = x) :
    (F.lens x).res (F.edge p x t) =
    F.freq x • (s x t + F.D • (F.transport s).contact p x t) := by
  rw [edge, Lens.res_rim]
  simp only [hot, carrier, table, rim, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_add, smul_ite, smul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have sym : (F.lens x).cross 1 0 = (F.lens x).cross 0 1 := add_comm ..
  simp only [Transport.contact, pin, e, Pi.sub_apply, Pi.add_apply, transport,
    hit, scale, Finset.sum_apply, left, front, ite_true, sym, vert]
  rw [smul_sub, smul_add F.D, smul_inv_smul₀ h.D, smul_inv_smul₀ h.D,
    smul_sub, add_sub_cancel, smul_add (F.freq x), smul_add (F.freq x),
    smul_smul _ (F.R x), h.freq, one_smul, add_smul, sub_smul,
    smul_add (F.freq x), smul_sub]
  have h₁ : F.freq x * (F.lam x * (F.lens x).cross 0 1) =
      (F.lens x).cross 0 1 * (F.lam x * F.freq x) := by ring
  have h₂ : F.freq x * (F.lam x * (F.lens x).A 0 0 * F.slip x) =
      (F.lens x).A 0 0 * (F.lam x * F.freq x * F.slip x) := by ring
  simp only [smul_smul, h₁, h₂]
  abel

theorem hot_com :
    (F.lens x).com (F.hot p x t) =
    (F.freq x * F.ia) • F.commOne p x t := by
  rw [hot, carrier, Lens.com_add, Lens.com_smul, Lens.com_rim]
  simp only [Lens.com, table, commOne, commLow, scale, Pi.add_apply, Finset.sum_apply,
    left, leader, vert]
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  rw [mul_comm (F.lam x) (F.freq x)]
  simp only [mul_assoc, mul_inv_cancel_left₀ h.ia, h.freq, one_smul]

omit [Fintype α] in
theorem hot_two :
    (F.lens x).d • p x t =
    (F.freq x * F.H * F.ia) • F.commTwo p x t := by
  rw [commTwo, scale, smul_smul]
  simp only [mul_assoc, mul_inv_cancel_left₀ h.ia, mul_inv_cancel_left₀ h.H]
  rw [← mul_assoc, h.freq, one_mul]

end Compatible

end Frame

end

open SmoothBranching.Extensions

open _root_.Filter MeasureTheory Tagged Ultra
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

/-! ### Emission integral with moving endpoint -/

abbrev TimeIndex := Option (Fin 4)
abbrev Times := TimeIndex → ℝ
abbrev Point4 := Fin 4 → ℝ

def atTime (q : Point4) (t : ℝ) : Times
  | none => t
  | some i => q i

def move (q : Point4) (u : ℝ) := atTime q (q 0 + u)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate over emission times from T−1 to T. -/
def trail (g : Times → E) (q : Point4) : E :=
  ∫ u in Set.Icc (-1 : ℝ) 0, g (move q u)

theorem trail_congr {g h : Times → E} {q}
    (e : ∀ t, g (atTime q t) = h (atTime q t)) :
    trail g q = trail h q :=
  integral_congr_ae (.of_forall (fun u => e (q 0 + u)))

theorem move_cd : ContDiff ℝ ∞ (Function.uncurry move) := by
  refine contDiff_pi.mpr ?_
  intro i
  cases i with
  | none =>
    exact ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).add contDiff_snd
  | some i =>
    exact (contDiff_apply ℝ ℝ i).comp contDiff_fst

theorem move_right (q : Point4) : ContDiff ℝ ∞ (move q) :=
  move_cd.comp (contDiff_const.prodMk contDiff_id)

theorem move_left (u : ℝ) : ContDiff ℝ ∞ (move · u) :=
  move_cd.comp (contDiff_id.prodMk contDiff_const)

theorem smooth_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → E} (hg : ContDiff ℝ ∞ g) (i) :
    ContDiff ℝ ∞ (pd i g) :=
  hg.pd _ (by simp)

section

variable {q : Point4} {f : Times → E}

theorem trail_dead (h : ∀ u ∈ Set.Icc (-1 : ℝ) 0, f =ᶠ[𝓝 (move q u)] 0) :
    trail f =ᶠ[𝓝 q] 0 := by
  have e : ∀ᶠ z in 𝓝 q, ∀ u ∈ Set.Icc (-1 : ℝ) 0, f (move z u) = 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (h u hu).comp_tendsto (move_cd.continuous.continuousAt (x := (q, u)))
  exact e.mono fun _ hz => setIntegral_eq_zero_of_forall_eq_zero hz

theorem trail_full (h : ∀ u ∉ Set.Icc (-1 : ℝ) 0, f (move q u) = 0) :
    trail f q = ∫ t, f (atTime q t) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero h).trans
    ((measurePreserving_add_left volume (q 0)).integral_comp
      (Homeomorph.addLeft (q 0)).measurableEmbedding (fun t => f (atTime q t)))

end

variable {g : Times → E}

theorem trail_cd (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (trail g) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_setIntegral_compact isCompact_Icc
      (fun _ _ => (hg.comp move_cd).contDiffAt) (by simp)

omit [NormedSpace ℝ E] in
theorem trail_integrable (hg : Continuous g) (q) :
    Integrable (fun u => g (move q u)) (volume.restrict (Set.Icc (-1 : ℝ) 0)) :=
  (hg.comp (move_right q).continuous).continuousOn.integrableOn_compact isCompact_Icc

theorem pd_move (hg : ContDiff ℝ ∞ g) (i q u) :
    pd i (fun q => g (move q u)) q =
      pd (some i) g (move q u) + if i = 0 then pd none g (move q u) else 0 := by
  have hd := (move_left u).contDiffAt (x := q) |>.differentiableAt (by simp)
  have he : pd i (move · u) q =
      Pi.single (some i) 1 + if i = 0 then Pi.single none 1 else 0 := by
    funext j
    rw [← pd_apply hd j]
    cases j with
    | none =>
      by_cases hi : i = 0 <;> simp [move, atTime, pd_add_const, pd_proj, hi, eq_comm]
    | some j =>
      by_cases hi : i = 0 <;> simp [move, atTime, pd_proj, hi, Pi.single_apply]
  rw [pd_fun_comp (hg.contDiffAt.differentiableAt (by simp)) hd, he, map_add]
  split
  · rfl
  · rw [map_zero]; rfl

theorem deriv_move (hg : ContDiff ℝ ∞ g) (q u) :
    HasDerivAt (fun u => g (move q u)) (pd none g (move q u)) u := by
  let v : Times := Pi.single none 1
  have hd : HasDerivAt (move q) v u := by
    have e : move q = fun z => move q 0 + z • v := by
      funext z i
      cases i <;> simp [move, atTime, v]
    rw [e]
    simpa only [one_smul] using ((hasDerivAt_id' u).smul_const v).const_add (move q 0)
  exact (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hd

variable [CompleteSpace E]

theorem trail_ftc (hg : ContDiff ℝ ∞ g) (q) :
    trail (pd none g) q = g (move q 0) - g (move q (-1)) := by
  rw [trail, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => deriv_move hg q u)
    (((smooth_deriv hg none).comp (move_right q)).continuous.intervalIntegrable ..)

theorem trail_pd (hg : ContDiff ℝ ∞ g) (i q) :
    pd i (trail g) q =
      trail (pd (some i) g) q + if i = 0 then g (move q 0) - g (move q (-1)) else 0 := by
  rw [← trail_ftc hg q]
  unfold trail
  rw [pd_setIntegral_compact isCompact_Icc]
  · simp only [pd_move hg]
    split
    · exact integral_add
        (trail_integrable (smooth_deriv hg _).continuous q)
        (trail_integrable (smooth_deriv hg _).continuous q)
    · simp only [add_zero]
  · exact fun _ _ => ((hg.comp move_cd).contDiffAt.of_le (by simp))

theorem trail_pd_upper (hg : ContDiff ℝ ∞ g) {q}
    (hz : g =ᶠ[𝓝 (move q (-1))] 0) (i) :
    pd i (trail g) =ᶠ[𝓝 q]
      fun z => trail (pd (some i) g) z + if i = 0 then g (move z 0) else 0 := by
  filter_upwards [(move_left (-1)).continuous.continuousAt.eventually hz] with z hz
  rw [trail_pd hg, hz, Pi.zero_apply, sub_zero]

theorem trail_second (hg : ContDiff ℝ ∞ g) {q}
    (hz : g =ᶠ[𝓝 (move q (-1))] 0) (i j) :
    pd i (pd j (trail g)) q =
      trail (pd (some i) (pd (some j) g)) q +
      ((if i = 0 then pd (some j) g (move q 0) else 0) +
       (if j = 0 then pd (some i) g (move q 0) else 0) +
       (if i = 0 then (if j = 0 then pd none g (move q 0) else 0) else 0)) := by
  have hd := smooth_deriv hg (some j)
  have hz' : pd (some j) g =ᶠ[𝓝 (move q (-1))] 0 := by
    filter_upwards [hz.pd (some j)] with x hx
    exact hx.trans pd_zero
  rw [((trail_pd_upper hg hz j).pd i).self_of_nhds]
  by_cases hj : j = 0
  · simp only [ite_eq_left hj]
    rw [pd_fun_add (g := fun z => g (move z 0))
        ((trail_cd hd).contDiffAt.differentiableAt (by simp))
        ((hg.comp (move_left 0)).contDiffAt.differentiableAt (by simp)),
      pd_move hg, (trail_pd_upper hd hz' i).self_of_nhds]
    simp [add_assoc]
  · simpa [hj] using (trail_pd_upper hd hz' i).self_of_nhds

end

variable {α : Type} [Fintype α]

def jet (g : Point4 → α → ℂ) (q : Point4) : Table α :=
  ((g q, fun i => pd i g q), fun i j => pd i (pd j g) q)

def innerJet (g : Times → α → ℂ) (y : Times) : Table α :=
  ((g y, fun i => pd (some i) g y), fun i j => pd (some i) (pd (some j) g) y)

def rimJet (g : Times → α → ℂ) (y : Times) : Table α :=
  rim 0 (g y) (fun i => pd (some i) g y) (pd none g y)

theorem trail_map {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : Times → E} (hg : Continuous g)
    (L : E → F) (add : ∀ x y, L (x+y) = L x + L y)
    (smul : ∀ (z : ℝ) x, L (z • x) = z • L x) (q) :
    L (trail g q) = trail (fun y => L (g y)) q := by
  let l : E →ₗ[ℝ] F := ⟨⟨L, add⟩, smul⟩
  let := FiniteDimensional.complete ℝ E
  exact (l.toContinuousLinearMap.integral_comp_comm (trail_integrable hg q)).symm

variable {g : Times → α → ℂ} {q : Point4}

theorem continuous_innerJet (hg : ContDiff ℝ ∞ g) : Continuous (innerJet g) := by
  unfold innerJet
  exact (hg.continuous.prodMk (continuous_pi fun i =>
    (smooth_deriv hg _).continuous)).prodMk (continuous_pi fun i =>
    continuous_pi fun j => (smooth_deriv (smooth_deriv hg _) _).continuous)

theorem trail_jet (hg : ContDiff ℝ ∞ g) (hz : g =ᶠ[𝓝 (move q (-1))] 0) :
    jet (trail g) q = trail (innerJet g) q + rimJet g (move q 0) := by
  have P := trail_map (F := α → ℂ) (continuous_innerJet hg)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · have e : (trail (innerJet g) q).1.1 = trail g q :=
      P (fun J => J.1.1) (fun _ _ => rfl) (fun _ _ => rfl) q
    simp only [Prod.fst_add, jet, e, rimJet, rim, add_zero]
  · funext i
    have e : (trail (innerJet g) q).1.2 i = trail (pd (some i) g) q :=
      P (fun J => J.1.2 i) (fun _ _ => rfl) (fun _ _ => rfl) q
    rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, e]
    exact (trail_pd_upper hg hz i).self_of_nhds
  · funext i j
    have e : (trail (innerJet g) q).2 i j = trail (pd (some i) (pd (some j) g)) q :=
      P (fun J => J.2 i j) (fun _ _ => rfl) (fun _ _ => rfl) q
    rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, e]
    exact trail_second hg hz i j

theorem dead_jet {y} (hz : g =ᶠ[𝓝 y] 0) :
    innerJet g y = 0 ∧ rimJet g y = 0 := by
  have h (i) : pd i g =ᶠ[𝓝 y] 0 := by
    filter_upwards [hz.pd i] with z hz
    exact hz.trans pd_zero
  have h0 : g y = 0 := hz.self_of_nhds
  have h1 (i) : pd i g y = 0 := (h i).self_of_nhds
  have h2 (i j) : pd i (pd j g) y = 0 := ((h j).pd i).self_of_nhds.trans pd_zero
  simp only [innerJet, rimJet, rim, h0, h1, h2, ite_self, add_zero]
  exact ⟨rfl, rfl⟩

theorem trail_res (L : Lens α)
    (hg : ContDiff ℝ ∞ g) (hz : g =ᶠ[𝓝 (move q (-1))] 0) :
    L.res (jet (trail g) q) =
      trail (fun y => L.res (innerJet g y)) q + L.res (rimJet g (move q 0)) := by
  rw [trail_jet hg hz, L.res_add,
    trail_map (continuous_innerJet hg) _ L.res_add]
  intro z J
  rw [← Complex.coe_smul, L.res_smul, Complex.coe_smul]

theorem trail_com (L : Lens α)
    (hg : ContDiff ℝ ∞ g) (hz : g =ᶠ[𝓝 (move q (-1))] 0) (ht : g =ᶠ[𝓝 (move q 0)] 0) :
    L.com (jet (trail g) q) = trail (fun y => L.com (innerJet g y)) q := by
  rw [trail_jet hg hz, (dead_jet ht).2, add_zero]
  refine trail_map (continuous_innerJet hg) _ L.com_add ?_ _
  intro z J
  rw [← Complex.coe_smul, L.com_smul, Complex.coe_smul]

/-! ### Ray substitution -/

def Form (p : Col α) : Prop :=
  ∀ c, ∃ d, Shape d Finset.univ (fun x t => p x t c)

structure Ready (F : Frame α) (p : Col α) : Prop where
  form : Form p
  d (i) : Form (F.d i p)

omit [Fintype α] in
theorem VG.form {l : ℕ} {T : Test l} {r} {p : TV (Col α)} (h : VG T r p) :
    T.On (Form p) := by
  refine .of_all fun c => ?_
  obtain ⟨_, _, h⟩ := (h c).1
  exact h.mono fun h => ⟨_, h⟩

omit [Fintype α] in
theorem Frame.Budget.ready {l : ℕ} {T : Test l} {r g} {F : TV (Frame α)}
    (h : Budget T g F) {p : TV (Col α)} (hp : VG T r p) :
    T.On (Ready F p) := by
  have hd : T.On (∀ i, Form (F.d i p)) := .of_all fun i => (h.d hp i).form
  exact (hp.form.and hd).mono fun e => ⟨e.1, e.2⟩

/-- Substitution for one ray term in the soft field. -/
structure Ray where
  arg : Times → Cube
  tags : Times → Tags
  wave : Times → ℂ

def Ray.sample (R : Ray) (p : Col α) (y : Times) : α → ℂ :=
  R.wave y • p (R.arg y) (R.tags y)

/-- The fast part in the conjugation. -/
def Frame.fast (F : Frame α) (x : Cube) : TimeIndex → ℂ
  | some i => if i = 1 then F.vert x else 0
  | none => F.vert x * F.slip x

namespace Ray

/-- Pointwise chain rule hypotheses, away from t=0 only. -/
structure Flash (R : Ray) (F : Frame α) (y : Times) : Prop where
  compat : F.Compatible (R.arg y)
  arg : ContDiffAt ℝ ∞ R.arg y
  tags (i n) : ContDiffAt ℝ ∞ (fun y => R.tags y i n) y
  wave : ContDiffAt ℝ ∞ R.wave y
  grad (k i) : (pd k R.arg y i : ℂ) = (F.dir k).grad i (R.arg y)
  shift (k i n) :
    pd k (fun y => R.tags y i n) y = (F.dir k).tag i (R.arg y) * R.tags y i (n+1)
  phase (k) :
    pd k R.wave y = R.wave y * ((F.dir k).phase (R.arg y) + F.fast (R.arg y) k)

structure Tracks (R : Ray) (F : Frame α) : Prop where
  flash {y : Times} : y none ≠ 0 → R.Flash F y
  quiet {y : Times} : y none = 0 → ∀ᶠ z in 𝓝 y, ∀ n, R.tags z 0 n = 0
  zero {y : Times} : y none = 0 → F.freq (R.arg y) = 0
  vertical : ∃ c : ℂ, ∀ y, F.vert (R.arg y) = c * (y none : ℂ)
  face (q : Point4) : face (R.arg (move q 0)) = R.arg (move q 0)

variable {R : Ray} {F : Frame α} {y : Times} {p : Col α}

theorem Flash.smooth (h : R.Flash F y) (hp : Form p) :
    ContDiffAt ℝ ∞ (R.sample p) y := by
  unfold sample
  refine h.wave.smul (contDiffAt_pi.mpr fun c => ?_)
  obtain ⟨_, hc⟩ := hp c
  exact hc.contDiffAt h.arg (fun i _ n _ => h.tags i n)

theorem Flash.pd_sample (h : R.Flash F y) (hp : Form p) (k) :
    pd k (R.sample p) y =
    R.sample ((F.dir k).act p) y + F.fast (R.arg y) k • R.sample p y := by
  funext c
  rw [← pd_apply ((h.smooth hp).differentiableAt (by simp))]
  obtain ⟨d, hc⟩ := hp c
  have hx := h.arg.differentiableAt (by simp)
  have ht : ∀ i ∈ Finset.univ, ∀ n < d, DifferentiableAt ℝ (fun y => R.tags y i n) y :=
    fun i _ n _ => (h.tags i n).differentiableAt (by simp)
  simp only [sample, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  rw [pd_fun_mul (h.wave.differentiableAt (by simp)) (hc.differentiableAt hx ht),
    h.phase, hc.pd_shift hx ht (b := fun i => (F.dir k).tag i (R.arg y))
      (fun i _ n _ => h.shift k i n)]
  simp only [h.grad, Direction.act, Pi.add_apply, Finset.sum_apply, scale, Pi.smul_apply,
    smul_eq_mul, partialOp, Age.dlin_eq _ hc, raise]
  ring

namespace Tracks

variable (H : R.Tracks F)

include H

omit [Fintype α] in
theorem dead (hp : Form p) (hy : y none = 0) :
    R.sample p =ᶠ[𝓝 y] 0 := by
  filter_upwards [H.quiet hy] with z hz
  suffices h : p (R.arg z) (R.tags z) = 0 by rw [sample, h, smul_zero, Pi.zero_apply]
  funext c
  obtain ⟨_, hc⟩ := hp c
  exact hc.vanish (Finset.mem_univ 0) _ (fun n _ => hz n)

theorem smooth (hp : Form p) : ContDiff ℝ ∞ (R.sample p) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y none = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (H.dead hp hy)
  · exact (H.flash hy).smooth hp

omit [Fintype α] in
theorem vertical_const (i j : Fin 4) (y : Times) :
    DifferentiableAt ℝ (fun y => F.fast (R.arg y) (some j)) y ∧
    pd (some i) (fun y => F.fast (R.arg y) (some j)) y = 0 := by
  obtain ⟨c, e⟩ := H.vertical
  simp only [Frame.fast, e]
  split
  · have h : DifferentiableAt ℝ (fun t : ℝ => c * (t : ℂ)) (y none) :=
      Complex.ofRealCLM.differentiableAt.const_mul _
    have h' : DifferentiableAt ℝ (fun z : Times => z none) y := by fun_prop
    refine ⟨h.comp (f := fun z : Times => z none) y h', ?_⟩
    refine Eq.trans (pd_fun_comp (f := fun z : Times => z none)
      (g := fun t : ℝ => c * (t : ℂ)) h h') ?_
    rw [pd_proj, ite_eq_right (by simp), map_zero]
  · exact ⟨differentiableAt_const _, pd_const _⟩

theorem second (hp : Ready F p) (hy : y none ≠ 0) (i j : Fin 4) :
    pd (some i) (pd (some j) (R.sample p)) y =
      pd (some i) (R.sample (F.d j p)) y +
      F.fast (R.arg y) (some j) • pd (some i) (R.sample p) y := by
  let z (y : Times) := F.fast (R.arg y) (some j)
  have e : pd (some j) (R.sample p) =ᶠ[𝓝 y]
      fun y => R.sample (F.d j p) y + z y • R.sample p y :=
    ((continuous_apply none).continuousAt.eventually_ne hy).mono fun y hy =>
      (H.flash hy).pd_sample hp.form _
  have ff := H.flash hy
  obtain ⟨hz, hz0⟩ := H.vertical_const i j y
  have hd := (ff.smooth hp.form).differentiableAt (by simp)
  have prod : pd (some i) (fun y => z y • R.sample p y) y =
      pd (some i) z y • R.sample p y + z y • pd (some i) (R.sample p) y :=
    pd_bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hz hd
  change pd (some i) z y = 0 at hz0
  rw [(e.pd _).self_of_nhds, pd_fun_add, prod, hz0, zero_smul, zero_add]
  · exact (ff.smooth (hp.d j)).differentiableAt (by simp)
  · exact hz.smul hd

theorem hot (hp : Ready F p) (hy : y none ≠ 0) :
    innerJet (R.sample p) y = R.wave y • F.hot p (R.arg y) (R.tags y) := by
  have ff := H.flash hy
  unfold innerJet Frame.hot carrier rim Frame.table
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [Prod.smul_fst, Prod.fst_add, smul_zero, add_zero]
    rfl
  · funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.smul_apply, Pi.add_apply]
    rw [ff.pd_sample hp.form]
    simp only [Frame.fast, sample, smul_add, Frame.d, smul_comm (R.wave y),
      ite_smul, zero_smul, smul_ite, smul_zero]
  · funext i j
    simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply]
    rw [H.second hp hy, ff.pd_sample (hp.d j), ff.pd_sample hp.form]
    simp only [Frame.fast, sample, smul_add, Frame.d, smul_comm (R.wave y),
      ite_smul, zero_smul, smul_ite, smul_zero]
    simp only [add_assoc]

theorem edge (hp : Ready F p) (hy : y none ≠ 0) :
    rimJet (R.sample p) y = R.wave y • F.edge p (R.arg y) (R.tags y) := by
  have hd : (fun i => pd (some i) (R.sample p) y) =
      R.wave y • (F.hot p (R.arg y) (R.tags y)).1.2 :=
    congrArg (fun J : Table α => J.1.2) (H.hot hp hy)
  rw [rimJet, hd, Frame.edge, rim_smul, (H.flash hy).pd_sample hp.form]
  simp only [sample, Frame.fast, smul_add, smul_comm (R.wave y)]

variable {L : Lens α}

theorem res (hp : Ready F p) (hz : R.sample p =ᶠ[𝓝 (move q (-1))] 0)
    (fix : ∀ t, F.lens (R.arg (atTime q t)) = L)
    (s : Col α) :
    L.res (jet (trail (R.sample p)) q) =
      trail (fun y =>
        (F.freq (R.arg y) * F.D * F.H⁻¹) •
        R.sample ((F.transport s).inside p) y) q +
      F.freq (R.arg (move q 0)) •
        (R.sample s (move q 0) + F.D • R.sample ((F.transport s).contact p) (move q 0)) := by
  rw [trail_res L (H.smooth hp.form) hz]
  have rz : L.res 0 = 0 := by simpa using L.res_smul 0 0
  congr 1
  · apply trail_congr
    intro t
    by_cases hy : atTime q t none = 0
    · rw [(dead_jet (H.dead hp.form hy)).1, rz, H.zero hy, zero_mul, zero_mul, zero_smul]
    rw [← fix t, H.hot hp hy, Lens.res_smul, (H.flash hy).compat.hot_res s, smul_comm]
    rfl
  · by_cases hy : move q 0 none = 0
    · rw [(dead_jet (H.dead hp.form hy)).2, rz, H.zero hy, zero_smul]
    have e : F.lens (R.arg (move q 0)) = L := fix _
    rw [← e, H.edge hp hy, Lens.res_smul,
      (H.flash hy).compat.edge_res s _ _ (H.face q), smul_comm, smul_add, smul_comm _ F.D]
    rfl

theorem com (hp : Ready F p) (hz : R.sample p =ᶠ[𝓝 (move q (-1))] 0)
    (ht : R.sample p =ᶠ[𝓝 (move q 0)] 0)
    (fix : ∀ t, F.lens (R.arg (atTime q t)) = L) :
    L.com (jet (trail (R.sample p)) q) =
      trail (fun y => (F.freq (R.arg y) * F.ia) • R.sample (F.commOne p) y) q := by
  rw [trail_com L (H.smooth hp.form) hz ht]
  apply trail_congr
  intro t
  by_cases hy : atTime q t none = 0
  · rw [(dead_jet (H.dead hp.form hy)).1, H.zero hy, zero_mul, zero_smul]
    simpa using L.com_smul 0 0
  rw [← fix t, H.hot hp hy, Lens.com_smul, (H.flash hy).compat.hot_com, smul_comm]
  rfl

theorem two (hp : Form p)
    (fix : ∀ t, F.lens (R.arg (atTime q t)) = L) :
    L.d • trail (R.sample p) q =
      F.H • trail (fun y => (F.freq (R.arg y) * F.ia) • R.sample (F.commTwo p) y) q := by
  unfold trail
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall ?_)
  intro u
  dsimp only
  by_cases hy : move q u none = 0
  · rw [(H.dead hp hy).self_of_nhds, Pi.zero_apply, smul_zero, H.zero hy, zero_mul,
      zero_smul, smul_zero]
  have e : F.lens (R.arg (move q u)) = L := fix _
  rw [← e, sample, smul_comm, (H.flash hy).compat.hot_two, smul_comm, smul_smul F.H,
    mul_comm _ F.H, mul_assoc]
  rfl

end Tracks

end Ray

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun
