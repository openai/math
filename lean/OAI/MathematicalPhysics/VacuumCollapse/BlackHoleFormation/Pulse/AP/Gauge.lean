module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemD
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# Affine gauge transformations for AP

* Slotwise algebra
* Field pullback
* Curvature covariance

Used for the first, redshift, stage of the pulse experiment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Gauge

set_option autoImplicit false

noncomputable section

open scoped CR
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

/-! ## Affine residual gauge of the AP equations

In the physical interior, change affine radius from x to r and time from
t to v, according to
  t = T(v),  r = a(v) + b(v) x.
At a point we need just these radii and the value and first derivative of
T,a,b: package as a Slot.

Then pull the Poincaré connection, make a spin boost to keep the affine
normalization, and a translation to fix the origin. Weyl scalars receive
the corresponding powers of the boost and conformal factor. This file
checks behavior of the coframe and proves curvature covariance,
`Clock.Regular.F_zero_iff`. The transformations used in the redshift
stage are between two regular AP gauges in the physical interior. We
need no extension of this transformation rule to either scri or V=0.
By contrast, in taking limits and solving in the adapted gauge, it matters that the model solution
itself is regular at V=0, and we prove that separately. -/

@[expose] public section

/-- Algebraic data at a point (clock value omitted). -/
abbrev Slot := ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ × ℝ

namespace Slot

def mk (x r τ a da b db : ℝ) : Slot := (((x, r), τ), (a, da), (b, db))

variable (g : Slot)

/-- Old radius. -/
def x : ℝ := g.1.1.1
/-- New radius. -/
def r : ℝ := g.1.1.2
/-- Clock derivative. -/
def τ : ℝ := g.1.2
def a : ℝ := g.2.1.1
def da : ℝ := g.2.1.2
def b : ℝ := g.2.2.1
def db : ℝ := g.2.2.2

structure Valid : Prop where
  x : 0 < g.x
  r : 0 < g.r
  b : 0 < g.b
  τ : 0 < g.τ
  eq : g.r = g.a + g.b * g.x

/-- Ratio of new to old radius. -/
def σ := g.r * g.x⁻¹
/-- Radial Jacobian, in inverse radius coordinates. -/
def β := g.σ ^ 2 * g.b⁻¹
def γ := (g.da + g.db * g.x) * g.b⁻¹ * g.x⁻¹ ^ 2

/-- Pullback using the Jacobian on (time, depth). -/
def pull (u : Row) : Row :=
  quad (g.τ • u 0 + g.γ • u 3) (u 1) (u 2) (g.β • u 3)

/-- On the connection rows pull uses only the clock rate. -/
def simple (u : Row) : Row := quad (g.τ • u 0) (u 1) (u 2) (u 3)

def lapse (l : ℝ) := g.b⁻¹ * g.τ * l

def weight (j : ℕ) := g.σ * g.b ^ 2 * (g.σ * g.b⁻¹) ^ j

/-- Change of AP affine gauge. -/
def act (s : State) : State :=
  let A := g.pull s.a + y (g.db * g.b⁻¹ / 2)
  let B := g.b⁻¹ • g.pull s.b
  .mk A B (g.b • g.pull s.c)
    (g.pull s.t + g.a • B)
    (g.b • g.pull s.q + y g.da - g.a • (A + rc A))
    (fun j => g.weight j • s.psi j)

/-! ### Pull and component formulas -/

variable (u v : Row)

lemma pull_0 : g.pull u 0 = g.τ • u 0 + g.γ • u 3 := rfl
lemma pull_1 : g.pull u 1 = u 1 := rfl
lemma pull_2 : g.pull u 2 = u 2 := rfl
lemma pull_3 : g.pull u 3 = g.β • u 3 := rfl

lemma pull_simple (h : u 3 = 0) : g.pull u = g.simple u := by simp [pull, simple, h]

lemma pull_add : g.pull (u + v) = g.pull u + g.pull v := by apring
lemma pull_smul (z : ℂ) : g.pull (z • u) = z • g.pull u := by apring
lemma pull_rc : g.pull (rc u) = rc (g.pull u) := by apring

variable (s : State)

lemma act_a : (g.act s).a = g.pull s.a + y (g.db * g.b⁻¹ / 2) :=
  State.mk_a (by simp [pull_3])

lemma act_b : (g.act s).b = g.b⁻¹ • g.pull s.b :=
  State.mk_b (by simp [pull_3])

lemma act_c : (g.act s).c = g.b • g.pull s.c :=
  State.mk_c (by simp [pull_3])

lemma act_t : (g.act s).t = g.pull s.t + g.a • (g.act s).b := by
  rw [act_b]; exact State.mk_t (by simp [pull_3])

lemma act_q : (g.act s).q = g.b • g.pull s.q + y g.da -
    g.a • ((g.act s).a + rc (g.act s).a) := by
  rw [act_a]
  apply State.mk_q (by simp [pull_3, rc_3])
  simp [← pull_rc, add_comm]

lemma act_ψ (j : ℕ) : (g.act s).ψ j = g.weight j • s.ψ j := by
  by_cases h : j < 5
  · rw [State.ψ_of_lt _ h, State.ψ_of_lt _ h]; rfl
  · rw [State.ψ_of_ge _ (le_of_not_gt h), State.ψ_of_ge _ (le_of_not_gt h), smul_zero]

lemma y_lapse (l : ℝ) : y (g.lapse l) = g.b⁻¹ • g.pull (y l) := by apring

/-- Useful polynomial relations for computations with explicit formulas.
Order base factors before inverses, eliminating a. -/
lemma Valid.relations {g : Slot} (h : g.Valid) :
    (g.x * g.x⁻¹, g.r * g.r⁻¹, g.b * g.b⁻¹, g.a) =
    (1, 1, 1, g.r - g.b * g.x) :=
  Prod.ext (mul_inv_cancel₀ h.x.ne') (Prod.ext (mul_inv_cancel₀ h.r.ne')
    (Prod.ext (mul_inv_cancel₀ h.b.ne') (eq_sub_iff_add_eq.mpr h.eq.symm)))

/-! ### Action on the coframe -/

namespace Valid

variable {g} (h : g.Valid)
include h

lemma pos_σ : 0 < g.σ := mul_pos h.r (inv_pos.mpr h.x)
lemma pos_β : 0 < g.β := mul_pos (pow_pos h.pos_σ _) (inv_pos.mpr h.b)

lemma pull_y (l : ℝ) : g.pull (y l) = g.b • y (g.lapse l) := by
  rw [y_lapse, smul_smul, mul_inv_cancel₀ h.b.ne', one_smul]

lemma pull_z : g.pull (s.z g.x⁻¹) = g.σ • (g.act s).z g.r⁻¹ := by
  apring [h.relations]

lemma pull_x : g.pull (s.x g.x⁻¹) = g.β • (g.act s).x g.r⁻¹ := by
  apring [h.relations]

lemma pull_rcz : g.pull (rc (s.z g.x⁻¹)) = g.σ • rc ((g.act s).z g.r⁻¹) := by
  rw [pull_rc, h.pull_z, rc_real_smul]

lemma det : s.det g.x⁻¹ = g.σ ^ 2 * (g.act s).det g.r⁻¹ := by
  unfold State.det
  rw [← pull_1 g (s.z _), ← pull_2 g (s.z _), h.pull_z]
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.normSq_ofReal,
    ← pow_two, mul_sub]

lemma good_iff (l : ℝ) :
    (g.act s).Good g.r⁻¹ (g.lapse l) ↔ s.Good g.x⁻¹ l := by
  rw [State.Good, State.Good, h.det, lapse, mul_pos_iff_of_pos_left
    (mul_pos (inv_pos.mpr h.b) h.τ), mul_pos_iff_of_pos_left (pow_pos h.pos_σ _)]

variable {s} {l : ℝ}

lemma pull_expand (hg : s.Good g.x⁻¹ l) :
    g.pull u =
      pair u (s.Y g.x⁻¹ l) • (g.b • y (g.lapse l)) +
      pair u (s.Z g.x⁻¹) • (g.σ • (g.act s).z g.r⁻¹) +
      pair u (rc (s.Z g.x⁻¹)) • (g.σ • rc ((g.act s).z g.r⁻¹)) +
      pair u X • (g.β • (g.act s).x g.r⁻¹) := by
  simpa only [pull_add, pull_smul, h.pull_y, h.pull_z, h.pull_rcz, h.pull_x]
    using congrArg g.pull (hg.row_expand u).symm

lemma pair_Y (hg : s.Good g.x⁻¹ l) :
    pair (g.pull u) ((g.act s).Y g.r⁻¹ (g.lapse l)) = g.b * pair u (s.Y g.x⁻¹ l) := by
  have h' := (h.good_iff ..).mpr hg
  rw [h.pull_expand u hg]
  simp only [pair_add_left, pair_smul_left, pair_real_smul_left,
    h'.pair_y_Y, h'.pair_z_Y, h'.pair_rcz_Y, State.pair_x_Y, mul_one,
    mul_zero, add_zero]
  exact mul_comm ..

lemma pair_Z (hg : s.Good g.x⁻¹ l) :
    pair (g.pull u) ((g.act s).Z g.r⁻¹) = g.σ * pair u (s.Z g.x⁻¹) := by
  have h' := (h.good_iff ..).mpr hg
  rw [h.pull_expand u hg]
  simp [pair_add_left, pair_smul_left, pair_real_smul_left, h'.pair_z_Z, mul_comm]

end Valid

/-! ### Two-form operations -/

abbrev Two := Fin 4 → Row

def bar (f : Two) : Two := fun i j => conj (f (flip i) (flip j))

def pull₂ (f : Two) : Two := fun i j => g.pull (fun k => g.pull (f k) j) i

variable (f t : Two)

lemma pull_neg : g.pull (-u) = -g.pull u := by
  simpa only [neg_one_smul] using g.pull_smul u (-1)
lemma pull_sub : g.pull (u - v) = g.pull u - g.pull v := by
  rw [sub_eq_add_neg, pull_add, pull_neg, sub_eq_add_neg]

lemma pull_zero : g.pull 0 = 0 := by apring

lemma pull₂_add : g.pull₂ (f + t) = g.pull₂ f + g.pull₂ t := by
  funext i j
  simp only [pull₂, Pi.add_apply, pull_add, ← Pi.add_def]

lemma pull₂_smul (z : ℂ) : g.pull₂ (z • f) = z • g.pull₂ f := by
  funext i j
  simp only [pull₂, Pi.smul_apply, pull_smul, ← Pi.smul_def]

lemma pull₂_neg : g.pull₂ (-f) = -g.pull₂ f := by
  simpa only [neg_one_smul] using g.pull₂_smul f (-1)

lemma pull₂_sub : g.pull₂ (f - t) = g.pull₂ f - g.pull₂ t := by
  rw [sub_eq_add_neg, pull₂_add, pull₂_neg, sub_eq_add_neg]

-- For polynomial identities here treat the Jacobian components as atoms.

section
attribute [local irreducible] β γ

lemma pull₂_zero : g.pull₂ 0 = 0 := by apring

lemma pull₂_wed : g.pull₂ (wed u v) = wed (g.pull u) (g.pull v) := by apring

lemma pull₂_bar : g.pull₂ (bar f) = bar (g.pull₂ f) := by apring

lemma pull₂_swap : g.pull₂ (fun i j => f j i) = fun i j => g.pull₂ f j i := by apring

end

lemma Valid.pull_zero_iff {g} (h : Valid g) : g.pull u = 0 ↔ u = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => h0.symm ▸ pull_zero g⟩
  have h3 : u 3 = 0 := (smul_eq_zero.mp (show g.β • u 3 = 0 from congrFun h0 3)).resolve_left
    h.pos_β.ne'
  funext i
  cases i using quadCases
  · have := congrFun h0 0
    rw [pull_0, h3, smul_zero, add_zero, Pi.zero_apply] at this
    exact (smul_eq_zero.mp this).resolve_left h.τ.ne'
  · exact congrFun h0 1
  · exact congrFun h0 2
  · exact h3

lemma Valid.pull₂_zero_iff {g} (h : Valid g) : g.pull₂ f = 0 ↔ f = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => h0.symm ▸ pull₂_zero g⟩
  funext i
  apply (h.pull_zero_iff _).mp
  funext j
  exact congrFun ((h.pull_zero_iff _).mp (funext fun k => congrFun (congrFun h0 k) j)) i

end Slot
end

/-! ## Affine gauge changes on fields

First-derivative pullback rule. -/

@[expose] public section

structure Clock where
  T : ℝ → ℝ
  τ : ℝ → ℝ
  a : ℝ → ℝ
  da : ℝ → ℝ
  b : ℝ → ℝ
  db : ℝ → ℝ

namespace Clock
variable (c : Clock)

def old (p : Pt) : ℝ := (p.w⁻¹ - c.a p.v) / c.b p.v
def map (p : Pt) : Pt := ((c.T p.v, (c.old p)⁻¹), p.u)

def slot (p : Pt) : Slot :=
  Slot.mk (c.old p) p.w⁻¹ (c.τ p.v) (c.a p.v) (c.da p.v) (c.b p.v) (c.db p.v)

def act (s : Pt → State) (p : Pt) := (c.slot p).act (s (c.map p))

def lapse (l : Pt → ℝ) (p : Pt) := (c.slot p).lapse (l (c.map p))

structure Regular (p : Pt) : Prop where
  w : 0 < p.w
  old : 0 < c.old p
  τ : 0 < c.τ p.v
  b : 0 < c.b p.v
  dT : HasDerivAt c.T (c.τ p.v) p.v
  da : HasDerivAt c.a (c.da p.v) p.v
  db : HasDerivAt c.b (c.db p.v) p.v
  dτ : DifferentiableAt ℝ c.τ p.v
  dda : DifferentiableAt ℝ c.da p.v
  ddb : DifferentiableAt ℝ c.db p.v

lemma slot_depth (p : Pt) : (c.slot p).r⁻¹ = p.w := inv_inv _

namespace Regular
variable {c} {p : Pt} (h : c.Regular p)
include h

lemma eq : p.w⁻¹ = c.a p.v + c.b p.v * c.old p := by
  rw [Clock.old, mul_div_cancel₀ _ h.b.ne', add_sub_cancel]

lemma valid : (c.slot p).Valid := ⟨h.old, inv_pos.mpr h.w, h.b, h.τ, h.eq⟩

lemma map_deriv : DifferentiableAt ℝ c.map p ∧
    ∀ d : Pt, fderiv ℝ c.map p d =
      (((c.slot p).τ * d.v, (c.slot p).γ * d.v + (c.slot p).β * d.w), d.u) := by
  have v := Pt.vL.hasFDerivAt (x := p)
  have inv {x : ℝ} (hx : x ≠ 0) : HasDerivAt (·⁻¹) (-(x⁻¹ ^ 2)) x := by
    simpa only [inv_pow] using hasDerivAt_inv hx
  have r := (inv h.w.ne').comp_hasFDerivAt p Pt.wL.hasFDerivAt
  have x := (r.sub (h.da.comp_hasFDerivAt p v)).mul
    ((inv h.b.ne').comp_hasFDerivAt p (h.db.comp_hasFDerivAt p v))
  have w := (inv h.old.ne').comp_hasFDerivAt p x
  have F := ((h.dT.comp_hasFDerivAt p v).prodMk w).prodMk hasFDerivAt_snd
  exact ⟨F.differentiableAt, fun d =>
    (DFunLike.congr_fun F.fderiv d).trans (by apring)⟩

lemma D_pull (e : ℝ) {f : Pt → ℂ} (hf : DifferentiableAt ℝ f (c.map p)) :
    D e (fun q => f (c.map q)) p = (c.slot p).pull (D e f (c.map p)) := by
  funext i
  have hm := h.map_deriv.1
  have df : DifferentiableAt ℝ (fun q => f (c.map q)) p := hf.comp p hm
  cases i using quadCases
  · have hdv : fderiv ℝ c.map p dv = (c.slot p).τ • dv + (c.slot p).γ • dw := by
      rw [h.map_deriv.2]; apring
    rw [D_0, Slot.pull_0, D_0, D_3, fderiv_fun_comp p hf hm,
      ContinuousLinearMap.comp_apply, hdv, map_add, map_smul, map_smul]
  · rw [Slot.pull_1, D_1 df, D_1 hf]; rfl
  · rw [Slot.pull_2, D_2 df, D_2 hf]; rfl
  · have hdw : fderiv ℝ c.map p dw = (c.slot p).β • dw := by
      rw [h.map_deriv.2]; apring
    rw [D_3, Slot.pull_3, D_3, fderiv_fun_comp p hf hm,
      ContinuousLinearMap.comp_apply, hdw, map_smul]

end Regular
end Clock
end

/-! ### First-order calculus for curls -/

open Slot (Two)

/-- A row with its algebraic curvature term x and total curvature a. -/
private structure HasCurl (e : ℝ) (p : Pt) (f : Pt → Row) (x a : Two) : Prop where
  diff : DifferentiableAt ℝ f p
  eq : curl e f p + x = a

namespace HasCurl
variable {e : ℝ} {p : Pt} {f g : Pt → Row} {x x' a b : Two}

lemma congr (h : HasCurl e p f x a) (hg : ∀ q, g q = f q)
    (hx : x' = x) (hb : a = b) : HasCurl e p g x' b := by
  rw [funext hg, hx, ← hb]
  exact h

lemma add (h : HasCurl e p f x a) (k : HasCurl e p g x' b) :
    HasCurl e p (fun q => f q + g q) (x + x') (a + b) where
  diff := h.diff.add k.diff
  eq := by
    rw [← h.eq, ← k.eq]
    funext i j
    simp only [curl, Pi.add_apply]
    rw [D_add (differentiableAt_pi.mp h.diff j) (differentiableAt_pi.mp k.diff j),
        D_add (differentiableAt_pi.mp h.diff i) (differentiableAt_pi.mp k.diff i),
        add_sub_add_comm, add_add_add_comm]

lemma neg (h : HasCurl e p f x a) :
    HasCurl e p (fun q => - f q) (-x) (-a) where
  diff := h.diff.neg
  eq := by
    rw [← h.eq]
    funext i j
    simp only [curl, Pi.add_apply, Pi.neg_apply, D_neg, ← neg_sub', ← neg_add]

lemma sub (h : HasCurl e p f x a) (k : HasCurl e p g x' b) :
    HasCurl e p (fun q => f q - g q) (x - x') (a - b) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma star (h : HasCurl e p f x a) :
    HasCurl e p (fun q => rc (f q)) (Slot.bar x) (Slot.bar a) where
  diff := rcL.differentiableAt.comp p h.diff
  eq := by
    rw [← h.eq]
    funext i j
    simp only [curl, rc_apply, Slot.bar, Pi.add_apply, map_add, map_sub,
      D_conj (differentiableAt_pi.mp h.diff _)]

lemma time_deriv (e : ℝ) {φ : ℝ → ℝ} {d : ℝ} (k : HasDerivAt φ d p.v) :
    D e (fun q => (φ q.v : ℂ)) p = y d := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p
    (k.comp_hasFDerivAt p Pt.vL.hasFDerivAt)
  change HasFDerivAt (fun q : Pt => (φ q.v : ℂ)) _ _ at h
  rw [D_Drow, h.fderiv]
  apring

lemma D_smul (e : ℝ) {φ : ℝ → ℝ} {d : ℝ} (k : HasDerivAt φ d p.v)
    {u : Pt → ℂ} (hu : DifferentiableAt ℝ u p) (i) :
    D e (fun q => φ q.v • u q) p i =
      y d i * u p + φ p.v • D e u p i := by
  simp only [Complex.real_smul]
  have hd : DifferentiableAt ℝ (fun q : Pt => (φ q.v : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p (k.differentiableAt.comp p Pt.vL.differentiableAt)
  rw [D_mul hd hu, time_deriv e k]

lemma smul (h : HasCurl e p f x a)
    {φ : ℝ → ℝ} {d : ℝ} (k : HasDerivAt φ d p.v) :
    HasCurl e p (fun q => φ q.v • f q)
      (φ p.v • x - wed (y d) (f p)) (φ p.v • a) where
  diff := (k.differentiableAt.comp p Pt.vL.differentiableAt).smul h.diff
  eq := by
    rw [← h.eq, smul_add]
    funext i j
    simp only [curl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, wed]
    rw [D_smul e k (differentiableAt_pi.mp h.diff j),
      D_smul e k (differentiableAt_pi.mp h.diff i),
      add_sub_add_comm, smul_sub, ← add_sub_assoc, add_assoc, add_sub_cancel_left]

lemma time (e : ℝ) {φ : ℝ → ℝ} (h : DifferentiableAt ℝ φ p.v) :
    HasCurl e p (fun q => y (φ q.v)) 0 0 := by
  have hc : HasCurl e p (fun _ => y 1) 0 0 :=
    ⟨differentiableAt_const _, by funext i j; simp [curl, D_const]⟩
  have eq (r : ℝ) : y r = r • y 1 := by apring
  refine (hc.smul h.hasDerivAt).congr (fun _ => eq _) ?_ (smul_zero _)
  symm
  rw [smul_zero, sub_eq_self, eq (deriv φ _)]
  funext i j
  simp only [wed, Pi.smul_apply, Pi.zero_apply, smul_mul_assoc]
  rw [mul_comm, sub_self]

/-- Pullback commutes with curl on rows annihilating the radial vector. -/
lemma pull (e : ℝ) {c : Clock} (h : c.Regular p)
    (hf : DifferentiableAt ℝ f (c.map p)) (hz : ∀ z, f z 3 = 0) (t : Two) :
    HasCurl e p (fun q => (c.slot q).pull (f (c.map q)))
      ((c.slot p).pull₂ t)
      ((c.slot p).pull₂ (curl e f (c.map p) + t)) := by
  let g := c.slot p
  let u (j) (q) := f (c.map q) j
  let v (q) := (c.slot q).simple (f (c.map q))
  have du (j) : DifferentiableAt ℝ (u j) p :=
    (differentiableAt_pi.mp hf j).comp p h.map_deriv.1
  have dv : DifferentiableAt ℝ v p := by
    refine differentiableAt_pi.mpr fun j => ?_
    cases j using quadCases
    · exact (h.dτ.comp p Pt.vL.differentiableAt).smul (du 0)
    · exact du 1
    · exact du 2
    · exact du 3
  simp only [Slot.pull_simple _ _ (hz _)]
  refine ⟨dv, ?_⟩
  rw [Slot.pull₂_add, add_left_inj]
  let d j := D e (fun z => f z j) (c.map p)
  have du' (j) : g.pull (d j) = D e (u j) p :=
    (h.D_pull e (differentiableAt_pi.mp hf j)).symm
  have du3 : D e (u 3) p = 0 := by simp only [u, hz, D_const]
  have offdiag (i j) (hne : i ≠ j) :
      D e (fun q => v q j) p i = g.pull₂ d j i := by
    simp only [Slot.pull₂, du']
    rw [Slot.pull_simple _ _ (by rw [du3]; rfl)]
    cases j using quadCases
    · change D e (fun q => c.τ q.v • u 0 q) p i = _
      have y0 : y (deriv c.τ p.v) i = 0 := by
        cases i using quadCases
        · exact (hne rfl).elim
        all_goals rfl
      rw [D_smul e h.dτ.hasDerivAt (du 0), y0, zero_mul, zero_add]
      rfl
    all_goals rfl
  change curl e v p = g.pull₂ ((fun i j => d j i) - d)
  rw [Slot.pull₂_sub, Slot.pull₂_swap]
  funext i j
  simp only [curl, Pi.sub_apply]
  by_cases hij : i = j
  · subst j; simp
  · rw [offdiag _ _ hij, offdiag _ _ (Ne.symm hij)]

end HasCurl

/-! ## Affine gauge: curvature covariance

The action is triangular on the curvature residuals. Combined with recovery
of the Bianchi equations from curvature on physical open sets, this gives
the covariance needed to solve on an adapted-coordinate slab. -/

/-! ### Affine gauge action on algebraic terms in curvature

We separate these identities (where two-forms are just algebraic objects)
from handling curl pullback and product rules. Non-tensorial pieces below
will cancel with derivatives of the gauge. Formulas reflect a spin boost,
then a null translation of the affine origin. -/

namespace Slot

-- Index-free presentations convenient for pullback.

private lemma chi_def (s : State) (w l : ℝ) (j) :
    s.chi w l j =
      s.ψ j • wed (y l) (s.z w) +
      s.ψ (j + 1) • (wed (y l) (s.x w) - wed (s.z w) (rc (s.z w))) +
      s.ψ (j + 2) • wed (rc (s.z w)) (s.x w) := rfl

section
variable (s : State) (e w l : ℝ)

private lemma fa_def :
    s.fa e w l =
      ((e : ℂ) ^ 2 / 2) • wed (basis 1) (basis 2) + wed s.b s.c + (w : ℂ) • s.chi w l 1 := rfl

private lemma fb_def :
    s.fb w l =
      (2 : ℂ) • wed s.a s.b + (w : ℂ) ^ 2 • s.chi w l 2 := rfl

private lemma fc_def :
    s.fc w l =
      (-2 : ℂ) • wed s.a s.c - s.chi w l 0 := rfl

private lemma fy_def :
    s.fy l =
      wed (s.a + rc s.a) (y l) +
      wed s.b (rc s.t) + wed (rc s.b) s.t := rfl

private lemma ft_def :
    s.ft w l =
      wed (s.a - rc s.a) s.t + wed s.b s.q +
      wed (rc s.c) (y l) + (w : ℂ) • s.chi w l 2 := rfl

private lemma fq_def :
    s.fq w l =
      -wed (s.a + rc s.a) s.q +
      wed s.c s.t + wed (rc s.c) (rc s.t) -
      s.chi w l 1 - bar (s.chi w l 1) := rfl

end

private lemma pull_angular₁ (g : Slot) : g.pull (basis 1) = basis 1 := by apring
private lemma pull_angular₂ (g : Slot) : g.pull (basis 2) = basis 2 := by apring

private lemma weight_succ (g : Slot) (j) :
    g.weight (j + 1) = g.weight j * (g.σ * g.b⁻¹) := by
  unfold weight; rw [pow_succ _ j, ← mul_assoc _ (_ ^ j)]

private lemma y_def (m : ℝ) : y m = m • basis 0 := by apring

namespace Valid
variable {g : Slot} (h : g.Valid) (s : State) (l e : ℝ)
include h

section
attribute [local irreducible] y State.x State.z State.ψ

private lemma chi (j : ℕ) :
    (g.act s).chi g.r⁻¹ (g.lapse l) j =
    (g.b * (g.σ * g.b⁻¹) ^ j) • g.pull₂ (s.chi g.x⁻¹ l j) := by
  simp only [chi_def, pull₂_add, pull₂_smul, pull₂_sub, pull₂_wed,
    h.pull_y, h.pull_x, h.pull_z, h.pull_rcz, act_ψ]
  rw [show j + 2 = j + 1 + 1 from rfl, weight_succ g (j + 1), weight_succ]
  funext i j
  apring [h.relations]

end

-- Check each component of the two-forms by polynomial algebra,
-- treating pulled tensors as atom families.

attribute [local irreducible] pull pull₂ State.chi
attribute [local irreducible] State.a State.b State.c State.t State.q basis flip

private lemma fa :
    (g.act s).fa e g.r⁻¹ (g.lapse l) = g.pull₂ (s.fa e g.x⁻¹ l) := by
  simp only [fa_def, pull₂_add, pull₂_smul, pull₂_wed, pull_angular₁, pull_angular₂,
    act_b, act_c, h.chi]
  funext i j; apring [h.relations]

private lemma fb :
    (g.act s).fb g.r⁻¹ (g.lapse l) =
    g.b⁻¹ • g.pull₂ (s.fb g.x⁻¹ l) -
      wed (y (-g.db * g.b⁻¹ ^ 2)) (g.pull s.b) := by
  simp only [fb_def, pull₂_add, pull₂_smul, pull₂_wed, act_a, act_b, y_def, h.chi]
  funext i j; apring [h.relations]

private lemma fc :
    (g.act s).fc g.r⁻¹ (g.lapse l) =
    g.b • g.pull₂ (s.fc g.x⁻¹ l) - wed (y g.db) (g.pull s.c) := by
  simp only [fc_def, pull₂_sub, pull₂_smul, pull₂_wed, act_a, act_c, y_def, h.chi]
  funext i j; apring [h.relations]

omit h in
private lemma fy :
    (g.act s).fy (g.lapse l) =
    g.b⁻¹ • g.pull₂ (s.fy l) - wed (y (-g.db * g.b⁻¹ ^ 2)) (g.pull (y l)) := by
  simp only [fy_def, pull₂_add, pull₂_wed, pull_add, pull_rc, act_a, act_b, act_t,
    y_lapse, rc_add, rc_y]
  simp only [y_def]
  funext i j; apring

private lemma ft :
    (g.act s).ft g.r⁻¹ (g.lapse l) =
    g.pull₂ (s.ft g.x⁻¹ l) + g.a • (g.act s).fb g.r⁻¹ (g.lapse l) -
      wed (y g.da) (g.act s).b := by
  simp only [ft_def, fb_def, pull₂_add, pull₂_smul, pull₂_wed, pull_sub, pull_rc,
    act_a, act_b, act_c, act_t, act_q, y_lapse, rc_add, rc_y, h.chi]
  simp only [y_def]
  funext i j; apring [h.relations]

omit h in
private lemma fa_re (w : ℝ) :
    s.fa e w l + bar (s.fa e w l) =
      wed s.b s.c + wed (rc s.b) (rc s.c) + w • (s.chi w l 1 + bar (s.chi w l 1)) := by
  -- Sphere term is purely imaginary
  have hw (u v) : bar (wed u v) = wed (rc u) (rc v) := by
    funext i j; simp only [wed, bar, rc_apply, map_sub, map_mul]
  have hs := hw (basis 1) (basis 2)
  simp only [rc_basis, flip_1, flip_2] at hs
  rw [fa_def]
  funext i j
  have hs' := congrFun (congrFun hs i) j
  apring [hs']

private lemma fq :
    (g.act s).fq g.r⁻¹ (g.lapse l) =
    g.b • g.pull₂ (s.fq g.x⁻¹ l) -
      g.a • ((g.act s).fa e g.r⁻¹ (g.lapse l) + bar ((g.act s).fa e g.r⁻¹ (g.lapse l))) -
      wed (y g.db) (g.pull s.q) +
      wed (y g.da) ((g.act s).a + rc (g.act s).a) := by
  rw [fa_re]
  simp only [fq_def, pull₂_add, pull₂_sub, pull₂_neg, pull₂_bar, pull₂_wed,
    pull_add, pull_rc, act_a, act_b, act_c, act_t, act_q, rc_add, rc_y, h.chi]
  simp only [y_def]
  funext i j; apring [h.relations]

end Valid
end Slot

/-! ### Differential identities -/

open Slot (Two bar)

namespace Clock.Regular

variable {c : Clock} {p : Pt} (h : c.Regular p) (e : ℝ)
variable {s : Pt → State} (hs : DifferentiableAt ℝ s (c.map p))
variable (l : Pt → ℝ)

local notation "g" => c.slot p
local notation "q" => c.map p
local notation "t" => c.act s
local notation "L" => c.lapse l

include h

private lemma dinv :
    HasDerivAt (fun v => (c.b v)⁻¹) (-(g).db * (g).b⁻¹ ^ 2) p.v := by
  rw [inv_pow, ← div_eq_mul_inv]
  exact h.db.inv h.b.ne'

include hs

private lemma curlA :
    HasCurl e p (fun z => (t z).a)
      ((t p).fa e p.w (L p))
      ((g).pull₂ (Fa e l s q)) := by
  have ha : DifferentiableAt ℝ (fun z => (s z).a) q :=
    State.aL.differentiableAt.comp _ hs
  have hd : DifferentiableAt ℝ (fun v => c.db v * (c.b v)⁻¹ / 2) p.v :=
    (h.ddb.mul h.dinv.differentiableAt).div_const _
  have hf := HasCurl.pull e h ha (fun _ => rfl) ((s q).fa e (c.map p).w (l q))
  rw [← c.slot_depth p]
  exact (hf.add (HasCurl.time e hd)).congr
    (fun z => (c.slot z).act_a _)
    ((h.valid.fa _ _ _).trans (add_zero _).symm)
    (add_zero _)

private lemma curlB :
    HasCurl e p (fun z => (t z).b)
      ((t p).fb p.w (L p))
      ((g).b⁻¹ • (g).pull₂ (Fb e l s q)) := by
  have hd : DifferentiableAt ℝ (fun z => (s z).b) q :=
    State.bL.differentiableAt.comp _ hs
  have hf := HasCurl.pull e h hd (fun _ => rfl) ((s q).fb (q).w (l q))
  rw [← c.slot_depth p]
  exact (hf.smul h.dinv).congr
    (fun z => (c.slot z).act_b _) (h.valid.fb _ _) rfl

private lemma curlC :
    HasCurl e p (fun z => (t z).c)
      ((t p).fc p.w (L p))
      ((g).b • (g).pull₂ (Fc e l s q)) := by
  have hd : DifferentiableAt ℝ (fun z => (s z).c) q :=
    State.cL.differentiableAt.comp _ hs
  have hf := HasCurl.pull e h hd (fun _ => rfl) ((s q).fc (q).w (l q))
  rw [← c.slot_depth p]
  exact (hf.smul h.db).congr
    (fun z => (c.slot z).act_c _) (h.valid.fc _ _) rfl

omit hs in
private lemma curlY (hl : DifferentiableAt ℝ l q) :
    HasCurl e p (fun z => y (L z))
      ((t p).fy (L p))
      ((g).b⁻¹ • (g).pull₂ (Fy e l s q)) := by
  have hd : DifferentiableAt ℝ (fun z => y (l z)) q :=
    yL.differentiableAt.comp _ hl
  have hf := HasCurl.pull e h hd (fun _ => rfl) ((s q).fy (l q))
  exact (hf.smul h.dinv).congr
    (fun z => (c.slot z).y_lapse _) (Slot.Valid.fy _ _) rfl

private lemma curlT :
    HasCurl e p (fun z => (t z).t)
      ((t p).ft p.w (L p))
      ((g).pull₂ (Ft e l s q) +
        (g).a • ((g).b⁻¹ • (g).pull₂ (Fb e l s q))) := by
  have hd : DifferentiableAt ℝ (fun z => (s z).t) q :=
    State.tL.differentiableAt.comp _ hs
  have hf := HasCurl.pull e h hd (fun _ => rfl) ((s q).ft (q).w (l q))
  refine (hf.add ((h.curlB e hs l).smul h.da)).congr
    (fun z => (c.slot z).act_t _) ?_ rfl
  rw [← c.slot_depth p, ← add_sub_assoc]
  exact h.valid.ft _ _

private lemma curlQ :
    HasCurl e p (fun z => (t z).q)
      ((t p).fq p.w (L p))
      ((g).b • (g).pull₂ (Fq e l s q) -
        (g).a • ((g).pull₂ (Fa e l s q) + bar ((g).pull₂ (Fa e l s q)))) := by
  have hd : DifferentiableAt ℝ (fun z => (s z).q) q :=
    State.qL.differentiableAt.comp _ hs
  have hf := HasCurl.pull e h hd (fun _ => rfl) ((s q).fq (q).w (l q))
  have ha := h.curlA e hs l
  refine (((hf.smul h.db).add (HasCurl.time e h.dda)).sub
    ((ha.add ha.star).smul h.da)).congr (fun z => (c.slot z).act_q _) ?_ ?_
  · rw [← c.slot_depth p, add_zero, sub_sub_eq_add_sub, add_sub_right_comm,
      sub_right_comm]
    exact h.valid.fq _ _ e
  · rw [add_zero]
    rfl

omit h hs in
private lemma vanishes :
    F e l s p = 0 ↔
      Fa e l s p = 0 ∧ Fb e l s p = 0 ∧ Fc e l s p = 0 ∧
      Ft e l s p = 0 ∧ Fq e l s p = 0 ∧ Fy e l s p = 0 := by
  constructor
  · intro hz
    have H (k : Fin 6) : (fun i j => F e l s p i j k) = 0 := by
      rw [hz]; rfl
    exact ⟨H 0, H 1, H 2, H 3, H 4, H 5⟩
  · rintro ⟨ha, hb, hc, ht, hq, hy⟩
    funext i j k
    simp [F, ha, hb, hc, ht, hq, hy]

variable {l}

/-- The curvature equations hold for the transformed fields iff
they hold for the old fields at the corresponding point. -/
public lemma F_zero_iff (hl : DifferentiableAt ℝ l q) :
    F e L t p = 0 ↔ F e l s q = 0 := by
  rw [vanishes, vanishes]
  rw [show Fa e L t p = _ from (h.curlA e hs l).eq,
    show Fb e L t p = _ from (h.curlB e hs l).eq,
    show Fc e L t p = _ from (h.curlC e hs l).eq,
    show Ft e L t p = _ from (h.curlT e hs l).eq,
    show Fq e L t p = _ from (h.curlQ e hs l).eq,
    show Fy e L t p = _ from (h.curlY e l hl).eq]
  have b := h.valid.b.ne'
  have bi := inv_ne_zero b
  rw [h.valid.pull₂_zero_iff, smul_eq_zero_iff_right bi, h.valid.pull₂_zero_iff]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  have bar₀ : bar 0 = 0 := funext fun _ => funext fun _ => map_zero _
  simp only [ha, hb, Slot.pull₂_zero, bar₀, smul_zero, add_zero, sub_zero,
    smul_eq_zero_iff_right bi, smul_eq_zero_iff_right b, h.valid.pull₂_zero_iff]

end Clock.Regular

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Gauge
