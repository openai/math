module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Gauge
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Complexification via real probes

`Cx E` is a type copy of `ℂ →ₗ[ℝ] E`. Complex scalar action by precomposition lets
us state e.g. twist conditions `A (x w) = x (w * z)` at a multiplier `z : ℂ`,
still working with real vectors and operators, and also use complex linear algebra
when needed.

* `x.re`, `x.im`: real and imaginary parts. `x w` computes `(w • x).re`.
* `Cx.pair u v`: from real and imaginary parts.
* `Cx.map f`: complexification of real linear map.
* `p.cx`: gauge of complexified vector (supremum over probes of norm ≤ 1).

The type copy is intentional; e.g., the action isn't the ordinary codomain action
even if `E` also has a complex structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section

/-- Complexification. `x w` is the real part of `w • x`. -/
def Cx (E : Type*) [AddCommGroup E] [Module ℝ E] := ℂ →ₗ[ℝ] E

namespace Cx

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def ofLinear (f : ℂ →ₗ[ℝ] E) : Cx E := f
def toLinear (x : Cx E) : ℂ →ₗ[ℝ] E := x

instance : FunLike (Cx E) ℂ E := inferInstanceAs (FunLike (ℂ →ₗ[ℝ] E) ℂ E)
instance : LinearMapClass (Cx E) ℝ ℂ E := inferInstanceAs (LinearMapClass (ℂ →ₗ[ℝ] E) ℝ ℂ E)

@[ext] theorem ext {x y : Cx E} (h : ∀ w, x w = y w) : x = y :=
  LinearMap.ext h

@[simp] theorem toLinear_apply (x : Cx E) (w : ℂ) : x.toLinear w = x w := rfl

@[simp] theorem ofLinear_apply (f : ℂ →ₗ[ℝ] E) (w : ℂ) : ofLinear f w = f w := rfl

instance : AddCommGroup (Cx E) := inferInstanceAs (AddCommGroup (ℂ →ₗ[ℝ] E))
instance : Module ℝ (Cx E) := inferInstanceAs (Module ℝ (ℂ →ₗ[ℝ] E))

@[simp] theorem zero_apply (w : ℂ) : (0 : Cx E) w = 0 := rfl
@[simp] theorem add_apply (x y : Cx E) (w : ℂ) : (x + y) w = x w + y w := rfl
@[simp] theorem neg_apply (x : Cx E) (w : ℂ) : (-x) w = -x w := rfl
@[simp] theorem sub_apply (x y : Cx E) (w : ℂ) : (x - y) w = x w - y w := rfl
@[simp] theorem real_smul_apply (a : ℝ) (x : Cx E) (w : ℂ) : (a • x) w = a • x w := rfl

instance smul : SMul ℂ (Cx E) :=
  ⟨fun z x => ofLinear (x.toLinear.comp (LinearMap.mulRight ℝ z))⟩

@[simp] theorem smul_apply (z : ℂ) (x : Cx E) (w : ℂ) : (z • x) w = x (w * z) := rfl

instance : Module ℂ (Cx E) where
  one_smul x := ext fun w => by rw [smul_apply, mul_one]
  mul_smul z z' x := ext fun w => by rw [smul_apply, smul_apply, smul_apply, mul_assoc]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  zero_smul x := ext fun w => by rw [smul_apply, mul_zero, map_zero, zero_apply]
  add_smul z z' x := ext fun w => by
    rw [smul_apply, mul_add, map_add, add_apply]
    rfl

instance : IsScalarTower ℝ ℂ (Cx E) where
  smul_assoc a z x := ext fun w => by
    rw [smul_apply, mul_smul_comm, map_smul, real_smul_apply, smul_apply]

/-- Real probe. -/
def probe (w : ℂ) : Cx E →ₗ[ℝ] E where
  toFun x := x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem probe_apply (w : ℂ) (x : Cx E) : probe w x = x w := rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (x : ι → Cx E) (w : ℂ) :
    (∑ i ∈ s, x i) w = ∑ i ∈ s, x i w :=
  map_sum (probe w) _ _

def re (x : Cx E) : E := x 1
def im (x : Cx E) : E := x (-Complex.I)

theorem formula (x : Cx E) (w : ℂ) : x w = w.re • x.re - w.im • x.im := by
  rw [re, im, ← map_smul, ← map_smul, ← map_sub]
  congr 1
  simp

theorem ext_pair {x y : Cx E} (h : x.re = y.re) (k : x.im = y.im) : x = y :=
  ext fun w => by rw [x.formula w, h, k, ← y.formula]

/-- Complex vector from real and imaginary parts. -/
def pair (u v : E) : Cx E := ofLinear
  { toFun := fun w => w.re • u - w.im • v
    map_add' := fun z w => by simp [add_smul, add_sub_add_comm]
    map_smul' := fun r w => by simp [smul_sub, mul_smul] }

theorem pair_apply (u v : E) (w : ℂ) : pair u v w = w.re • u - w.im • v := rfl
@[simp] theorem pair_re (u v : E) : (pair u v).re = u := by simp [re, pair_apply]
@[simp] theorem pair_im (u v : E) : (pair u v).im = v := by simp [im, pair_apply]
@[simp] theorem pair_self (x : Cx E) : pair x.re x.im = x :=
  ext_pair (pair_re ..) (pair_im ..)

theorem all_of_pair (p : E → Prop)
    (hs : ∀ ⦃u v⦄, p u → p v → p (u - v)) (hm : ∀ (r : ℝ) ⦃u⦄, p u → p (r • u))
    (x : Cx E) (hre : p x.re) (him : p x.im) (w : ℂ) : p (x w) :=
  formula x w ▸ hs (hm _ hre) (hm _ him)

/-- Include real vectors. -/
def single : E →ₗ[ℝ] Cx E where
  toFun u := pair u 0
  map_add' u v := ext fun w => by simp [pair_apply, smul_add]
  map_smul' r u := ext fun w => by simp [pair_apply]; exact smul_comm _ _ _

@[simp] theorem single_apply (u : E) (w : ℂ) : single u w = w.re • u := by
  change pair u 0 w = _
  simp [pair_apply]

@[simp] theorem single_re (u : E) : (single u).re = u := pair_re ..
@[simp] theorem single_im (u : E) : (single u).im = 0 := pair_im ..

theorem pair_eq (u v : E) : pair u v = single u + Complex.I • single v :=
  ext fun w => by simp [pair_apply, sub_eq_add_neg]

theorem split (x : Cx E) : x = single x.re + Complex.I • single x.im := by
  rw [← pair_eq, pair_self]

def pairEquiv : Cx E ≃ₗ[ℝ] E × E where
  toFun x := (x.re, x.im)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := pair x.1 x.2
  left_inv := pair_self
  right_inv _ := Prod.ext (pair_re ..) (pair_im ..)

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Cx E) :=
  FiniteDimensional.of_injective pairEquiv.toLinearMap pairEquiv.injective

instance [FiniteDimensional ℝ E] : FiniteDimensional ℂ (Cx E) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ (Cx E)

instance [Nontrivial E] : Nontrivial (Cx E) := pairEquiv.surjective.nontrivial

/-- Complexification of a real linear map. -/
def map (f : E →ₗ[ℝ] F) : Cx E →ₗ[ℂ] Cx F where
  toFun x := ofLinear (f.comp x.toLinear)
  map_add' _ _ := ext fun _ => f.map_add _ _
  map_smul' _ _ := ext fun _ => rfl

@[simp] theorem map_apply (f : E →ₗ[ℝ] F) (x : Cx E) (w : ℂ) :
    map f x w = f (x w) := rfl

/-- Complexify a raw function (possibly only linear on a domain). -/
def via (f : E → F) (x : Cx E) := pair (f x.re) (f x.im)

@[simp] theorem via_re (f : E → F) (x : Cx E) : (via f x).re = f x.re := pair_re ..
@[simp] theorem via_im (f : E → F) (x : Cx E) : (via f x).im = f x.im := pair_im ..

theorem via_apply (p : E → Prop) (f : E → F) (x : Cx E) (hx : ∀ w, p (x w))
    (hs : ∀ ⦃u v⦄, p u → p v → f (u-v) = f u - f v)
    (hm : ∀ (r : ℝ) ⦃u⦄, p u → f (r • u) = r • f u) (w : ℂ) :
    via f x w = f (x w) := by
  have h (r : ℝ) (z : ℂ) : p (r • x z) := by rw [← map_smul]; exact hx _
  rw [formula, via_re, via_im, x.formula w, re, im, hs (h _ _) (h _ _), hm _ (hx _), hm _ (hx _)]

def probeReal (z : ℂ) : Cx ℝ := pair z.re z.im
theorem probeReal_apply (z w : ℂ) : probeReal z w = (w*z).re := by simp [probeReal, pair_apply]

def realEquiv : ℂ ≃ₗ[ℂ] Cx ℝ where
  toFun := probeReal
  map_add' _ _ := ext fun _ => by simp only [probeReal_apply, mul_add, Complex.add_re, add_apply]
  map_smul' _ _ := ext fun _ => by
    simp only [smul_eq_mul, probeReal_apply, RingHom.id_apply, smul_apply, mul_assoc]
  invFun x := ⟨x.re, x.im⟩
  left_inv _ := Complex.ext (pair_re ..) (pair_im ..)
  right_inv := pair_self

/-- Complexified submodule. -/
def subspace (s : Submodule ℝ E) : Submodule ℂ (Cx E) where
  carrier := {x | ∀ w, x w ∈ s}
  zero_mem' _ := s.zero_mem
  add_mem' hx hy w := s.add_mem (hx w) (hy w)
  smul_mem' _ _ hx _ := hx _

theorem mem_subspace {s : Submodule ℝ E} {x : Cx E} :
    x ∈ subspace s ↔ ∀ w, x w ∈ s := Iff.rfl

theorem mem_subspace_iff {s : Submodule ℝ E} {x : Cx E} :
    x ∈ subspace s ↔ x.re ∈ s ∧ x.im ∈ s :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨h, g⟩ =>
    all_of_pair _ (fun _ _ => s.sub_mem) (fun _ _ => s.smul_mem _) x h g⟩

def subspaceEquiv (s : Submodule ℝ E) : Cx s ≃ₗ[ℂ] subspace s where
  toFun x := ⟨map s.subtype x, fun w => (x w).property⟩
  map_add' x y := Subtype.ext (map s.subtype |>.map_add x y)
  map_smul' _ _ := Subtype.ext (map s.subtype |>.map_smul _ _)
  invFun y := ofLinear (y.val.toLinear.codRestrict s y.property)
  left_inv _ := ext fun _ => rfl
  right_inv _ := Subtype.ext (ext fun _ => rfl)

instance (s : Submodule ℝ E) [FiniteDimensional ℝ s] :
    FiniteDimensional ℂ (subspace s) :=
  FiniteDimensional.of_injective _ (subspaceEquiv s).symm.injective

end Cx
end

namespace Gauge

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Complexified gauge: supremum on unit probes. -/
def cx (p : Gauge E) : Gauge (Cx E) :=
  (Gauge.ofNorm.op p).pull (fun x => x)

namespace Valid

variable {p : Gauge E} (hp : p.Valid) {x : Cx E} {r : ℝ}
include hp

theorem cx : p.cx.Valid :=
  (ofNorm_valid.op hp).pull (fun _ _ => rfl) (fun _ _ => rfl)

omit hp in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.cx_apply (hx : p.cx x r) (w : ℂ) : p (x w) (r * ‖w‖) :=
  hx.2 (le_refl _)

theorem cx_unit_iff : p.cx x r ↔ ∀ w : ℂ, ‖w‖ ≤ 1 → p (x w) r := by
  constructor
  · intro h w hw
    simpa only [mul_one] using h.2 hw
  · exact fun h => op_of_unit ofNorm_valid hp (fun _ _ _ => map_smul x _ _) (fun _ => h _)

theorem cx_pair {u v : E} {s : ℝ} (hu : p u r) (hv : p v s) :
    p.cx (Cx.pair u v) (r+s) :=
  hp.cx_unit_iff.mpr fun w hw =>
    hp.mono (hp.sub (hp.smul w.re hu) (hp.smul w.im hv)) (add_le_add
      (mul_le_of_le_one_left (hp.nonneg hu) ((Complex.abs_re_le_norm _).trans hw))
      (mul_le_of_le_one_left (hp.nonneg hv) ((Complex.abs_im_le_norm _).trans hw)))

theorem cx_re (hx : p.cx x r) : p x.re r := hp.cx_unit_iff.mp hx 1 (norm_one.le)
theorem cx_im (hx : p.cx x r) : p x.im r := hp.cx_unit_iff.mp hx _ (by simp)

theorem cx_smul (z : ℂ) (hx : p.cx x r) : p.cx (z • x) (‖z‖ * r) := by
  refine hp.cx_unit_iff.mpr fun w hw => ?_
  rw [Cx.smul_apply, mul_comm _ r]
  exact hx.2 ((norm_mul_le w z).trans (mul_le_of_le_one_left (_root_.norm_nonneg _) hw))

theorem cx_single {u : E} : p.cx (Cx.single u) r ↔ p u r :=
  ⟨fun h => by simpa using hp.cx_re h, fun h => by
    simpa only [add_zero] using! hp.cx_pair h hp.zero⟩

theorem cx_mem : p.cx.mem x ↔ p.mem x.re ∧ p.mem x.im := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨⟨r, hp.cx_re h⟩, ⟨r, hp.cx_im h⟩⟩
  · rintro ⟨⟨_, h⟩, _, g⟩
    exact ⟨_, Cx.pair_self x ▸ hp.cx_pair h g⟩

theorem cx_separated (hs : p.Separated) : p.cx.Separated :=
  fun _ hx => Cx.ext_pair (hs (hp.cx_re hx)) (hs (hp.cx_im hx))

open Filter

theorem cx_tendsto {ι : Type*} {f : ι → Cx E} {l : Filter ι} :
    p.cx.Tendsto f l x ↔
    p.Tendsto (fun i => (f i).re) l x.re ∧ p.Tendsto (fun i => (f i).im) l x.im := by
  constructor
  · exact fun h => ⟨fun _ he => (h _ he).mono fun _ => hp.cx_re,
      fun _ he => (h _ he).mono fun _ => hp.cx_im⟩
  · rintro ⟨h, g⟩ ε he
    filter_upwards [h _ (half_pos he), g _ (half_pos he)] with i hi gi
    rw [← Cx.pair_self (f i - x)]
    exact hp.cx.mono (hp.cx_pair hi gi) (add_halves ε).le

theorem cx_complete (hc : p.Complete) : p.cx.Complete := by
  intro f hf h
  obtain ⟨u, hu, hu'⟩ := hc (fun i => (f i).re) (fun i => (hp.cx_mem.mp (hf i)).1)
    fun _ he => (h _ he).imp fun _ h i hi j hj => hp.cx_re (x := f i - f j) (h _ hi _ hj)
  obtain ⟨v, hv, hv'⟩ := hc (fun i => (f i).im) (fun i => (hp.cx_mem.mp (hf i)).2)
    fun _ he => (h _ he).imp fun _ h i hi j hj => hp.cx_im (x := f i - f j) (h _ hi _ hj)
  exact ⟨Cx.pair u v, by
    rw [hp.cx_mem, hp.cx_tendsto, Cx.pair_re, Cx.pair_im]; exact ⟨⟨hu, hv⟩, hu', hv'⟩⟩

theorem cx_op {q : Gauge F} (hq : q.Valid) (f : E →ₗ[ℝ] F) :
    (p.cx.op q.cx) (Cx.map f) r ↔ p.op q f r := by
  constructor
  · intro h
    refine ⟨h.1, fun x _ hx => ?_⟩
    have : q (f (Cx.single x).re) _ := hq.cx_re (h.2 (hp.cx_single.mpr hx))
    simpa using this
  · exact fun h => ⟨h.1, fun _ _ hx => hq.cx_unit_iff.mpr fun w hw =>
      h.2 (hp.cx_unit_iff.mp hx w hw)⟩

end Valid
end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
