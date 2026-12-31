module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# L² envelopes and Hilbert core methods

`Pool` from `Base` provides a calculus for L² estimates on fields
in the energy argument. It amounts to Hölder's inequality. Read
`Pool fun x t => ...` as a filter on pairs x, t with t a scale
measuring *typical* L² size at x. Conjoin with `pool_with [ha, hb]`.
For example:

```
  apply Pool.ltwo
  pool_with [Pool.ltwo_bound hf, Pool.ltwo_bound hg]
  intro x t h₁ h₂
  ...
```

leaves pointwise arithmetic after paying `t` for each L² factor.
Analogously `Pool.integral` for `t ^ 2`. No measurability or support
needed when just claiming bounds; the integral defaults to zero.
We include little-o and budgeted versions.

Also in this file: Hilbert core extension API (see below).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable {α : Type} [MeasureSpace α]

namespace Pool

variable {P Q : Hy α → Hy ℝ → Prop}

theorem of_forall (h : ∀ x t, P x t) : Pool P := by
  refine ⟨fun _ => 0, Set.univ, .of_forall (.of_forall Set.mem_univ), .of_forall ?_, ?_,
    fun x t _ => h x t⟩
  · simp
  · simpa only [zero_pow (by decide : 2 ≠ 0), integral_zero] using (Bound.zero : 0 ≲ 1)

theorem mono (h : Pool P) (pq : ∀ x t, P x t → Q x t) : Pool Q := by
  obtain ⟨w, Z, hZ, i, b, h⟩ := h
  exact ⟨w, Z, hZ, i, b, fun x t hxt => pq x t (h x t hxt)⟩

-- Sum of squared envelopes.

private def add (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2)

private theorem add_sq (a b : ℝ) : add a b ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

private theorem le_add (a b : ℝ) : |a| ≤ |add a b| ∧ |b| ≤ |add a b| := by
  rw [← sq_le_sq, ← sq_le_sq, add_sq]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩

theorem and (hq : Pool Q) (hp : Pool P) : Pool (fun x t => Q x t ∧ P x t) := by
  obtain ⟨a, A, hA, ia, ba, hq⟩ := hq
  obtain ⟨b, B, hB, ib, bb, hp⟩ := hp
  refine ⟨fun x => add (a x) (b x), A ∩ B, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hA, hB] with i ha hb using ha.and hb
  · filter_upwards [ia, ib] with i ha hb
    simp only [add_sq]
    exact ha.add hb
  · refine (Bound.of_ev_eq ?_).trans (ba.add bb)
    filter_upwards [ia, ib] with i ha hb
    simp only [add_sq]
    exact integral_add ha hb
  · exact fun x t h => ⟨hq x t (h.mono fun hi => ⟨hi.1.1, (le_add ..).1.trans hi.2⟩),
      hp x t (h.mono fun hi => ⟨hi.1.2, (le_add ..).2.trans hi.2⟩)⟩

theorem mp (hp : Pool P) (h : Pool fun x t => P x t → Q x t) : Pool Q :=
  (hp.and h).mono fun _ _ u => u.2 u.1

end Pool

/-- Conjoin `Pool` hypotheses and work pointwise. -/
scoped macro "pool_with " "[" hs:term,* "]" : tactic => do
  let mut t ← `(tactic| apply Pool.of_forall)
  for h in hs.getElems do
    t ← `(tactic| (refine Pool.mp $h ?_; $t:tactic))
  return t

namespace Pool

theorem of_ae {P : Hy (α → Prop)} (h : Ev (∀ᵐ x, P x)) : Pool fun x _ => Ev (P x) := by
  refine ⟨fun _ => 0, {x | P x}, h, .of_forall (by simp), ?_, fun _ _ h => h.mono fun hi => hi.1⟩
  simpa only [zero_pow (by decide : 2 ≠ 0), integral_zero] using (Bound.zero : 0 ≲ 1)

variable {P : Hy α → Hy ℝ → Prop}

private theorem exists_gt {f w : α → ℝ} {Z : Set α} {K a : ℝ}
    (hZ : ∀ᵐ x, x ∈ Z) (hw : Integrable (fun x => w x ^ 2)) (hk : (∫ x, w x ^ 2) < K)
    (ha : 0 < a) (hf : a ≤ ∫ x, f x) :
    ∃ x, x ∈ Z ∧ a * w x ^ 2 < K * f x := by
  have kp : 0 < K := lt_of_le_of_lt (integral_nonneg fun _ => sq_nonneg _) hk
  have hi : Integrable f := by
    by_contra h
    rw [integral_undef h] at hf
    exact ha.not_ge hf
  by_contra! hn
  have H := integral_mono_ae (hi.const_mul K) (hw.const_mul a)
    (hZ.mono fun x hx => hn x hx)
  rw [integral_const_mul, integral_const_mul] at H
  exact lt_irrefl _ (show K * a < K * a from calc
    K * a ≤ K * ∫ x, f x := mul_le_mul_of_nonneg_left hf kp.le
    _ ≤ _ := H
    _ < a * K := mul_lt_mul_of_pos_left hk ha
    _ = _ := mul_comm ..)

/-- If a (signed) integral has a positive lower bound,
get a witness even subject to envelope conditions. -/
theorem witness (h : Pool P) {a : Hy ℝ} {f : Hy (α → ℝ)} (ha : Ev (0 < a))
    (hf : Ev (a ≤ ∫ x, f x)) :
    ∃ (x : Hy α) (t : Hy ℝ), P x t ∧ Ev (0 < f x) ∧ (a * t ^ 2 ≲ f x) := by
  obtain ⟨w, Z, hZ, i, ⟨C, hC, h⟩, p⟩ := h
  let K := C + 1
  have hK : C < K := lt_add_one _
  have kp : 0 < K := hC.trans hK
  obtain ⟨x, hx⟩ : ∃ x : Hy α, Ev (x ∈ Z ∧ a * w x ^ 2 < K * f x) := by
    apply (ev_exists (P := fun x => x ∈ Z ∧ a * w x ^ 2 < K * f x)).mp
    filter_upwards [ha, hf, hZ, i, h] with j ha hf hZ i h
    rw [abs_one, mul_one] at h
    exact exists_gt hZ i (((le_abs_self _).trans h).trans_lt hK) ha hf
  have fp : Ev (0 < f x) := by
    filter_upwards [ha, hx] with j ha hx
    exact pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg ha.le (sq_nonneg _)) hx.2) kp.le
  exact ⟨x, w x, p _ _ (hx.mono fun hi => ⟨hi.1, le_rfl⟩), fp, by
    apply Bound.of_at K
    filter_upwards [ha, hx, fp] with j ha hx fp
    rw [abs_of_nonneg (mul_nonneg ha.le (sq_nonneg _)), abs_of_pos fp]
    exact hx.2.le⟩

variable {a : Hy ℝ} {b : Budget}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (α → E)}

theorem norm_integral_budget (h : Pool fun x t => ‖f x‖ ≲[b] a * t ^ 2) :
    ‖∫ x, f x‖ ≲[b] a := by
  by_cases hp : Ev (0 < ‖∫ x, f x‖)
  · obtain ⟨x, t, h, hf, hb⟩ := h.witness hp (.of_forall (norm_integral_le_integral_norm f))
    ugrow [h, hf, hb]
  · ugrow [hp]

theorem norm_integral_little_budget (h : Pool fun x t => ‖f x‖ ≺₀[b] a * t ^ 2) :
    ‖∫ x, f x‖ ≺₀[b] a := by
  by_cases hp : Ev (0 < ‖∫ x, f x‖)
  · obtain ⟨x, t, h, hf, hb⟩ := h.witness hp (.of_forall (norm_integral_le_integral_norm f))
    ugrow [h, hf, hb]
  · ugrow [hp]

theorem norm_integral (h : Pool fun x t => ‖f x‖ ≲ a * t ^ 2) :
    ‖∫ x, f x‖ ≲ a :=
  Budget.bound_base.mp (norm_integral_budget (h.mono fun _ _ => Budget.bound_base.mpr))

theorem norm_integral_little (h : Pool fun x t => ‖f x‖ ≺₀ a * t ^ 2) :
    ‖∫ x, f x‖ ≺₀ a :=
  Budget.little_base.mp (norm_integral_little_budget (h.mono fun _ _ => Budget.little_base.mpr))

theorem integral_budget {f : Hy (α → ℝ)} (h : Pool fun x t => f x ≲[b] a * t ^ 2) :
    (∫ x, f x) ≲[b] a := by
  have k : ‖∫ x, f x‖ ≲[b] a :=
    norm_integral_budget (h.mono fun _ _ p => by ugrow [p])
  ugrow [k]

theorem integral {f : Hy (α → ℝ)} (h : Pool fun x t => f x ≲ a * t ^ 2) :
    (∫ x, f x) ≲ a := by
  have k : ‖∫ x, f x‖ ≲ a :=
    norm_integral (h.mono fun _ _ p => by ugrow [p])
  ugrow [k]

theorem integral_little_budget {f : Hy (α → ℝ)} (h : Pool fun x t => f x ≺₀[b] a * t ^ 2) :
    (∫ x, f x) ≺₀[b] a := by
  have k : ‖∫ x, f x‖ ≺₀[b] a :=
    norm_integral_little_budget (h.mono fun _ _ p => by ugrow [p])
  ugrow [k]

theorem integral_little {f : Hy (α → ℝ)} (h : Pool fun x t => f x ≺₀ a * t ^ 2) :
    (∫ x, f x) ≺₀ a := by
  have k : ‖∫ x, f x‖ ≺₀ a :=
    norm_integral_little (h.mono fun _ _ p => by ugrow [p])
  ugrow [k]

end

section
variable {E : Type} [Norm E] {f : Hy (α → E)}

theorem ltwo_budget (h : Pool fun x t => ‖f x‖ ≲[b] a * t) : Slab.ltwo f ≲[b] a := by
  have k : (∫ x, ‖f x‖ ^ 2) ≲[b] a ^ 2 :=
    integral_budget (h.mono fun _ _ p => by ugrow [p])
  unfold Slab.ltwo
  ugrow [k]

theorem ltwo (h : Pool fun x t => ‖f x‖ ≲ a * t) : Slab.ltwo f ≲ a := by
  have k : (∫ x, ‖f x‖ ^ 2) ≲ a ^ 2 :=
    integral (h.mono fun _ _ p => by ugrow [p])
  unfold Slab.ltwo
  ugrow [k]

theorem ltwo_little_budget (h : Pool fun x t => ‖f x‖ ≺₀[b] a * t) : Slab.ltwo f ≺₀[b] a := by
  have k : (∫ x, ‖f x‖ ^ 2) ≺₀[b] a ^ 2 :=
    integral_little_budget (h.mono fun _ _ p => by ugrow [p])
  unfold Slab.ltwo
  ugrow [k]

theorem ltwo_little (h : Pool fun x t => ‖f x‖ ≺₀ a * t) : Slab.ltwo f ≺₀ a := by
  have k : (∫ x, ‖f x‖ ^ 2) ≺₀ a ^ 2 :=
    integral_little (h.mono fun _ _ p => by ugrow [p])
  unfold Slab.ltwo
  ugrow [k]

end

section

-- Paying the L² scale obtains a pointwise bound in the filter.

variable {E : Type} [Norm E]

theorem ltwo_bound {f : Hy (α → E)} (hf : Ev (Integrable (fun x => ‖f x‖ ^ 2))) :
    Pool fun x t => ‖f x‖ ≲ Slab.ltwo f * t := by
  let d : Hy ℝ := Slab.ltwo f
  have eq [UIdx] : d ^ 2 = ∫ x, ‖f x‖ ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨fun x => ‖f x‖ / d, {x | d = 0 → ‖f x‖ = 0}, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hf] with i hi
    by_cases hd : d = 0
    · have e := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hi).mp
        (by rw [← eq, hd, sq, mul_zero])
      exact e.mono fun _ hx _ => sq_eq_zero_iff.mp hx
    · exact .of_forall fun _ h => (hd h).elim
  · filter_upwards [hf] with i hi
    simp only [div_pow]
    exact hi.div_const _
  · apply Bound.of_abs_le
    exact .of_forall (by
      simp only [div_pow, integral_div, ← eq]
      by_cases hd : d ^ 2 = 0
      · simp [hd]
      · simp [hd])
  · intro x t h
    have e : Ev (d = 0 → ‖f x‖ = 0) := h.mono fun a => a.1
    have g : Ev (|‖f x‖ / d| ≤ |t|) := h.mono fun a => a.2
    by_cases hd : Ev (d = 0)
    · ugrow [show Ev (‖f x‖ = 0) from hd.mp e]
    · ugrow [hd, g]

end

theorem of_lone {f : Hy (α → ℝ)} (hf : Ev (Integrable f)) (hn : Ev (∀ x, 0 ≤ f x)) :
    Pool fun x t => f x ≲ (∫ y, f y) * t ^ 2 := by
  let g : Hy (α → ℝ) := fun x => Real.sqrt (f x)
  have e : Ev ((fun x => ‖g x‖ ^ 2) = f) := by
    filter_upwards [hn] with i hi
    funext x
    exact (sq_abs _).trans (Real.sq_sqrt (hi x))
  have eg : Ev (Slab.ltwo g = Real.sqrt (∫ y, f y)) :=
    e.mono fun h => congrArg _ (congrArg (fun u => ∫ y, u y) h)
  have hi : Ev (Integrable fun x => ‖g x‖ ^ 2) := by
    filter_upwards [e, hf] with i e hf
    rwa [e]
  pool_with [ltwo_bound hi]
  intro x t p
  ugrow [eg, p, show Ev (‖g x‖ ^ 2 = f x) from e.mono fun h => congrFun h x]

end Pool

end

/-! ## Hilbert core API

* `Line` = linear on tests. `Lens` = a dense linear map of tests into a normed space.
* `Core.Valid`: `ι` a lens, `dot` computes inner product.
* Constructors `Core.valid` (from positive bilinear) etc.
* Real extension principles `map_rule`, `form_rule`.
* Uniform versions at end (`map_bound`, `form_bound`).
-/

section

variable {α : Type} [AddCommGroup α] [Module ℝ α]

def Line {E : Type} [AddCommGroup E] [Module ℝ E] (ok : α → Prop) (f : α → E) : Prop :=
  ∀ (c : ℝ) ⦃x y⦄, ok x → ok y → f (c • x + y) = c • f x + f y

structure LinearDomain (ok : α → Prop) : Prop where
  zero : ok 0
  mix (c : ℝ) {x y} : ok x → ok y → ok (c • x + y)

variable {ok : α → Prop} {x y : α}

namespace LinearDomain

theorem add (d : LinearDomain ok) (hx : ok x) (hy : ok y) : ok (x + y) := by
  simpa only [one_smul] using d.mix 1 hx hy

theorem smul (d : LinearDomain ok) (r : ℝ) (hx : ok x) : ok (r • x) := by
  simpa only [add_zero] using d.mix r hx d.zero

theorem neg (d : LinearDomain ok) (hx : ok x) : ok (-x) := by
  simpa only [neg_one_smul] using d.smul (-1) hx

theorem sub (d : LinearDomain ok) (hx : ok x) (hy : ok y) : ok (x - y) := by
  rw [sub_eq_add_neg]
  exact d.add hx (d.neg hy)

def submodule (d : LinearDomain ok) : Submodule ℝ α where
  carrier := {x | ok x}
  add_mem' := d.add
  smul_mem' c _ := d.smul c
  zero_mem' := d.zero

end LinearDomain

namespace Line

variable {E : Type} [AddCommGroup E] [Module ℝ E] {f : α → E}

theorem add (h : Line ok f) (hx : ok x) (hy : ok y) : f (x + y) = f x + f y := by
  simpa only [one_smul] using h 1 hx hy

theorem zero (h : Line ok f) (hz : ok 0) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← h.add hz hz, add_zero, add_zero]

theorem smul (h : Line ok f) (hz : ok 0) (r : ℝ) (hx : ok x) : f (r • x) = r • f x := by
  simpa only [h.zero hz, add_zero] using h r hx hz

theorem neg (h : Line ok f) (hz : ok 0) (hx : ok x) : f (-x) = -f x := by
  simpa only [neg_one_smul] using h.smul hz (-1) hx

theorem sub (h : Line ok f) (hx : ok x) (hy : ok y) : f (x - y) = f x - f y := by
  simpa only [neg_one_smul, neg_add_eq_sub] using h (-1) hy hx

def linear (h : Line ok f) (d : LinearDomain ok) : d.submodule →ₗ[ℝ] E where
  toFun x := f x
  map_add' x y := h.add x.property y.property
  map_smul' c x := h.smul d.zero c x.property

end Line

/-- Dense linear view into a normed space. -/
structure Lens {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ok : α → Prop) (i : α → E) : Prop extends LinearDomain ok where
  lin : Line ok i
  dense : Dense (i '' {x | ok x})

structure Core.Valid (c : Core α) : Prop extends Lens c.ok c.ι where
  inner {x y : α} : c.ok x → c.ok y → ⟪c.ι x, c.ι y⟫_ℝ = c.dot x y

namespace Lens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : α → E} (h : Lens ok i)

theorem map_zero (h : Lens ok i) : i 0 = 0 := h.lin.zero h.zero

theorem map_add (h : Lens ok i) (hx : ok x) (hy : ok y) : i (x + y) = i x + i y :=
  h.lin.add hx hy

theorem map_sub (h : Lens ok i) (hx : ok x) (hy : ok y) : i (x - y) = i x - i y :=
  h.lin.sub hx hy

theorem map_smul (h : Lens ok i) (r : ℝ) (hx : ok x) : i (r • x) = r • i x :=
  h.lin.smul h.zero r hx

include h

theorem approx (v : E) {ε : ℝ} (hε : 0 < ε) : ∃ x, ok x ∧ ‖i x - v‖ < ε := by
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h.dense.exists_dist_lt v hε
  rw [dist_comm, dist_eq_norm] at e
  exact ⟨x, hx, e⟩

theorem induct {p : E → Prop} (hc : IsClosed {v | p v}) (hp : ∀ ⦃x⦄, ok x → p (i x))
    (v : E) : p v :=
  closure_minimal (Set.image_subset_iff.mpr hp) hc (h.dense v)

theorem ext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E →L[ℝ] F}
    (eq : ∀ ⦃x⦄, ok x → f (i x) = g (i x)) : f = g :=
  ContinuousLinearMap.ext (h.induct (isClosed_eq f.continuous g.continuous) eq)

end Lens

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {i : α → E}

omit [AddCommGroup α] [Module ℝ α] in
theorem inner_ext_of_dense (d : Dense (i '' {x | ok x})) {u v : E}
    (eq : ∀ ⦃x⦄, ok x → ⟪u, i x⟫_ℝ = ⟪v, i x⟫_ℝ) : u = v := by
  apply ext_inner_right ℝ
  have hc : IsClosed {w | ⟪u, w⟫_ℝ = ⟪v, w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id') (continuous_const.inner continuous_id')
  intro w
  refine closure_minimal ?_ hc (d w)
  exact Set.image_subset_iff.mpr eq

theorem Lens.inner_ext (h : Lens ok i) {u v : E}
    (eq : ∀ ⦃x⦄, ok x → ⟪u, i x⟫_ℝ = ⟪v, i x⟫_ℝ) : u = v :=
  inner_ext_of_dense h.dense eq

namespace Core

theorem Valid.norm {c : Core α} (h : c.Valid) (hx : c.ok x) : ‖c.ι x‖ = c.mag x := by
  rw [mag, ← h.inner hx hx, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem valid_of_realizable (c : Core α) (d : LinearDomain c.ok)
    (lin : ∀ ⦃y⦄, c.ok y → Line c.ok (fun x => c.dot x y)) (r : c.Realizable) : c.Valid := by
  have hd : Dense (c.ι '' {x | c.ok x}) := (c.pick.property r).2
  have hi {x y} (hx : c.ok x) (hy : c.ok y) : ⟪c.ι x, c.ι y⟫_ℝ = c.dot x y :=
    (c.pick.property r).1 x hx y hy
  refine ⟨⟨d, ?_, hd⟩, hi⟩
  intro a x y hx hy
  apply inner_ext_of_dense hd
  intro z hz
  rw [hi (d.mix a hx hy) hz, inner_add_left, real_inner_smul_left, hi hx hz, hi hy hz]
  exact lin hz a hx hy

open UniformSpace in
theorem valid (c : Core α) (d : LinearDomain c.ok)
    (symm : ∀ ⦃x y⦄, c.ok x → c.ok y → c.dot x y = c.dot y x)
    (nonneg : ∀ ⦃x⦄, c.ok x → 0 ≤ c.dot x x)
    (lin : ∀ ⦃y⦄, c.ok y → Line c.ok (fun x => c.dot x y)) : c.Valid := by
  classical
  apply valid_of_realizable c d lin
  let ip : PreInnerProductSpace.Core ℝ d.submodule :=
    { inner := fun x y => c.dot x y
      conj_inner_symm := fun x y => symm y.property x.property
      re_inner_nonneg := fun x => nonneg x.property
      add_left := fun x y z => (lin z.property).add x.property y.property
      smul_left := fun x y a => (lin y.property).smul d.zero a x.property }
  let : SeminormedAddCommGroup d.submodule :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let := InnerProductSpace.ofCore ip
  let f : α → Completion d.submodule := fun x =>
    if hx : c.ok x then (⟨x, hx⟩ : d.submodule) else 0
  have e {x} (hx : c.ok x) : f x = ((⟨x, hx⟩ : d.submodule) : Completion d.submodule) :=
    dite_eq_left hx
  refine ⟨{ E := Completion d.submodule, φ := f }, ?_, ?_⟩
  · intro x hx y hy
    change ⟪f x, f y⟫_ℝ = _
    rw [e hx, e hy, Completion.inner_coe]
    rfl
  · apply (Completion.denseRange_coe (α := d.submodule)).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, x.property, e x.property⟩

end Core
end

/-! ## Real extension lemmas -/

section

variable {α β : Type} [AddCommGroup α] [Module ℝ α] [AddCommGroup β] [Module ℝ β]
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {ok : α → Prop} {i : α → E} {K : ℝ}

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {f : α → F}

-- Scaling off the unit ball.

theorem Lens.scale (h : Lens ok i) (lin : Line ok f)
    (b : ∀ ⦃x⦄, ok x → ‖i x‖ ≤ 1 → ‖f x‖ ≤ K) ⦃x⦄ (hx : ok x) :
    ‖f x‖ ≤ K * ‖i x‖ := by
  have hm : ∀ t, ‖i x‖ < t → ‖f x‖ ≤ K * t := by
    intro t ht
    have tp : 0 < t := (norm_nonneg _).trans_lt ht
    have hb : ‖i (t⁻¹ • x)‖ ≤ 1 := by
      rw [h.map_smul _ hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr tp.le),
        inv_mul_le_iff₀ tp, mul_one]
      exact ht.le
    have hf := b (h.smul _ hx) hb
    rw [lin.smul h.zero t⁻¹ hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr tp.le),
      inv_mul_le_iff₀ tp, mul_comm t] at hf
    exact hf
  have ht : Tendsto id (𝓝[>] ‖i x‖) (𝓝 ‖i x‖) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ge_of_tendsto (tendsto_const_nhds.mul ht) (eventually_mem_nhdsWithin.mono hm)

theorem Lens.extend [CompleteSpace F] (h : Lens ok i) (lin : Line ok f)
    (b : ∀ ⦃x⦄, ok x → ‖f x‖ ≤ K * ‖i x‖) :
    ∃ A : E →L[ℝ] F, ∀ ⦃x⦄, ok x → A (i x) = f x := by
  let i' := h.lin.linear h.toLinearDomain
  let f' := lin.linear h.toLinearDomain
  have d : DenseRange i' := h.dense.mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
  have B (x) : ‖f' x‖ ≤ K * ‖i' x‖ := b x.property
  exact ⟨f'.extendOfNorm i', fun x hx => LinearMap.extendOfNorm_eq d ⟨K, B⟩ ⟨x, hx⟩⟩

theorem Lens.opNorm_le (h : Lens ok i) (hp : 0 ≤ K) {A : E →L[ℝ] F}
    (b : ∀ ⦃x⦄, ok x → ‖A (i x)‖ ≤ K * ‖i x‖) : ‖A‖ ≤ K :=
  A.opNorm_le_bound hp (h.induct (isClosed_le A.continuous.norm
    (continuous_const.mul continuous_norm)) b)

theorem Lens.compose (h : Lens ok i) (A : E →L[ℝ] F) : Line ok (fun x => A (i x)) := by
  intro c x y hx hy
  dsimp only
  rw [h.lin c hx hy, _root_.map_add, _root_.map_smul]

theorem Lens.opNorm_unit (h : Lens ok i) {A : E →L[ℝ] F}
    (b : ∀ ⦃x⦄, ok x → ‖i x‖ ≤ 1 → ‖A (i x)‖ ≤ K) : ‖A‖ ≤ K :=
  h.opNorm_le ((norm_nonneg _).trans (b h.zero (by rw [h.map_zero, norm_zero]; exact zero_le_one)))
    (h.scale (h.compose A) b)

-- A witness for the operator norm on tests.

theorem Lens.op_witness (h : Lens ok i) (A : E →L[ℝ] F) :
    ∃ x, ok x ∧ ‖i x‖ ≤ 1 ∧ ‖A‖ ≤ 2 * ‖A (i x)‖ := by
  rcases (norm_nonneg A).eq_or_lt with hz | hp
  · exact ⟨0, h.zero, by rw [h.map_zero, norm_zero]; exact zero_le_one,
      hz.ge.trans (mul_nonneg zero_le_two (norm_nonneg _))⟩
  by_contra! hn
  refine (half_lt_self hp).not_ge (h.opNorm_unit fun x hx hx' => ?_)
  rw [le_div_iff₀' zero_lt_two]
  exact (hn x hx hx').le

variable [CompleteSpace F] {c : Core α}

theorem Core.Valid.map_rule (h : c.Valid) (lin : Line c.ok f)
    (b : ∀ ⦃x⦄, c.ok x → ‖f x‖ ≤ K * ‖c.ι x‖) :
    c.HasMap f (c.map f) := by
  have hm : ∃ A, c.HasMap f A := h.extend lin b
  rw [map, dite_eq_left hm]
  exact hm.choose_spec

theorem Core.Valid.map_unit (h : c.Valid) (lin : Line c.ok f)
    (b : ∀ ⦃x⦄, c.ok x → ‖c.ι x‖ ≤ 1 → ‖f x‖ ≤ K) :
    c.HasMap f (c.map f) ∧ ‖c.map f‖ ≤ K := by
  have r := h.map_rule lin (h.scale lin b)
  exact ⟨r, h.opNorm_unit fun x hx t => (r hx).symm ▸ b hx t⟩

end

section
variable [InnerProductSpace ℝ E]

open InnerProductSpace

theorem Lens.norm_le (h : Lens ok i) (hp : 0 ≤ K) {v : E}
    (b : ∀ ⦃x⦄, ok x → |⟪v, i x⟫_ℝ| ≤ K * ‖i x‖) : ‖v‖ ≤ K := by
  rw [← (toDualMap ℝ E).norm_map v]
  exact h.opNorm_le hp b

theorem Lens.norm_unit (h : Lens ok i) {v : E}
    (b : ∀ ⦃x⦄, ok x → ‖i x‖ ≤ 1 → |⟪v, i x⟫_ℝ| ≤ K) : ‖v‖ ≤ K := by
  rw [← (toDualMap ℝ E).norm_map v]
  exact h.opNorm_unit b

theorem Lens.norm_witness (h : Lens ok i) (v : E) :
    ∃ x, ok x ∧ ‖i x‖ ≤ 1 ∧ ‖v‖ ≤ 2 * |⟪v, i x⟫_ℝ| := by
  rw [← (toDualMap ℝ E).norm_map v]
  exact h.op_witness _

end

structure Bilin (ok : α → Prop) (ok' : β → Prop) (a : α → β → ℝ) : Prop where
  left : ∀ ⦃y⦄, ok' y → Line ok (fun x => a x y)
  right : ∀ ⦃x⦄, ok x → Line ok' (a x)

namespace Core.Valid

variable {c : Core α} {d : Core β} {a : α → β → ℝ}

open InnerProductSpace

theorem form_rule (h : c.Valid) (g : d.Valid) (lin : Bilin c.ok d.ok a)
    (b : ∀ ⦃x⦄, c.ok x → ∀ ⦃y⦄, d.ok y → |a x y| ≤ K * ‖c.ι x‖ * ‖d.ι y‖) :
    c.HasForm d a (c.form d a) := by
  let f : α → d.Space := fun x => (toDual ℝ _).symm (d.map (a x))
  have e {x y} (hx : c.ok x) (hy : d.ok y) : ⟪f x, d.ι y⟫_ℝ = a x y :=
    toDual_symm_apply.trans (g.map_rule (lin.right hx) (b hx) hy)
  have l : Line c.ok f := by
    intro r x x' hx hx'
    apply g.inner_ext
    intro y hy
    rw [e (h.mix r hx hx') hy, inner_add_left, real_inner_smul_left, e hx hy, e hx' hy]
    exact lin.left hy r hx hx'
  have bf {x} (hx : c.ok x) : ‖f x‖ ≤ |K| * ‖c.ι x‖ := by
    apply g.norm_le (by positivity)
    intro y hy
    rw [e hx hy]
    exact (b hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨A, r⟩ := h.extend l @bf
  have hm : ∃ A, c.HasForm d a A := ⟨A, fun _ hx _ hy => by rw [r hx]; exact e hx hy⟩
  rw [form, dite_eq_left hm]
  exact hm.choose_spec

theorem form_unit (h : c.Valid) (g : d.Valid) (lin : Bilin c.ok d.ok a)
    (b : ∀ ⦃x⦄, c.ok x → ‖c.ι x‖ ≤ 1 → ∀ ⦃y⦄, d.ok y → ‖d.ι y‖ ≤ 1 → |a x y| ≤ K) :
    c.HasForm d a (c.form d a) ∧ ‖c.form d a‖ ≤ K := by
  have r := h.form_rule g lin (K := K) (fun x hx => g.scale (lin.right hx)
    (fun y hy ty => h.scale (lin.left hy) (fun _ hx tx => b hx tx hy ty) hx))
  refine ⟨r, h.opNorm_unit fun _ hx tx => g.norm_unit fun _ hy ty => ?_⟩
  rw [r hx hy]
  exact b hx tx hy ty

-- Symmetry.

theorem adj_eq_of_inner (h : c.Valid) (g : d.Valid)
    {A : c.Space →L[ℝ] d.Space} {B : d.Space →L[ℝ] c.Space}
    (e : ∀ ⦃x⦄, c.ok x → ∀ ⦃y⦄, d.ok y →
      ⟪A (c.ι x), d.ι y⟫_ℝ = ⟪B (d.ι y), c.ι x⟫_ℝ) : adj A = B := by
  refine g.ext fun y hy => h.inner_ext fun x hx => ?_
  rw [adj, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  exact e hx hy

end Core.Valid

end

/-! ## Uniform estimates on cores -/

section

variable {α β : Type} [AddCommGroup α] [Module ℝ α] [AddCommGroup β] [Module ℝ β]
variable {E F : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedAddCommGroup F]
  [∀ [UIdx], NormedSpace ℝ F]
variable {ok : Hy (α → Prop)} {i : Family (α → E)}

section
variable [∀ [UIdx], NormedSpace ℝ E]

theorem lens_op (h : Ev (Lens ok i)) (A : Family (E →L[ℝ] F)) :
    ∃ x : Hy α, Ev (ok x) ∧ (‖i x‖ ≲ 1) ∧ (‖A‖ ≲ ‖A (i x)‖) := by
  have hw : Ev (∃ x, ok x ∧ ‖i x‖ ≤ 1 ∧ ‖A‖ ≤ 2 * ‖A (i x)‖) :=
    h.mono fun hi => hi.op_witness _
  obtain ⟨x, hx⟩ := ev_exists.mp hw
  obtain ⟨hx, hs⟩ := ev_and.mp hx
  exact ⟨x, hx, by ugrow [hs], by ugrow [hs]⟩

theorem lens_approx (h : Ev (Lens ok i)) (v : Family E) {ε : Hy ℝ} (hε : Ev (0 < ε)) :
    ∃ x : Hy α, Ev (ok x) ∧ Ev (‖i x - v‖ < ε) := by
  have hw : Ev (∃ x, ok x ∧ ‖i x - v‖ < ε) := by
    filter_upwards [h, hε] with j h he using h.approx v he
  obtain ⟨x, hx⟩ := ev_exists.mp hw
  exact ⟨x, ev_and.mp hx⟩

end

theorem lens_norm [∀ [UIdx], InnerProductSpace ℝ E]
    (h : Ev (Lens ok i)) (v : Family E) :
    ∃ x : Hy α, Ev (ok x) ∧ (‖i x‖ ≲ 1) ∧ (‖v‖ ≲ ⟪v, i x⟫_ℝ) := by
  have hw : Ev (∃ x, ok x ∧ ‖i x‖ ≤ 1 ∧ ‖v‖ ≤ 2 * |⟪v, i x⟫_ℝ|) :=
    h.mono fun hi => hi.norm_witness _
  obtain ⟨x, hx⟩ := ev_exists.mp hw
  obtain ⟨hx, hs⟩ := ev_and.mp hx
  exact ⟨x, hx, by ugrow [hs], by ugrow [hs]⟩

variable [∀ [UIdx], CompleteSpace F]
variable {c : Hy (Core α)} {d : Hy (Core β)} {a : Hy (α → β → ℝ)}
variable {f : Family (α → F)} {k : Hy ℝ} {b : Budget}

theorem map_bound_budget
    (h : Ev c.Valid) (lin : Ev (Line c.ok f))
    (bd : ∀ x : Hy α, Ev (c.ok x) → (‖c.ι x‖ ≲ 1) → (‖f x‖ ≲[b] k)) :
    Ev (c.HasMap f (c.map f)) ∧ (‖c.map f‖ ≲[b] k) := by
  obtain ⟨C, hC, _, hb⟩ := b.uniform (fun x => c.ok x ∧ ‖c.ι x‖ ≤ 1) (fun x => ‖f x‖)
    (fun _ => k) (by
      intro x hx
      obtain ⟨p, q⟩ := ev_and.mp hx
      exact bd x p (by ugrow [q]))
  have hw : Ev (c.HasMap f (c.map f) ∧ ‖c.map f‖ ≤ C * |k|) := by
    filter_upwards [h, lin, hb] with j h l u
    exact h.map_unit l fun x p q => (le_abs_self _).trans (u x ⟨p, q⟩)
  obtain ⟨w, v⟩ := ev_and.mp hw
  exact ⟨w, by ugrow [hC, v]⟩

theorem form_bound_budget
    (h : Ev c.Valid) (g : Ev d.Valid) (lin : Ev (Bilin c.ok d.ok a))
    (bd : ∀ (x : Hy α) (y : Hy β), Ev (c.ok x) → Ev (d.ok y) →
      (‖c.ι x‖ ≲ 1) → (‖d.ι y‖ ≲ 1) → (a x y ≲[b] k)) :
    Ev (c.HasForm d a (c.form d a)) ∧ (‖c.form d a‖ ≲[b] k) := by
  obtain ⟨C, hC, _, hb⟩ := b.uniform
    (fun z : α × β => (c.ok z.1 ∧ d.ok z.2) ∧ ‖c.ι z.1‖ ≤ 1 ∧ ‖d.ι z.2‖ ≤ 1)
    (fun z => a z.1 z.2) (fun _ => k) (by
      intro z hz
      obtain ⟨p, q⟩ := ev_and.mp hz
      obtain ⟨p₁, p₂⟩ := ev_and.mp p
      exact bd z.1 z.2 p₁ p₂ (by ugrow [q]) (by ugrow [q]))
  have hw : Ev (c.HasForm d a (c.form d a) ∧ ‖c.form d a‖ ≤ C * |k|) := by
    filter_upwards [h, g, lin, hb] with j h g l u
    exact h.form_unit g l fun x p s y q t => u (x, y) ⟨⟨p, q⟩, s, t⟩
  obtain ⟨w, v⟩ := ev_and.mp hw
  exact ⟨w, by ugrow [hC, v]⟩

theorem map_bound
    (h : Ev c.Valid) (lin : Ev (Line c.ok f))
    (bd : ∀ x : Hy α, Ev (c.ok x) → (‖c.ι x‖ ≲ 1) → (‖f x‖ ≲ k)) :
    Ev (c.HasMap f (c.map f)) ∧ (‖c.map f‖ ≲ k) := by
  rw [← Budget.bound_base]
  exact map_bound_budget h lin (fun x p q => Budget.bound_base.mpr (bd x p q))

theorem form_bound
    (h : Ev c.Valid) (g : Ev d.Valid) (lin : Ev (Bilin c.ok d.ok a))
    (bd : ∀ (x : Hy α) (y : Hy β), Ev (c.ok x) → Ev (d.ok y) →
      (‖c.ι x‖ ≲ 1) → (‖d.ι y‖ ≲ 1) → (a x y ≲ k)) :
    Ev (c.HasForm d a (c.form d a)) ∧ (‖c.form d a‖ ≲ k) := by
  rw [← Budget.bound_base]
  exact form_bound_budget h g lin (fun x y p q s t => Budget.bound_base.mpr (bd x y p q s t))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
