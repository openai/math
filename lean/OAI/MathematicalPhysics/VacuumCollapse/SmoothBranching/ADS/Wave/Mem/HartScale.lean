module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartScaleCore

/-!
# Orbital scale estimates; pin operators

Utilities for the Hartree solver of the reflecting proof.

* `oest`, an estimate tactic at the level of Sobolev norms of oscillator
  wavefunctions (and scalar estimates). Works with monomial scales.
* Axis reflections. `Hart.mirror`, pullback by the reflection.
* Position, momentum, and leading pin operators. In particular
  `Hart.kip2_yOp`, `kip2_pOp`, `comm_yOp_pOp`, `qRot_yOp`, `mirror_pinLead`.

## Estimate tactic

For example, with `open ADS ADS.Wave.Mem ADS.ZoomCalc`:

```lean
variable [Zoom] [GenericTheory] [IntegrationTheory] [SobTheory]

example {ι : Type} (s : Finset ι) (j : ℕ) (a b : K) (w : ι → K → Orbital)
    (cl : ∀ i ∈ s, Clear 10 (w i))
    (small : ∀ i ∈ s, ∀ x, sob j (w i x) ≲ₖ[haze] a) :
    sob j (oint circleZ (fun x => ∑ i ∈ s, b • w i x)) ≲ₖ[haze] a * b := by
  oest (width := 10) [small]
```

* Goals `≲ₖ[b]` (upper bounds; also `≺ₖ₀[b]`; and `≺ₖ[b]` leaving
  nonzero goal). Default budget style `≲ₖ` of course also works.
* Syntax `oest (width := r) only [h1, h2, ...]`; parts optional.
  As for `oclear` (see `Hart.Util`) for **side conditions**, such as
  joint liftability at a certain bandwidth. **Scale estimates** should
  always be supplied as explicit hints, e.g. `[small]` above, or via
  the `oest` rule attribute.

Rules and estimate hints:

* Upper bounds (`≲`, or `≺₀`/`≺`/`≐`), applied as rewrite rules
  inside the LHS. Can have binders. Budget should match goal, or can be
  the base budget (then for a different goal budget, only non-strict
  upper bound used).
* Also `BoundVia x p f`. Reduces scale of x to scale of f(i) where i
  satisfies p; the latter scale needs to be uniform in i.
* Supply fully typed terms (can have implicit binders, may need @).
  For a new operation can also tag the lemma with `@[oest]`; like
  `@[oclear]`, consider global vs local attribute, visibility and
  non-overlap. Indexed by lhs head, e.g. `sob`; attributed rules can also
  discriminate on head of last argument. As in `oclear`, unassigned
  ℝ arguments get the width (default 0).
* Stops on target atoms (see below). Then tries explicit hints (in supplied
  order), then attributed rules; then auto-recurses on addition and
  multiplication. No backtracking after matching.
* Rules supplied in this file include `sob` of addition, scalar
  multiplication, `kProj`, `star`, `qRot`, sums, `oint`; route
  `KC.abs` of `kip2` through `knorm2`, route `knorm2` to `sob 0`.
  Depends on assembled contract instances such as `SobTheory` being
  available. Check the lemmas if an expected rule is not firing.

Scales:

* RHS target best a product of atomic K expressions, e.g., `δ * sob j u`.
  Its atoms (parsed through product, abs and literal squares) are used as
  stopping points when estimating expressions.
* Calculates an explicit scale for LHS by the rules and hints, aiming for
  monomials in the target atoms. E.g., estimates `f+g` with the same scale
  as `f` and `g` if those coincide, or the sum-of-absolute-values scale
  otherwise. Also handles zero and one factors. Tracks strict gain flags.
  Leaves residual scalar comparison if not matched with target.
* Use for small-degree monomials, routable without search. Consistent
  syntax/instances important as usual; low transparency; syntactic
  indexing and binder-independence checks. For general scalar arithmetic,
  crossing budgets etc. consider `kgrow`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

open scoped OEst ZoomCalc.KGrow

set_option autoImplicit false

public section

open ZoomCalc Pack Ultra

variable [Zoom]

/-! ## Basic estimates and automation rules -/

namespace OEst

variable (x y : K)

@[oest] theorem base_abs : |x| ≲ₖ x := KBound.rfl.abs
@[oest] theorem base_neg : -x ≲ₖ x := KBound.rfl.neg
@[oest] theorem base_sub : x - y ≲ₖ x + -y := by rw [sub_eq_add_neg]

@[oest] theorem base_sq : x ^ 2 ≲ₖ x * x := by rw [pow_two]

@[oest] theorem base_real (c : ℝ) : K.real c ≲ₖ 1 := KBound.real _
@[oest] theorem base_cos : K.cos x ≲ₖ 1 := by kgrow []
@[oest] theorem base_sin : K.sin x ≲ₖ 1 := by kgrow []
@[oest] theorem base_pi : K.pi ≲ₖ 1 := by kgrow []

@[oest] theorem base_nat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : K) ≲ₖ 1 := by
  change (n : K) ≲ₖ 1
  kgrow []

variable (z w : KC)
open scoped ComplexConjugate

@[oest] theorem abs_re : z.re ≲ₖ z.abs := by kgrow []
@[oest] theorem abs_im : z.im ≲ₖ z.abs := by kgrow []
@[oest] theorem abs_ofK : (x : KC).abs ≲ₖ x := by rw [KC.abs_ofK]; exact base_abs _
@[oest] theorem abs_zero : (0 : KC).abs ≲ₖ 0 := by rw [KC.abs_zero]
@[oest] theorem abs_one : (1 : KC).abs ≲ₖ 1 := by rw [KC.abs_one]
@[oest] theorem abs_I : KC.I.abs ≲ₖ 1 := by rw [KC.abs_I]
@[oest] theorem abs_phase : (KC.phase x).abs ≲ₖ 1 := by rw [KC.abs_phase]
@[oest] theorem abs_add : (z+w).abs ≲ₖ z.abs + w.abs := by kgrow []
@[oest] theorem abs_neg : (-z).abs ≲ₖ z.abs := by rw [KC.abs_neg]
@[oest] theorem abs_sub : (z-w).abs ≲ₖ z.abs + w.abs := by
  rw [sub_eq_add_neg]; simpa only [KC.abs_neg] using abs_add z (-w)
@[oest] theorem abs_conj : (conj z).abs ≲ₖ z.abs := by rw [KC.abs_conj]
@[oest] theorem abs_mul : (z*w).abs ≲ₖ z.abs * w.abs := by rw [KC.abs_mul]
@[oest] theorem abs_smul : (x • z).abs ≲ₖ |x| * z.abs := by
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]

end OEst

variable {ι : Type}

namespace BoundVia

theorem sum (s : Finset ι) (f : ι → K) :
    BoundVia (∑ i ∈ s, f i) (· ∈ s) f := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · left; simp
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => |f i|) hs
  exact .inr ⟨i,hi,KBound.sum (fun j hj => KBound.of_abs_le (h j hj))⟩

theorem of {x y : K} {p : ι → Prop} {f : ι → K}
    (h : BoundVia y p f) (k : x ≲ₖ y) : BoundVia x p f := by
  rcases h with rfl | ⟨i,hi,l⟩
  · exact .inl (kbound_zero_iff.mp k)
  exact .inr ⟨i,hi,k.trans l⟩

attribute [oest] sum

@[oest] theorem abs_sum (s : Finset ι) (f : ι → KC) :
    BoundVia (∑ i ∈ s, f i).abs (· ∈ s) (fun i => (f i).abs) := by
  classical
  refine (sum s _).of (.of_le (KC.abs_nonneg _) ?_)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (KC.abs_add_le _ _).trans (add_le_add le_rfl ih)

@[oest] theorem circle_mass : circleZ.mass ≲ₖ 1 := by rw [circleZ_mass]

@[oest] theorem unit_mass {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] :
    (unitZ : MeasureZ A).mass ≲ₖ 1 := by rw [unitZ_mass]

variable [GenericTheory]
    {R : Type} [Reps ι R] {μ : MeasureZ ι} [μ.Finite]

@[oest] theorem integral {f : ι → K} (h : LiftsOn f μ.set) :
    BoundVia (integralZ μ f) (· ∈ μ.set) (fun i => μ.mass * f i) := by
  rcases size_integralZ_le_or_zero h with h0 | ⟨i,hi,k⟩
  · exact .inl h0
  · refine .inr ⟨i,hi,.of_abs_le ?_⟩
    rwa [abs_mul, ← GenericAPI.SizeTheory.size_k (f i), ← GenericAPI.SizeTheory.size_k]

@[oest] theorem abs_integral [μ.Pos] {f : ι → KC}
    (h : LiftsOn f μ.set) :
    BoundVia (integralZ μ f).abs (· ∈ μ.set) (fun i => μ.mass * (f i).abs) :=
  (integral h.norm).of (.of_le (KC.abs_nonneg _) (norm_integralZ_le_integralZ_norm h.integrableZ))

@[oest] theorem sob_oint [SobTheory] [μ.Pos] {p : ℝ} {u : ι → Orbital} (h : ClearOn p u μ.set)
    (j : ℕ) :
    BoundVia (sob j (oint μ u)) (· ∈ μ.set) (fun i => μ.mass * sob j (u i)) :=
  (integral (h.lifts_sob j)).of (.of_le (sob_nonneg ..) (sob_integral_le h.lifts h.band j))

end BoundVia
variable {u v : Orbital}

theorem soft_orb_sum {s : Finset ι} {f : ι → Orbital}
    (h : ∀ i ∈ s, SoftZ (f i)) : SoftZ (∑ i ∈ s, f i) := by
  change SoftZ (fun y => (∑ i ∈ s, f i) y)
  simp only [Finset.sum_apply]
  exact SoftZ.sum h

variable [SobTheory]

theorem sob_null (j : ℕ) : sob j 0 = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using sob_smulK j 0 0

theorem sob_neg (j : ℕ) (u : Orbital) : sob j (-u) = sob j u := by
  simpa using sob_smulK j (-1) u

theorem sob_sub_le (hu : SoftZ u) (hv : SoftZ v) (j : ℕ) :
    sob j (u - v) ≤ sob j u + sob j v := by
  rw [sub_eq_add_neg, ← sob_neg j v]
  exact sob_add_le hu hv.neg j

theorem sob_sum_le {s : Finset ι} {f : ι → Orbital}
    (h : ∀ i ∈ s, SoftZ (f i)) (j : ℕ) :
    sob j (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sob j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sob_null]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hx := h i (Finset.mem_insert_self _ _)
    have hy := fun k hk => h k (Finset.mem_insert_of_mem (s := s) hk)
    exact (sob_add_le hx (soft_orb_sum hy) j).trans (add_le_add le_rfl (ih hy))

namespace OEst

variable (j : ℕ)

@[oest] theorem sob_zero_state : sob j 0 ≲ₖ 0 := by rw [sob_null]

@[oest] theorem sob_add (hu : SoftZ u) (hv : SoftZ v) :
    sob j (u+v) ≲ₖ sob j u + sob j v :=
  KBound.of_le (sob_nonneg ..) (sob_add_le hu hv j)

@[oest] theorem sob_sub (hu : SoftZ u) (hv : SoftZ v) :
    sob j (u-v) ≲ₖ sob j u + sob j v :=
  KBound.of_le (sob_nonneg ..) (sob_sub_le hu hv j)

@[oest] theorem sob_neg_bound (u : Orbital) : sob j (-u) ≲ₖ sob j u := by rw [sob_neg]

@[oest] theorem sob_scale (u : Orbital) (c : K) :
    sob j (c • u) ≲ₖ |c| * sob j u := by rw [sob_smulK]

@[oest] theorem sob_cscale (u : Orbital) (c : KC) :
    sob j (c • u) ≲ₖ c.abs * sob j u := by rw [sob_smul]

@[oest] theorem sob_sum {s : Finset ι} {f : ι → Orbital}
    (h : ∀ i ∈ s, SoftZ (f i)) :
    BoundVia (sob j (∑ i ∈ s, f i)) (· ∈ s) (fun i => sob j (f i)) :=
  (BoundVia.sum ..).of (.of_le (sob_nonneg ..) (sob_sum_le h j))

@[oest] theorem sob_proj (hu : SoftZ u) (r : K) :
    sob j (kProj r u) ≲ₖ sob j u :=
  .of_le (sob_nonneg ..) (sob_kProj_le hu j r)

@[oest] theorem sob_star (hu : SoftZ u) : sob j (star u) ≲ₖ sob j u := by
  exact (sob_conj hu j).symm ▸ KBound.rfl

@[oest] theorem sob_rot (hu : SoftZ u) (θ : K) : sob j (qRot θ u) ≲ₖ sob j u := by
  rw [sob_qRot hu]

@[oest] theorem norm_sob (hu : SoftZ u) : knorm2 u ≲ₖ sob 0 u := by rw [sob_zero hu]

omit [SobTheory] in
@[oest] theorem norm_ip [KIPTheory] [IntegrationTheory] (hu : SoftZ u) (hv : SoftZ v) :
    (kip2 u v).abs ≲ₖ knorm2 u * knorm2 v :=
  .of_le (KC.abs_nonneg _) (KIPTheory.kip2_abs_le hu.integrableZ hv.integrableZ)

end OEst

end

@[expose] public section
noncomputable section

namespace Hart
open scoped OClear

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Coordinate mirrors -/

def axisSign (j k : Fin 2) : K := if j = k then -1 else 1

def axis (j : Fin 2) (x : Y) : Y :=
  fun k => axisSign j k * x k

def Species.axisParity (i : Species) (j : Fin 2) : K :=
  if j = 0 then 1 else i.parity

variable (i : Species) (j k : Fin 2) (u v : Orbital)

@[simp] theorem axisSign_mul : axisSign j k * axisSign j k = 1 := by
  unfold axisSign; split <;> simp

@[simp] theorem Species.parity_mul : i.parity * i.parity = 1 := by
  unfold Species.parity; split <;> simp

@[simp] theorem Species.axisParity_mul : i.axisParity j * i.axisParity j = 1 := by
  unfold Species.axisParity; split <;> simp

@[simp] theorem axisParity0 : i.axisParity 0 = 1 := rfl
@[simp] theorem axisParity1 : i.axisParity 1 = i.parity := rfl

theorem axis0 (x : Y) : axis 0 x = arr2 (-x 0) (x 1) := by
  funext k
  fin_cases k <;> simp [axis, axisSign]

theorem axis1 (x : Y) : axis 1 x = arr2 (x 0) (-x 1) := by
  funext k
  fin_cases k <;> simp [axis, axisSign]

@[simp] theorem axis_axis (x : Y) : axis j (axis j x) = x := by
  funext k
  simp [axis, ← mul_assoc]

theorem orth_axis : KOrth (axis j) := by
  intro x y
  rw [pairZ_pi, pairZ_pi]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pairZ_k, axis]
  rw [mul_mul_mul_comm, axisSign_mul, one_mul]

theorem axis_comm (x : Y) : axis j (axis k x) = axis k (axis j x) :=
  funext fun _ => mul_left_comm _ _ _

def mirror : Orbital := oPull (axis j) u

section
variable (e : Y → Y)

@[simp] theorem oPull_zero : oPull e 0 = 0 := rfl

theorem oPull_add : oPull e (u + v) = oPull e u + oPull e v := rfl

theorem oPull_sub : oPull e (u - v) = oPull e u - oPull e v := rfl

theorem oPull_smul (c : K) : oPull e (c • u) = c • oPull e u := rfl

theorem oPull_csmul (c : KC) : oPull e (c • u) = c • oPull e u := rfl

theorem oPull_sum {ι : Type} (s : Finset ι) (w : ι → Orbital) :
    oPull e (∑ i ∈ s, w i) = ∑ i ∈ s, oPull e (w i) :=
  map_sum (AddMonoidHom.mk' (oPull e) (fun _ _ => rfl)) w s

variable {u v e}

theorem soft_oPull (hu : SoftZ u) (he : KOrth e) : SoftZ (oPull e u) := by
  obtain ⟨p, hu⟩ := hu
  oclear (width := p)
theorem kip2_oPull [IntegrationTheory] [LinChangeTheory]
    (hu : SoftZ u) (hv : SoftZ v) (he : KOrth e) :
    kip2 (oPull e u) (oPull e v) = kip2 u v := by
  rw [kip2_kc, kip2_kc]
  exact he.integralZ_comp (hu.conj.mul hv).integrableZ

theorem gal_oPull [GalTheory] {r : K} (hu : Gal r u) (he : KOrth e) :
    Gal r (oPull e u) := ⟨soft_oPull hu.soft he,
  (kProj_orth hu.soft he r).trans (congrArg (oPull e) hu.proj)⟩

end

theorem mirror_apply (x : Y) : mirror j u x = u (axis j x) := rfl

@[simp] theorem mirror_zero : mirror j 0 = 0 := rfl
theorem mirror_add : mirror j (u + v) = mirror j u + mirror j v := rfl
theorem mirror_sub : mirror j (u - v) = mirror j u - mirror j v := rfl
theorem mirror_neg : mirror j (-u) = -mirror j u := rfl
theorem mirror_smul (c : K) : mirror j (c • u) = c • mirror j u := rfl
theorem mirror_csmul (c : KC) : mirror j (c • u) = c • mirror j u := rfl

theorem mirror_sum {ι : Type} (s : Finset ι) (w : ι → Orbital) :
    mirror j (∑ i ∈ s, w i) = ∑ i ∈ s, mirror j (w i) := oPull_sum _ _ _

@[simp] theorem mirror_mirror : mirror j (mirror j u) = u := by
  funext x
  simp [mirror_apply]

theorem mirror_comm : mirror j (mirror k u) = mirror k (mirror j u) :=
  funext fun x => congrArg u (axis_comm k j x)

variable {u v}

@[oclear] theorem clear_mirror {α A : Type} [Reps α A] {s : Set α} {w : α → Orbital}
    {p : ℝ} (h : ClearOn p w s) : ClearOn p (fun x => mirror j (w x)) s :=
  h.pull (orth_axis j)

theorem soft_mirror (hu : SoftZ u) : SoftZ (mirror j u) := soft_oPull hu (orth_axis j)

theorem kip2_mirror [IntegrationTheory] [LinChangeTheory] (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (mirror j u) (mirror j v) = kip2 u v := kip2_oPull hu hv (orth_axis j)

theorem proj_mirror [GalTheory] (hu : SoftZ u) (r : K) :
    kProj r (mirror j u) = mirror j (kProj r u) := kProj_orth hu (orth_axis j) r

theorem gal_mirror [GalTheory] {r : K} (hu : Gal r u) : Gal r (mirror j u) :=
  gal_oPull hu (orth_axis j)

theorem sob_mirror [SobTheory] (hu : SoftZ u) (l : ℕ) : sob l (mirror j u) = sob l u :=
  sob_orth hu (orth_axis j) l

/-! ## Position and momentum -/

theorem soft_yOp [ModeTheory] (hu : SoftZ u) : SoftZ (yOp j u) := by
  obtain ⟨p, hu⟩ := hu
  oclear (width := p)

theorem soft_pOp [ModeTheory] (hu : SoftZ u) : SoftZ (pOp j u) := by
  obtain ⟨p, hu⟩ := hu
  oclear (width := p)

variable (u v)

theorem yOp_add : yOp j (u + v) = yOp j u + yOp j v :=
  funext fun _ => smul_add _ _ _

theorem yOp_sub : yOp j (u - v) = yOp j u - yOp j v :=
  funext fun _ => smul_sub _ _ _

theorem yOp_smul (c : K) : yOp j (c • u) = c • yOp j u :=
  funext fun _ => smul_comm _ _ _

theorem yOp_csmul (c : KC) : yOp j (c • u) = c • yOp j u :=
  funext fun y => smul_comm (y j) c (u y)

theorem mirror_yOp : mirror j (yOp k u) = axisSign j k • yOp k (mirror j u) :=
  funext fun _ => mul_smul _ _ _

section
variable [ArcTheory] {u v} (hu : SoftZ u) (hv : SoftZ v)
include hu

include hv in
theorem pOp_add : pOp j (u + v) = pOp j u + pOp j v := by
  funext y
  simp only [pOp, Pi.add_apply, ← mul_add]
  exact congrArg _ ((hu.hasDifZ y _).add (hv.hasDifZ y _)).difZ

include hv in
theorem pOp_sub : pOp j (u - v) = pOp j u - pOp j v := by
  funext y
  simp only [pOp, Pi.sub_apply, ← mul_sub]
  exact congrArg _ ((hu.hasDifZ y _).sub (hv.hasDifZ y _)).difZ

theorem pOp_smul (c : K) : pOp j (c • u) = c • pOp j u := by
  funext y
  simp only [pOp, Pi.smul_apply, ← mul_smul_comm]
  exact congrArg _ ((hu.hasDifZ y _).const_smul c).difZ

theorem pOp_csmul (c : KC) : pOp j (c • u) = c • pOp j u := by
  funext y
  simp only [pOp, Pi.smul_apply, ← mul_smul_comm]
  exact congrArg _ ((hu.hasDifZ y _).linear (LinearMap.mulLeft K c)).difZ

theorem mirror_pOp : mirror j (pOp k u) = axisSign j k • pOp k (mirror j u) := by
  have e : axis j (Pi.single k 1) = axisSign j k • Pi.single k 1 := by
    funext l
    by_cases h : l = k <;> simp [axis, h]
  funext y
  have h : HasDifZ (mirror j u) y (Pi.single k 1)
      (axisSign j k • difZ u (axis j y) (Pi.single k 1)) :=
    ((hu.hasDifZ _ _).dir_smul _).congr_line (Filter.Eventually.of_forall fun t => by
      rw [mirror_apply, (orth_axis j).linear.map_add, (orth_axis j).linear.map_smul, e])
  rw [mirror_apply, pOp, Pi.smul_apply, pOp, h.difZ,
    mul_smul_comm, smul_smul, axisSign_mul, one_smul]

theorem comm_yOp_pOp : pOp j (yOp j u) = (-KC.I) • u + yOp j (pOp j u) := by
  funext y
  have h : HasDifZ (fun x : Y => x j) y (Pi.single j 1) 1 := by
    simpa using (HasDifZ.id (x := y) (v := Pi.single j 1)).apply j
  have l : HasDifZ (yOp j u) y (Pi.single j 1) _ := h.smul (hu.hasDifZ _ _)
  rw [pOp, l.difZ, one_smul, mul_add, mul_smul_comm]
  rfl

end

theorem kc_conj_smul (x : K) (z : KC) : conj (x • z) = x • conj z := by
  rw [KC.smul_def, map_mul, KC.conj_ofK, KC.smul_def]

theorem kip2_yOp : kip2 (yOp j u) v = kip2 u (yOp j v) := by
  rw [kip2_kc, kip2_kc]
  congr 1
  funext x
  rw [yOp, yOp, kc_conj_smul, smul_mul_assoc, mul_smul_comm]

variable {u v}

theorem kip2_pOp [ModeTheory] (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (pOp j u) v = kip2 u (pOp j v) := by
  rw [pOp_ladder, pOp_ladder, kip2_smul_left, kip2_smul_right, kip2_sub_left,
    kip2_sub_right, kip2_kCreate _ _ hu hv, kip2_kAnnih _ _ hu hv]
  rw [map_div₀, map_mul, map_ofNat, KC.conj_I, KC.conj_ofK, neg_mul, neg_div,
    neg_mul, neg_mul_eq_mul_neg, neg_sub]

theorem kip2_yOp_pOp [ModeTheory] [ArcTheory] (hu : SoftZ u) (hn : kip2 u u = 1) :
    (kip2 (yOp j u) (pOp j u)).im = 1/2 := by
  have h := kip2_conj_symm (pOp j u) (yOp j u)
  rw [kip2_pOp j hu (soft_yOp j hu), comm_yOp_pOp j hu, kip2_add_right, kip2_smul_right,
    hn, ← kip2_yOp] at h
  have := congrArg KC.im h
  simp at this
  linarith

theorem kc_phase (t : K) : KC.phase t = (K.cos t : KC) + K.sin t * KC.I := by
  apply KC.ext <;> simp [KC.phase_re, KC.phase_im]

theorem oc_ofK_smul (c : K) (w : Orbital) : (c : KC) • w = c • w :=
  funext fun _ => (KC.smul_def _ _).symm

theorem qRot_yOp [QuadTheory] [ModeTheory] (hu : SoftZ u) (θ : K) :
    qRot θ (yOp j (qRot (-θ) u)) =
      K.cos θ • yOp j u - K.sin θ • pOp j u := by
  have fold {v : Orbital} (hv : SoftZ v) : qRot θ (qRot (-θ) v) = v := by
    rw [← qRot_add hv, add_neg_cancel, qRot_zero hv]
  rw [yOp_ladder, kCreate_qRot hu, kAnnih_qRot hu, qRot_smul, qRot_add_state,
    qRot_smul, qRot_smul, neg_neg,
    fold (softZ_kCreate _ _ hu), fold (softZ_kAnnih _ _ hu)]
  rw [yOp_ladder, pOp_ladder]
  rw [kc_phase, kc_phase, K.cos_neg, K.sin_neg, KC.ofK_neg, ← oc_ofK_smul, ← oc_ofK_smul]
  module

@[oest] theorem sob_yOp [SobTheory] (hu : SoftZ u) (l : ℕ) :
    sob l (yOp j u) ≲ₖ sob (l+1) u := sob_coord hu l j

@[oest] theorem sob_pOp [SobTheory] (hu : SoftZ u) (l : ℕ) :
    sob l (pOp j u) ≲ₖ sob (l+1) u := by
  change sob l ((-KC.I) • (fun y => difZ u y (Pi.single j 1))) ≲ₖ _
  have n : knorm (Pi.single j 1 : Y) = 1 := by
    simp [knorm, pairZ_pi, pairZ_k, Pi.single_apply]
  rw [sob_smul, KC.abs_neg, KC.abs_I, one_mul]
  simpa only [n, one_mul] using sob_dif hu l (Pi.single j 1)

/-! ## Leading pins

For each pin `m`, two real coefficients in front of position and momentum
in a single spatial axis. On shifting the longitude by π these coefficients
transform by the same sign as the operators under the second-coordinate
reflection.
-/

def pinAxis (m : Fin 4) : Fin 2 :=
  if m.val < 2 then 0 else 1

def pinY (R d ψ : K) (m : Fin 4) : K :=
  d⁻¹ * arr4 (-R) 0 (K.sin ψ) (-K.cos ψ) m

def pinP (σ d ψ : K) (m : Fin 4) : K :=
  d⁻¹ * arr4 0 (-1) (σ * K.cos ψ) (σ * K.sin ψ) m

variable (R σ d ψ : K) (m : Fin 4)

theorem pinLead_eq (u : Orbital) :
    pinLead R σ d ψ m u =
      pinY R d ψ m • yOp (pinAxis m) u + pinP σ d ψ m • pOp (pinAxis m) u := by
  fin_cases m <;> simp [pinLead, pinY, pinP, pinAxis, smul_add, mul_smul]

theorem pinY_half :
    pinY R d (ψ + K.pi) m = axisSign 1 (pinAxis m) * pinY R d ψ m := by
  fin_cases m <;> simp [pinY, pinAxis, axisSign, K.sin_add, K.cos_add]

theorem pinP_half :
    pinP σ d (ψ + K.pi) m = axisSign 1 (pinAxis m) * pinP σ d ψ m := by
  fin_cases m <;> simp [pinP, pinAxis, axisSign, K.sin_add, K.cos_add]

theorem o_smul (c : K) (hu : SoftZ u) : SoftZ (c • u) := hu.const_smul c

theorem o_csmul (c : KC) (hu : SoftZ u) : SoftZ (c • u) := hu.const_smul c

theorem soft_pinLead [ModeTheory] (hu : SoftZ u) : SoftZ (pinLead R σ d ψ m u) := by
  rw [pinLead_eq]
  exact (o_smul _ (soft_yOp _ hu)).add (o_smul _ (soft_pOp _ hu))

theorem kip2_pinLead [ModeTheory] (hu : SoftZ u) (hv : SoftZ v) :
    kip2 (pinLead R σ d ψ m u) v = kip2 u (pinLead R σ d ψ m v) := by
  simp only [pinLead_eq, kip2_add_left, kip2_real_left, kip2_add_right, kip2_real_right,
    kip2_yOp, kip2_pOp _ hu hv]

section
variable [ArcTheory] (hu : SoftZ u)
include hu

theorem pinLead_add (hv : SoftZ v) :
    pinLead R σ d ψ m (u+v) = pinLead R σ d ψ m u + pinLead R σ d ψ m v := by
  simp only [pinLead_eq, yOp_add, pOp_add _ hu hv, smul_add]
  exact add_add_add_comm _ _ _ _

theorem pinLead_sub (hv : SoftZ v) :
    pinLead R σ d ψ m (u-v) = pinLead R σ d ψ m u - pinLead R σ d ψ m v := by
  simp only [pinLead_eq, yOp_sub, pOp_sub _ hu hv, smul_sub]
  exact sub_add_sub_comm _ _ _ _

theorem pinLead_smul (c : K) :
    pinLead R σ d ψ m (c • u) = c • pinLead R σ d ψ m u := by
  rw [pinLead_eq, pinLead_eq, yOp_smul, pOp_smul _ hu, smul_add,
    smul_comm _ c, smul_comm (pinP ..) c]

theorem pinLead_csmul (c : KC) :
    pinLead R σ d ψ m (c • u) = c • pinLead R σ d ψ m u := by
  rw [pinLead_eq, pinLead_eq, yOp_csmul, pOp_csmul _ hu, smul_add,
    smul_comm _ c, smul_comm (pinP ..) c]

theorem mirror_pinLead :
    mirror j (pinLead R σ d ψ m u) =
      axisSign j (pinAxis m) • pinLead R σ d ψ m (mirror j u) := by
  rw [pinLead_eq, mirror_add, mirror_smul, mirror_smul, mirror_yOp, mirror_pOp _ _ hu,
    pinLead_eq, smul_add, smul_comm (pinY ..), smul_comm (pinP ..)]

theorem pinLead_half :
    pinLead R σ d (ψ + K.pi) m (mirror 1 u) =
      mirror 1 (pinLead R σ d ψ m u) := by
  rw [mirror_pinLead _ _ _ _ _ _ hu, pinLead_eq, pinLead_eq, pinY_half, pinP_half, smul_add,
    mul_smul, mul_smul]

end

theorem sob_pinLead [ModeTheory] [SobTheory] (hu : SoftZ u) (l : ℕ) :
    sob l (pinLead R σ d ψ m u) ≲ₖ
      (|pinY R d ψ m| + |pinP σ d ψ m|) * sob (l+1) u := by
  rw [pinLead_eq]
  refine (KBound.of_le (sob_nonneg ..) (sob_add_le
    (o_smul _ (soft_yOp _ hu)) (o_smul _ (soft_pOp _ hu)) _)).trans ?_
  rw [sob_smulK, sob_smulK]
  exact .add
    (.mul (.of_le (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))) (sob_yOp _ hu _))
    (.mul (.of_le (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _))) (sob_pOp _ hu _))

theorem pinY_bound : pinY R d ψ m ≲ₖ d⁻¹ * (1 + |R|) := by
  unfold pinY
  refine KBound.rfl.mul ?_
  fin_cases m <;> simp <;> kgrow []

theorem pinP_bound : pinP σ d ψ m ≲ₖ d⁻¹ * (1 + |σ|) := by
  unfold pinP
  refine KBound.rfl.mul ?_
  fin_cases m <;> simp <;> kgrow []

theorem tame_yOp [ModeTheory] [SobTheory] (hu : LowTame u) : LowTame (yOp j u) := by
  rw [lowTame_iff_sob] at *
  exact ⟨soft_yOp _ hu.1, fun l => (sob_yOp _ hu.1 l).up.trans (hu.2 _)⟩

theorem tame_pOp [ModeTheory] [SobTheory] (hu : LowTame u) : LowTame (pOp j u) := by
  rw [lowTame_iff_sob] at *
  exact ⟨soft_pOp _ hu.1, fun l => (sob_pOp _ hu.1 l).up.trans (hu.2 _)⟩

theorem sob_pinLead_haze [ModeTheory] [SobTheory] (hu : SoftZ u)
    (hr : R ≲ₖ[haze] 1) (hs : σ ≲ₖ[haze] 1) (hd : d⁻¹ ≲ₖ[haze] 1) (l : ℕ) :
    sob l (pinLead R σ d ψ m u) ≲ₖ[haze] sob (l+1) u := by
  have coeff : |pinY R d ψ m| + |pinP σ d ψ m| ≲ₖ[haze] 1 := by
    kgrow [pinY_bound R d ψ m, pinP_bound σ d ψ m, hr, hs, hd]
  refine (sob_pinLead R σ d ψ m hu l).up.trans ?_
  simpa using coeff.mul (KBound.refl (sob (l+1) u))

theorem tame_pinLead [ModeTheory] [SobTheory] (hu : LowTame u)
    (hr : R ≲ₖ[haze] 1) (hs : σ ≲ₖ[haze] 1) (hd : d⁻¹ ≲ₖ[haze] 1) :
    LowTame (pinLead R σ d ψ m u) := by
  rw [lowTame_iff_sob] at *
  exact ⟨soft_pinLead _ _ _ _ _ hu.1,
    fun l => (sob_pinLead_haze _ _ _ _ _ hu.1 hr hs hd l).trans (hu.2 _)⟩

end Hart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
