module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Modes

/-!
# Projective slice for modulation

The active variables for the nonlinear problem are centered states
in the affine chart at reference unit states `w`:
`w + x`, where `x` is complex-perpendicular to `w`.
We normalize when putting states into the potential.
This file solves the active nonlinear problem in a modulated chamber.

* `Locale`: the no-loss nonlinear remainder at high enough fixed
  regularity in a small neighborhood of any stable background.
* `step`: the Newton map, with longitude-dependent fields as
  variables. Centered domain, so the pins decouple via symmetry.
* `Frame`: an unmodulated problem, its solution used as background,
  and modulated data close at tolerance scale.
* `offset`: solve by contraction. We control Lipschitz constants via
  rotation, have genuine compact trials because of Galerkin truncation,
  get liftability, and by solving at every Sobolev order we get precise
  bandwidth too: this removes the truncation.
* `output` and `Frame.local_gap`: stationarity with precise phase
  convention. Local comparison with other aligned solutions.

This is the continuation/inversion argument of ADS §§hmem, hcell,
here with explicit compactness and using sup norms throughout after
the linear estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

open scoped OClear ZoomCalc.KGrow

variable [Zoom]

variable [Engine]

-- We carry the Engine assumption through the analysis for convenience,
-- including some elementary lemmas.

set_option linter.unusedSectionVars false

variable {j : ℕ} {δ ε M : K} {i : Species}
variable {α R : Type} [Reps α R] {s : Set α} {r : ℝ}

section

variable {u v w : Orbital}

open Pack.KIPTheory

/-- Normalize. -/
def ray (u : Orbital) : Orbital := (knorm2 u)⁻¹ • u

/-- Fix projective scale relative to another state. -/
def chart (w u : Orbital) : Orbital := (kip2 w u)⁻¹ • u

/-- The phase convention used throughout modulation. We measure
phase against a fixed template even when solving in charts
about a different reference. -/
def dress (i : Species) (u : Orbital) := ray (chart i.template u)

theorem sub_one_smul {R : Type} [Ring R] [Module R Orbital] (a : R) (u : Orbital) :
    (a-1) • u = a • u - u := by simp [sub_smul]

theorem kc_smul (t : K) (u : Orbital) : (t : KC) • u = t • u :=
  IsScalarTower.algebraMap_smul KC t u

theorem norm_one (h : kip2 u u = 1) : knorm2 u = 1 := by
  rw [kip2_self_pairZ] at h
  simpa [knorm2] using congrArg (fun x => K.sqrt x.re) h

theorem norm_diff (hu : SoftZ u) (hv : SoftZ v) :
    |knorm2 u - knorm2 v| ≤ knorm2 (u-v) := by
  have l := knorm2_add_le (f := u-v) (hu.sub hv).integrableZ hv.integrableZ
  have r := knorm2_add_le (f := v-u) (hv.sub hu).integrableZ hu.integrableZ
  rw [sub_add_cancel] at l r
  rw [← neg_sub, knorm2_neg] at r
  exact abs_le.mpr ⟨by linarith only [r], by linarith only [l]⟩

theorem unit_of_norm (hu : SoftZ u) (e : knorm2 u = 1) : kip2 u u = 1 := by
  rw [hu.integrableZ.kip2_self, e]; simp

theorem norm_bound (hu : SoftZ u) (hv : SoftZ v) :
    knorm2 u - knorm2 v ≲ₖ knorm2 (u-v) :=
  KBound.of_abs_le ((norm_diff hu hv).trans (le_abs_self _))

theorem kip_bound (hu : SoftZ u) (hv : SoftZ v) :
    (kip2 u v).abs ≲ₖ knorm2 u * knorm2 v :=
  KBound.of_le (KC.abs_nonneg _) (kip2_abs_le hu.integrableZ hv.integrableZ)

theorem ray_same (h : kip2 u u = 1) : ray u = u := by simp [ray, norm_one h]

/-- Within infinitesimal distance of the template; all phase
changes here have nonsingular denominators. -/
structure Around (i : Species) (u : Orbital) : Prop where
  soft : SoftZ u
  close : knorm2 (u - i.template) ≺ₖ 1

theorem around (h : GoodShape i u) : Around i u :=
  ⟨h.soft,h.close⟩

theorem around_template (i : Species) : Around i i.template := around i.template_good

namespace Around

variable (h : Around i u)
include h

theorem norm_close : knorm2 u - 1 ≺ₖ 1 := by
  rw [← norm_one i.template_unit]
  simpa [norm_one i.template_unit] using
    (norm_bound h.soft i.template_soft).trans_strict h.close

theorem norm : knorm2 u ≐ₖ 1 := by kgrow [h.norm_close]
theorem nz : knorm2 u ≠ 0 := by kgrow [h.norm]
theorem inv_close : (knorm2 u)⁻¹-1 ≺ₖ 1 := by
  rw [show (knorm2 u)⁻¹-1 = -(knorm2 u-1)*(knorm2 u)⁻¹ by field_simp [h.nz]; ring]
  kgrow [h.norm_close, h.norm]

theorem kip_close (k : Around i v) : (kip2 u v - 1).abs ≺ₖ 1 := by
  rw [← sub_add_sub_cancel _ (kip2 i.template v), ← i.template_unit, ← kip2_sub_left,
    ← kip2_sub_right]
  kgrow [kip_bound (u := u-i.template) (h.soft.sub i.template_soft) k.soft,
    kip_bound (v := v-i.template) i.template_soft (k.soft.sub i.template_soft),
    norm_one i.template_unit, k.norm.1, h.close, k.close]

theorem kip (k : Around i v) : (kip2 u v).abs ≐ₖ 1 := by kgrow [h.kip_close k]
theorem kip_nz (k : Around i v) : kip2 u v ≠ 0 := by kgrow [h.kip k]
theorem kip_pos (k : Around i v) : 0 < (kip2 u v).re := by
  have a := ((KC.abs_re_le_abs _).trans (le_abs_self _)).trans_lt (h.kip_close k).lt
  simpa using (abs_lt.mp a).1

theorem of_close (hv : SoftZ v) (d : knorm2 (v-u) ≺ₖ 1) : Around i v := by
  refine ⟨hv, ?_⟩
  rw [← sub_add_sub_cancel _ u]
  exact (KBound.of_le (knorm2_nonneg _) (knorm2_add_le
    (hv.sub h.soft).integrableZ (h.soft.sub i.template_soft).integrableZ)).trans_strict
      (d.add h.close)

theorem of_small (d : Holds j δ (v-u)) (t : δ ≺ₖ[haze] 1) : Around i v := by
  apply h.of_close _ (d.norm.trans_strict t).down
  rw [← sub_add_cancel v u]
  exact d.soft.add h.soft

theorem around_ray : Around i (ray u) := by
  apply h.of_close (v := ray u) (o_smul _ h.soft)
  rw [ray, ← sub_one_smul, knorm2_smulK]
  kgrow [h.inv_close, h.norm]

theorem around_chart (k : Around i v) : Around i (chart u v) := by
  apply k.of_close (v := chart u v) (o_csmul _ k.soft)
  rw [chart, ← sub_one_smul, knorm2_smul]
  rw [show (kip2 u v)⁻¹-1 = -(kip2 u v - 1) * (kip2 u v)⁻¹ by field_simp [h.kip_nz k]; ring]
  kgrow [h.kip_close k, h.kip k, k.norm]

theorem ray_unit : kip2 (ray u) (ray u) = 1 := by
  apply unit_of_norm h.around_ray.soft
  rw [ray, knorm2_smulK, abs_inv, abs_of_nonneg (knorm2_nonneg _), inv_mul_cancel₀ h.nz]

theorem chart_kip (k : Around i v) : kip2 u (chart u v) = 1 := by
  rw [chart, kip2_smul_right, inv_mul_cancel₀ (h.kip_nz k)]

theorem dress_unit : kip2 (dress i u) (dress i u) = 1 :=
  ((around_template i).around_chart h).ray_unit

theorem dress_im : (kip2 i.template (dress i u)).im = 0 := by
  rw [dress, ray, kip2_real_right, (around_template i).chart_kip h]
  simp

theorem dress_eq (e : kip2 u u = 1) (g : (kip2 i.template u).im = 0) : dress i u = u := by
  have a := (around_template i).kip_pos h
  have val : kip2 i.template u = (kip2 i.template u).re := by ext <;> simp [g]
  rw [dress, ray, chart, val, ← KC.ofK_inv, kc_smul, knorm2_smulK,
    norm_one e, mul_one, abs_inv, abs_of_pos a, smul_smul,
    inv_mul_cancel₀ (inv_ne_zero a.ne'), one_smul]

end Around
/-- Same ray. -/
def SameRay (u v : Orbital) : Prop := ∃ z : KC, z ≠ 0 ∧ v = z • u

theorem SameRay.symm (h : SameRay u v) : SameRay v u := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z⁻¹, inv_ne_zero hz, by rw [smul_smul, inv_mul_cancel₀ hz, one_smul]⟩

theorem SameRay.trans (h : SameRay u v) (k : SameRay v w) : SameRay u w := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨t*z, mul_ne_zero ht hz, by rw [smul_smul]⟩

theorem SameRay.chart_eq (h : SameRay u v) (w) : chart w u = chart w v := by
  obtain ⟨z,hz,rfl⟩ := h
  rw [chart, chart, kip2_smul_right, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hz, mul_one]

theorem SameRay.dress_eq (h : SameRay u v) (i) : dress i u = dress i v :=
  congrArg ray (h.chart_eq i.template)

theorem SameRay.phase (h : SameRay u v) (eu : kip2 u u = 1) (ev : kip2 v v = 1) :
    ∃ z : KC, z * conj z = 1 ∧ v = z • u := by
  obtain ⟨z,_,rfl⟩ := h
  rw [kip2_smul_right, kip2_smul_left, eu, mul_one] at ev
  exact ⟨z, ev, rfl⟩

theorem Around.ray_same (h : Around i u) : SameRay u (ray u) :=
  ⟨KC.ofK ((knorm2 u)⁻¹), by simp [h.nz], (kc_smul ..).symm⟩

theorem Around.chart_same (h : Around i w) (k : Around i u) : SameRay u (chart w u) :=
  ⟨_, inv_ne_zero (h.kip_nz k), rfl⟩

theorem Around.dress_same (h : Around i u) : SameRay u (dress i u) :=
  ((around_template i).chart_same h).trans (((around_template i).around_chart h).ray_same)

theorem clear_ray {u : α → Orbital} (c : ClearOn r u s)
    (nz : ∀ a ∈ s, knorm2 (u a) ≠ 0) :
    ClearOn r (fun a => ray (u a)) s := by
  unfold ray
  oclear

theorem clear_chart {u v : α → Orbital} (c : ClearOn r u s) (d : ClearOn r v s)
    (nz : ∀ a ∈ s, kip2 (u a) (v a) ≠ 0) :
    ClearOn r (fun a => chart (u a) (v a)) s := by
  unfold chart
  oclear (width := r)

theorem clear_dress {u : α → Orbital} (c : ClearOn r u s) (hr : 0 ≤ r)
    (hg : ∀ a ∈ s, Around i (u a)) : ClearOn r (fun a => dress i (u a)) s := by
  have t := around_template i
  exact clear_ray (clear_chart (.const (i.template_good.band.mono hr hr)) c
    (fun _ ha => t.kip_nz (hg _ ha))) (fun _ ha => (t.around_chart (hg _ ha)).nz)

namespace Around
variable (h : Around i u) (k : Around i v)
include h

theorem ray_cap (b : Holds j M u) : Holds j M (ray u) :=
  b.smulRight (by kgrow [h.norm])

include k

theorem chart_cap (b : Holds j M v) : Holds j M (chart u v) :=
  b.csmulRight (by kgrow [h.kip k])

theorem inv_diff (l : knorm2 u - knorm2 v ≲ₖ[haze] δ) :
    (knorm2 u)⁻¹ - (knorm2 v)⁻¹ ≲ₖ[haze] δ := by
  rw [inv_sub_inv h.nz k.nz, ← neg_sub]
  kgrow [l, h.norm, k.norm]

theorem ray_diff (d : Holds j δ (u-v)) (b : Holds j 1 v) :
    Holds j δ (ray u - ray v) := by
  rw [ray, ray, ← sub_add_sub_cancel _ ((knorm2 u)⁻¹ • v), ← smul_sub, ← sub_smul]
  exact (d.smulRight (by kgrow [h.norm])).add (b.smulLeft
    (h.inv_diff k ((norm_bound h.soft k.soft).up.trans d.norm)))

theorem chart_diff (a : Around i w) (d : Holds j δ (u-v)) (b : Holds j 1 v) :
    Holds j δ (chart w u - chart w v) := by
  have g : (kip2 w (u-v)).abs ≲ₖ[haze] δ :=
    (kip_bound a.soft d.soft).up.trans (a.norm.1.up.mul_left d.norm)
  rw [chart, chart, ← sub_add_sub_cancel _ ((kip2 w u)⁻¹ • v), ← smul_sub, ← sub_smul]
  refine (d.csmulRight (by kgrow [a.kip h])).add (b.csmulLeft ?_)
  rw [inv_sub_inv (a.kip_nz h) (a.kip_nz k), ← neg_sub, ← kip2_sub_right]
  kgrow [g, a.kip h, a.kip k]

theorem dress_diff (d : Holds j δ (u-v)) (b : Holds j 1 v) :
    Holds j δ (dress i u - dress i v) :=
  let t := around_template i
  (t.around_chart h).ray_diff (t.around_chart k) (h.chart_diff k t d b) (t.chart_cap k b)

end Around

theorem orth_sq (hu : SoftZ u) (hv : SoftZ v) (e : kip2 u v = 0) :
    knorm2 (u+v)^2 = knorm2 u^2 + knorm2 v^2 := by
  have g := (show SoftZ (u+v) from hu.add hv).integrableZ.kip2_self
  rw [kip2_add_left, kip2_add_right, kip2_add_right, ← kip2_conj_symm v u,
    e, hu.integrableZ.kip2_self, hv.integrableZ.kip2_self] at g
  simpa [pow_two] using congrArg KC.re g.symm

theorem orth_ray_diff (hw : Holds j 1 w) (e : kip2 w w = 1)
    (sm : ε ≲ₖ[haze] 1)
    (a : Holds j ε u) (b : Holds j ε v)
    (h : Around i (w+u)) (k : Around i (w+v))
    (au : kip2 w u = 0) (av : kip2 w v = 0)
    (d : Holds j δ (u-v)) :
    Holds j (ε*δ) (ray (w+u) - ray (w+v) - (u-v)) := by
  have s₁ : knorm2 (w+u)^2 - knorm2 (w+v)^2 ≲ₖ[haze] ε*δ := by
    rw [orth_sq hw.soft a.soft au, orth_sq hw.soft b.soft av, add_sub_add_left_eq_sub, sq_sub_sq]
    exact (a.norm.add b.norm).mul ((norm_bound a.soft b.soft).up.trans d.norm)
  rw [sq_sub_sq] at s₁
  have s₂ := h.inv_diff k (δ := ε*δ) (by
    kgrow [s₁, h.norm, knorm2_nonneg (w+u), knorm2_nonneg (w+v)])
  have c : knorm2 (w+u) - 1 ≲ₖ[haze] ε := by
    have l := (norm_bound h.soft hw.soft).up (b := haze)
    rw [norm_one e, add_sub_cancel_left] at l
    exact l.trans a.norm
  have c' : (knorm2 (w+u))⁻¹ - 1 ≲ₖ[haze] ε := by
    simpa using (show (knorm2 (w+u))⁻¹ - 1⁻¹ ≲ₖ[haze] ε by
      rw [inv_sub_inv h.nz one_ne_zero, ← neg_sub]
      kgrow [h.norm,c])
  unfold ray
  convert (d.smul c').add ((hw.add (b.weaken sm)).smulLeft s₂) using 1
  module

end

/-! ## Slice and residual -/

def rays (u : States) : States := fun i ψ => ray (u i ψ)

def dressed (u : States) : States := fun i ψ => dress i (u i ψ)

structure OuterChart (primary : Bool) (u : States) : Prop where
  around {i : Species} : i ∈ active primary → ∀ ψ, Around i (u i ψ)

/-- Centered states on the affine chart, as offsets. -/
structure Slice (primary : Bool) (w x : States) : Prop
    extends Fiber primary x, Tangent primary w x where
  center {i : Species} : i ∈ active primary → ∀ ψ, Centered i (x i ψ)

structure Spot (primary : Bool) (w x : States) : Prop
    extends Slice primary w x, OuterChart primary (w+x)

/-- Residual after testing by the chart center; pointwise. -/
def defect (a b c : Orbital) := c - kip2 a c • b

def residual (primary : Bool) (q : Pairing) (w x : States) : States :=
  fun i ψ => defect (w i ψ) (w i ψ + x i ψ)
    (q.op primary (rays (w+x)) i ψ (w i ψ + x i ψ))

/-- Projected residual. -/
def fault (primary : Bool) (q : Pairing) (w x : States) : States :=
  trimField primary (fun i ψ => kProj ceiling (residual primary q w x i ψ))

section
variable (a b c d : Orbital)

theorem defect_add : defect a b (c+d) = defect a b c + defect a b d := by
  simp [defect, kip2_add_right, add_smul]; abel
theorem defect_sub : defect a b (c-d) = defect a b c - defect a b d := by
  simp [defect, kip2_sub_right, sub_smul]; abel
theorem defect_zero : defect a b 0 = 0 := by simp [defect, kip2_zero_right]

theorem defect_kip (e : kip2 a b = 1) : kip2 a (defect a b c) = 0 := by
  rw [defect, kip2_sub_right, kip2_smul_right, e, mul_one, sub_self]
theorem defect_parallel (e : kip2 a b = 1) (z : K) : defect a b (z • b) = 0 := by
  rw [defect, ← kc_smul, kip2_smul_right, e, mul_one, sub_self]

end

theorem Holds.defect {a b c : Orbital} (h : Holds j 1 a) (l : Holds j 1 b)
    (k : Holds j M c) : Holds j M (defect a b c) :=
  k.sub (l.csmulLeft (h.kipRight k))

variable {primary : Bool} {p q : Pairing} {w x y u v : States}

theorem rays_cov {u : α → States} (c : CoveredOn primary r u s)
    (d : ∀ a ∈ s, OuterChart primary (u a)) :
    CoveredOn primary r (fun a => rays (u a)) s :=
  fun i hi => clear_ray (c i hi) fun _ hz => ((d _ hz.1).around hi _).nz

theorem dressed_cov {u : α → States} (hr : 0 ≤ r)
    (c : CoveredOn primary r u s) (d : ∀ a ∈ s, OuterChart primary (u a)) :
    CoveredOn primary r (fun a => dressed (u a)) s :=
  fun _ hi => clear_dress (c _ hi) hr fun _ hz => (d _ hz.1).around hi _

theorem cov_add {w u : α → States} (h : CoveredOn primary r w s) (k : CoveredOn primary r u s) :
    CoveredOn primary r (fun a => w a + u a) s := fun _ hi => (h _ hi).add (k _ hi)

theorem cov_residual {p : α → Pairing} {w x : α → States} (hr : 0 ≤ r)
    (h : Pairing.Joint p s primary) (k : ∀ a ∈ s, (p a).Sound primary)
    (l : CoveredOn primary r w s) (m : CoveredOn primary r x s)
    (d : ∀ a ∈ s, OuterChart primary (w a + x a)) :
    CoveredOn primary r (fun a => residual primary (p a) (w a) (x a)) s := by
  intro i hi
  have add := cov_add l m
  have c := rays_cov add d
  have lift : LiftsOn (Prod.fst : α × K → α) (s ×ˢ Set.univ) := by oclear
  have maps : Set.MapsTo Prod.fst (s ×ˢ (Set.univ : Set K)) s := fun _ hz => hz.1
  have op := (h.comp lift maps).op (fun _ hz => k _ hz.1) (present_of_active hi) hr
    (c.comp lift maps) (add i hi) (ψ := Prod.snd) (by oclear)
  exact op.sub ((add i hi).csmul ((l i hi).ip op))

theorem cov_fault {p : α → Pairing} {w x : α → States}
    (h : Pairing.Joint p s primary) (k : ∀ a ∈ s, (p a).Sound primary)
    (l : CoveredOn primary 10 w s) (m : CoveredOn primary 10 x s)
    (d : ∀ a ∈ s, OuterChart primary (w a + x a)) :
    CoveredOn primary 10 (fun a => fault primary (p a) (w a) (x a)) s :=
  trim_cov fun i hi => (cov_residual (by norm_num) h k l m d i hi).proj (by norm_num) _

theorem fault_at (p w x) (hi : i ∈ active primary) (ψ) :
    fault primary p w x i ψ = kProj ceiling (residual primary p w x i ψ) := by
  rw [fault, trim_at hi]

theorem Spun.resid {t : K} (h : Spun primary t p q) (hw : Turned primary t w v)
    (hx : Turned primary t x y) :
    Turned primary t (residual primary p w x) (residual primary q v y) := by
  have a : Turned primary t (rays (w+x)) (rays (v+y)) :=
    ⟨fun hi ψ => by simp [rays, hw.eq hi, hx.eq hi]⟩
  exact ⟨fun hi ψ => by rw [residual, residual, hw.eq hi, hx.eq hi, h.op a hi]⟩

theorem Spun.fault_eq {t : K} (h : Spun primary t p q) (hw : Turned primary t w v)
    (hx : Turned primary t x y) :
    fault primary q v y = turn t (fault primary p w x) := by
  funext i ψ
  by_cases hi : i ∈ active primary
  · rw [turn, fault_at _ _ _ hi, fault_at _ _ _ hi, (h.resid hw hx).eq hi]
  · simp [turn, fault, trimField, hi]

namespace Slice

theorem zero : Slice primary w 0 :=
  ⟨Fiber.zero, ⟨fun _ _ => kip2_zero_right _⟩, fun _ _ => .zero⟩

variable (h : Slice primary w x)
include h

theorem sub (k : Slice primary w y) : Slice primary w (x-y) where
  toFiber := h.toFiber.sub k.toFiber
  zero_at hi ψ := by simp [kip2_sub_right, h.zero_at hi, k.zero_at hi]
  center hi ψ := (h.center hi ψ).sub (k.center hi ψ)

theorem add (k : Slice primary w y) : Slice primary w (x+y) where
  toFiber := h.toFiber.add k.toFiber
  zero_at hi ψ := by simp [kip2_add_right, h.zero_at hi, k.zero_at hi]
  center hi ψ := (h.center hi ψ).add (k.center hi ψ)

theorem smul (t : K) : Slice primary w (t • x) where
  toFiber := h.toFiber.smul t
  zero_at hi ψ := by simp [kip2_real_right, h.zero_at hi]
  center hi ψ := (h.center hi ψ).smul t

theorem even (hi : i ∈ active primary) (ψ) : x i (ψ+K.pi) = x i ψ := by
  rw [h.half hi, reflect_center _ (h.center hi ψ)]

theorem turned {t : K} (cw : Turned primary t w v) : Slice primary v (turn t x) where
  toFiber := h.turn t
  zero_at hi ψ := by rw [cw.eq hi]; exact h.zero_at hi _
  center hi _ := h.center hi _

theorem kip (u : UnitStates primary w) (hi : i ∈ active primary) (ψ) :
    kip2 (w i ψ) (w i ψ + x i ψ) = 1 := by
  rw [kip2_add_right, h.zero_at hi, u.val hi, add_zero]

theorem spot (l : OuterChart primary w) (a : Caps primary j M x) (k : M ≺ₖ[haze] 1) :
    Spot primary w x :=
  ⟨h, ⟨fun hi ψ => (l.around hi ψ).of_small (j := j)
    (by simpa using a.at_angle hi ψ) k⟩⟩

end Slice

theorem Backdrop.outer (h : Backdrop primary p w) : OuterChart primary w :=
  ⟨fun hi ψ => around (h.good hi ψ)⟩

theorem Spot.zero (h : OuterChart primary w) : Spot primary w 0 :=
  ⟨.zero, by simpa⟩

theorem OuterChart.cov (h : OuterChart primary u) (c : Covered primary r u) :
    Covered primary r (rays u) :=
  fun _ hi => clear_ray (c _ hi) fun _ _ => (h.around hi _).nz

theorem OuterChart.unit (h : OuterChart primary u) : UnitStates primary (rays u) :=
  ⟨fun hi ψ => (h.around hi ψ).ray_unit⟩

namespace Backdrop
variable (h : Backdrop primary p w) (k : q.Sound primary) (sx : Spot primary w x)
include h k sx

theorem covResid : Covered primary 10 (residual primary q w x) :=
  (cov_residual (by norm_num) k.joint (fun _ _ => k) (h.caps 0).cov.const sx.cov.const
    (fun _ _ => sx.toOuterChart)).covered (Set.mem_univ (0 : K))

theorem centeredResid (hi : i ∈ active primary) (ψ) : Centered i (residual primary q w x i ψ) :=
  let c := fun i (hi : i ∈ active primary) ψ => (h.good hi ψ).centered.add (sx.center hi ψ)
  (k.centered_op (present_of_active hi)
    (sx.toOuterChart.cov ((h.caps 0).cov.add sx.cov)) (sx.around hi ψ).soft
    (fun _ hi ψ => (c _ hi ψ).smul _) (c _ hi ψ) ψ).sub ((c _ hi ψ).csmul _)

theorem slice_fault : Slice primary w (fault primary q w x) := by
  have c := h.covResid k sx
  have cent (i) (hi : i ∈ active primary) (ψ) :=
    (h.centeredResid k sx hi ψ).proj (c.soft hi ψ) ceiling
  refine ⟨.of_trim _ (fun _ hi => (c _ hi).proj (by norm_num) _) ?_ ?_
    (fun _ hi ψ => Gal.kProj _ (c.soft hi ψ)), ⟨fun hi ψ => ?_⟩,
    fun hi ψ => by rw [fault_at _ _ _ hi]; exact cent _ hi ψ⟩
  · intro i hi ψ _ hn
    simp only [← ((Spun.period k hn).resid (.period h.cyclic hn) (.period sx.cyclic hn)).eq hi]
  · intro i hi ψ
    rw [← ((Spun.half k).resid (.half h) ⟨fun hi ψ => (sx.even hi ψ).symm⟩).eq hi,
      reflect_center _ (cent _ hi ψ)]
  · rw [fault_at _ _ _ hi, kip_proj (h.good hi ψ).gal (c.soft hi ψ)]
    exact defect_kip _ _ _ (sx.kip h.unit hi ψ)

end Backdrop

/-! ## The small remainder

All active waves. The crucial no-loss secant estimate for the
projective residual uses `op_diff_exchange`:
pull out the diagonal on `x` (doesn't involve the normalization)
and the potential change is a bounded perturbation.
-/

def disturbance (primary : Bool) (p q : Pairing) (w x : States)
    (i : Species) (ψ : K) (a : Orbital) :=
  q.op primary (rays (w+x)) i ψ a - p.op primary w i ψ a

def impact (primary : Bool) (p q : Pairing) (w x : States) (i : Species) (ψ : K) :=
  disturbance primary p q w x i ψ (w i ψ + x i ψ)

section
variable (primary p q w x i) (ψ : K) (a b : Orbital)

theorem disturbance_add : disturbance primary p q w x i ψ (a+b) =
    disturbance primary p q w x i ψ a + disturbance primary p q w x i ψ b := by
  simp [disturbance, Pairing.op, Pairing.potential_add_u, add_sub_add_comm]

theorem disturbance_sub : disturbance primary p q w x i ψ (a-b) =
    disturbance primary p q w x i ψ a - disturbance primary p q w x i ψ b := by
  simp [disturbance, Pairing.op, Pairing.potential_sub_u]
  abel

end

structure Locale (primary : Bool) (p : Pairing) (w : States) (j : ℕ) (ε : K) : Prop
    extends Stable primary p w where
  order : 8 ≤ j
  tiny : ε ≺ₖ[haze] 1

structure Bud (primary : Bool) (w : States) (j : ℕ) (ε : K) (x : States) : Prop
    extends Slice primary w x where
  caps : Caps primary j ε x

theorem Bud.zero : Bud primary w j ε 0 := ⟨.zero, .zero⟩

theorem Bud.weaken (h : Bud primary w j ε x) (k : ε ≲ₖ[haze] δ) :
    Bud primary w j δ x := ⟨h.toSlice, h.caps.weaken k⟩

theorem Bud.down (h : Bud primary w j ε x) {n} (l : n ≤ j) :
    Bud primary w n ε x := ⟨h.toSlice, h.caps.down l⟩

namespace Locale
open scoped OEst

variable (h : Locale primary p w j ε) (hx : Bud primary w j ε x)
include h hx

theorem spot : Spot primary w x := hx.spot h.outer hx.caps h.tiny

theorem full : Caps primary j 1 (w+x) := (h.caps j).add (hx.caps.weaken h.tiny.bound)

theorem rays_full : Caps primary j 1 (rays (w+x)) :=
  ⟨(h.spot hx).toOuterChart.cov (h.full hx).cov, fun hi ψ =>
    ((h.spot hx).around hi ψ).ray_cap ((h.full hx).at_angle hi ψ)⟩

theorem rays_base : Caps primary j ε (rays (w+x) - w) := by
  refine ⟨(h.rays_full hx).cov.sub (h.caps j).cov, fun hi ψ => ?_⟩
  have a := ((h.spot hx).around hi ψ).ray_diff (h.outer.around hi ψ) (δ := ε)
    (by simpa using hx.caps.at_angle hi ψ) (h.holds j hi ψ)
  rwa [ray_same (h.unit.val hi ψ)] at a

omit hx in
theorem le : max j 8 ≤ j := max_le le_rfl h.order

theorem change {a} (hq : Close primary p q ε)
    (hi : i ∈ active primary) (b : Holds j M a) (ψ) :
    Holds j (ε*M) (disturbance primary p q w x i ψ a) :=
  hq.symm.op ((h.rays_full hx).down h.le) (h.caps _) (h.spot hx).unit h.unit
    ((h.rays_base hx).down h.le) hi b ψ

theorem fault_pair {q' : Pairing} (d : Close primary q q' δ) :
    Caps primary j δ (fault primary q w x - fault primary q' w x) := by
  refine ⟨(h.slice_fault d.left (h.spot hx)).cov.sub (h.slice_fault d.right (h.spot hx)).cov,
    fun hi ψ => ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, fault_at _ _ _ hi, fault_at _ _ _ hi, ← proj_sub]
  have r := (h.rays_full hx).down h.le
  have u := (h.spot hx).unit
  have v := (h.full hx).at_angle hi ψ
  have o := d.op r r u u .refl hi v ψ
  rw [mul_one] at o
  rw [residual, residual, ← defect_sub]
  exact ((h.holds j hi ψ).defect v o).proj

variable (hy : Bud primary w j ε y) (d : Caps primary j δ (x-y))
include hy d

theorem rays_diff : Caps primary j δ (rays (w+x) - rays (w+y)) :=
  ⟨(h.rays_full hx).cov.sub (h.rays_full hy).cov, fun hi ψ =>
    ((h.spot hx).around hi ψ).ray_diff ((h.spot hy).around hi ψ)
      (by simpa using d.at_angle hi ψ) ((h.full hy).at_angle hi ψ)⟩

theorem rays_second : Caps primary j (ε*δ) (rays (w+x) - rays (w+y) - (x-y)) :=
  ⟨(h.rays_diff hx hy d).cov.sub d.cov, fun hi ψ =>
    orth_ray_diff (h.holds j hi ψ) (h.unit.val hi ψ) h.tiny.bound (hx.caps.at_angle hi ψ)
      (hy.caps.at_angle hi ψ) ((h.spot hx).around hi ψ) ((h.spot hy).around hi ψ)
      (hx.zero_at hi ψ) (hy.zero_at hi ψ) (d.at_angle hi ψ)⟩

variable (hq : Close primary p q ε) (hi : i ∈ active primary)
include hq hi

theorem change_diff {a} (b : Holds j M a) (ψ) :
    Holds j (δ*M) (disturbance primary p q w x i ψ a - disturbance primary p q w y i ψ a) := by
  rw [disturbance, disturbance, sub_sub_sub_cancel_right]
  exact (Close.refl hq.right).op ((h.rays_full hx).down h.le) ((h.rays_full hy).down h.le)
    (h.spot hx).unit (h.spot hy).unit ((h.rays_diff hx hy d).down h.le) hi b ψ

theorem change_source (ψ) :
    Holds j (ε*δ) (disturbance primary p q w x i ψ (w i ψ) -
      disturbance primary p q w y i ψ (w i ψ) - p.exchange primary w (x-y) i ψ) := by
  rw [disturbance, disturbance, sub_sub_sub_cancel_right]
  exact op_diff_exchange h.order hq.symm (h.caps j) (h.spot hx).unit (h.spot hy).unit
    (h.rays_base hx) (h.rays_base hy) (h.rays_diff hx hy d)
    (hx.toSlice.sub hy.toSlice).toTangent (h.rays_second hx hy d) hi ψ

omit hy d in
theorem impact_bound (ψ) : Holds j ε (impact primary p q w x i ψ) :=
  (h.change hx hq hi ((h.full hx).at_angle hi ψ) ψ).weaken (by oest)

theorem impact_diff (ψ) :
    Holds j δ (impact primary p q w x i ψ - impact primary p q w y i ψ) := by
  have a := h.change hx hq hi (d.at_angle hi ψ) ψ
  have b := h.change_diff hx hy d hq hi ((h.full hy).at_angle hi ψ) ψ
  simp only [Pi.add_apply, mul_one] at b
  refine Holds.trans ?_ b
  rw [impact, ← disturbance_sub, add_sub_add_left_eq_sub]
  exact a.weaken (h.tiny.bound.mul_left .rfl)

theorem impact_second (ψ) :
    Holds j (ε*δ) (impact primary p q w x i ψ - impact primary p q w y i ψ -
      p.exchange primary w (x-y) i ψ) := by
  rw [impact, impact, disturbance_add, disturbance_add, add_sub_add_comm, add_sub_right_comm]
  apply (h.change_source hx hy d hq hi ψ).add
  refine Holds.trans ?_ ((h.change_diff hx hy d hq hi (hy.caps.at_angle hi ψ) ψ).weaken
    (by rw [mul_comm]))
  rw [← disturbance_sub]
  exact h.change hx hq hi (d.at_angle hi ψ) ψ

omit hy d hq in
theorem expansion (q : Pairing) (ψ) :
    residual primary q w x i ψ =
      p.diagonal primary w i ψ (x i ψ) + perp (w i ψ) (impact primary p q w x i ψ) -
      kip2 (w i ψ) (impact primary p q w x i ψ) • x i ψ := by
  have s := h.seat hi ψ
  have e : q.op primary (rays (w+x)) i ψ (w i ψ + x i ψ) =
      p.cost primary w i ψ • (w i ψ + x i ψ) + p.diagonal primary w i ψ (x i ψ) +
      impact primary p q w x i ψ := by
    have a := diag_add primary p w i ψ (w i ψ) (x i ψ)
    rw [s.diag, zero_add] at a
    rw [← a, Pairing.diagonal, impact, disturbance]
    abel
  have z := s.kip (hx.soft hi ψ)
  rw [block, hx.zero_at hi, zero_smul, add_zero] at z
  rw [residual, e, defect_add, defect_add, defect_parallel _ _ (hx.kip h.unit hi ψ), zero_add,
    defect, z, zero_smul, defect, smul_add, perp]
  abel

theorem resid_second (ψ) :
    Holds j (ε*δ) (residual primary q w x i ψ - residual primary q w y i ψ -
      (p.diagonal primary w i ψ ((x-y) i ψ) + perp (w i ψ) (p.exchange primary w (x-y) i ψ))) := by
  have a := h.holds j hi ψ
  rw [h.expansion hx hi, h.expansion hy hi, Pi.sub_apply, Pi.sub_apply, diag_sub,
    sub_sub_sub_comm, add_sub_add_comm, sub_right_comm,
    add_sub_add_left_eq_sub, ← perp_sub, ← perp_sub]
  apply (a.perp (h.impact_second hx hy d hq hi ψ)).sub
  rw [← sub_add_sub_cancel _ (kip2 (w i ψ) (impact primary p q w x i ψ) • y i ψ),
    ← smul_sub, ← sub_smul, ← kip2_sub_right]
  refine ((d.at_angle hi ψ).csmul (a.kipRight (h.impact_bound hx hq hi ψ))).add ?_
  rw [mul_comm]
  exact (hy.caps.at_angle hi ψ).csmul (a.kipRight (h.impact_diff hx hy d hq hi ψ))

end Locale

/-! ## The Newton map -/

def embed (x : States) : FieldPin := (x,0)

def precond (primary : Bool) (p : Pairing) (w x : States) : States :=
  (solve primary p w (embed x)).1

def step (primary : Bool) (p q : Pairing) (w x : States) : States :=
  x - precond primary p w (fault primary q w x)

theorem embed_sub (x y) : embed (x-y) = embed x - embed y :=
  Prod.ext rfl (by simp [embed])

theorem embed_zero : embed 0 = 0 := rfl

theorem Fiber.emb (h : Fiber primary x) : Domain primary (embed x) :=
  h.domain _

theorem Fiber.top (h : Fiber primary x) (b : Caps primary j M x) :
    TopBound primary j M (embed x) :=
  ⟨h.emb, b, .zero⟩

theorem Slice.fold_fixed (h : Slice primary w x) (k) : folded k (embed x) = embed x := by
  apply (h.emb.fold k).ext h.emb _ (foldPin_zero k)
  exact fun _ hi ψ => reflect_center _ (h.center hi ψ)

theorem fold_zero {b : FieldPin} (h : ∀ k, folded k b = b) : b.2 = 0 := by
  funext j
  have g := congrArg (fun x => x.2 j) (h (pinAxis j))
  simp [folded, foldPin, axisSign] at g
  rw [Pi.zero_apply]; linarith only [g]

namespace Stable

variable (h : Stable primary p w)
include h

theorem A_zero_pin (hx : Slice primary w x) : (A primary p w (embed x)).2 = 0 :=
  fold_zero fun k => by rw [← h.fold_A hx.emb, hx.fold_fixed]

theorem A_slice (hx : Slice primary w x) (hi : i ∈ active primary) (ψ) :
    (A primary p w (embed x)).1 i ψ = kProj ceiling
      (p.diagonal primary w i ψ (x i ψ) + perp (w i ψ) (p.exchange primary w x i ψ)) := by
  simpa [embed, Pairing.pinOp] using
    (show Tangent primary w (embed x).1 from hx.toTangent).A_eq hx.emb p hi ψ

theorem fixedSolve (hx : Slice primary w x) (k) :
    folded k (solve primary p w (embed x)) = solve primary p w (embed x) := by
  rw [← h.fold_solve hx.emb, hx.fold_fixed]

theorem embeds (hx : Slice primary w x) :
    embed (precond primary p w x) = solve primary p w (embed x) :=
  Prod.ext rfl (fold_zero (h.fixedSolve hx)).symm

theorem action (hx : Slice primary w x) :
    A primary p w (embed (precond primary p w x)) = embed x := by
  rw [h.embeds hx, h.right hx.emb]

theorem pre_slice (hx : Slice primary w x) :
    Slice primary w (precond primary p w x) where
  toFiber := (h.domSolve hx.emb).toFiber
  zero_at hi ψ := by
    rw [precond, ← h.kip (h.domSolve hx.emb) hi ψ, h.right hx.emb]
    exact hx.zero_at hi ψ
  center {i} _ ψ := centered_reflect fun k =>
    congrArg (fun b => b.1 i ψ) (h.fixedSolve hx k)

theorem pre_bound (hx : Slice primary w x) (c : Caps primary j δ x) :
    Caps primary j δ (precond primary p w x) :=
  (h.bound (hx.top c)).caps

theorem pre_zero : precond primary p w 0 = 0 := by
  have g : Slice primary w 0 := .zero
  have e := h.unique (h.pre_slice g).emb Domain.zero (by rw [h.action g, A_zero, embed_zero])
  exact congrArg Prod.fst e

variable (k : q.Sound primary) (sx : Spot primary w x)
include k sx

theorem step_slice : Slice primary w (step primary p q w x) :=
  sx.sub (h.pre_slice (h.slice_fault k sx))

theorem step_action :
    A primary p w (embed (step primary p q w x)) =
      A primary p w (embed x) - embed (fault primary q w x) := by
  rw [step, embed_sub, A_sub, h.action (h.slice_fault k sx)]

theorem step_iff : step primary p q w x = x ↔ fault primary q w x = 0 := by
  constructor
  · intro e
    have a := h.step_action k sx
    rw [e] at a
    have z : embed (fault primary q w x) = 0 := by linear_combination (norm := abel) a
    exact congrArg Prod.fst z
  · intro e
    rw [step, e, h.pre_zero, sub_zero]

end Stable

theorem fault_zero (h : Backdrop primary p w) : fault primary p w 0 = 0 := by
  refine (h.slice_fault h.sound (.zero h.outer)).toTrimmedField.ext Fiber.zero.toTrimmedField ?_
  intro i hi ψ
  rw [fault_at _ _ _ hi, residual]
  simp only [Pi.zero_apply, add_zero]
  have a : p.op primary (rays w) i ψ (w i ψ) = p.op primary w i ψ (w i ψ) :=
    let l : ∀ k ∈ active primary, rays w k = w k :=
      fun _ hk => funext fun φ => ray_same (h.unit.val hk φ)
    p.potential_congr _ _ _ _ l l
  rw [a, h.station hi, defect_parallel _ _ (h.unit.val hi ψ), proj_zero]

theorem Stable.step_zero (h : Stable primary p w) : step primary p p w 0 = 0 :=
  (h.step_iff h.sound (.zero h.outer)).mpr (fault_zero h.toBackdrop)

namespace Locale

variable (h : Locale primary p w j ε) (hx : Bud primary w j ε x)
include h hx

theorem step_pair {q' : Pairing} (d : Close primary q q' δ) :
    Caps primary j δ (step primary p q w x - step primary p q' w x) := by
  have a := h.spot hx
  apply TopBound.caps (h.inverse
    ((h.step_slice d.left a).emb.sub (h.step_slice d.right a).emb) ?_)
  rw [A_sub, h.step_action d.left a, h.step_action d.right a,
    sub_sub_sub_cancel_left, ← embed_sub]
  exact ((h.slice_fault d.right a).sub (h.slice_fault d.left a)).top (h.fault_pair hx d.symm)

variable (hy : Bud primary w j ε y) (d : Caps primary j δ (x-y))
  (hq : Close primary p q ε)
include hy d hq

theorem secant :
    Caps primary j (ε*δ) (step primary p q w x - step primary p q w y) := by
  have l := h.spot hx
  have r' := h.spot hy
  have a := (h.step_slice hq.right l).sub (h.step_slice hq.right r')
  refine (h.inverse a.emb ⟨h.domA a.emb, ⟨(h.domA a.emb).cov, ?_⟩, ?_⟩).caps
  · intro i hi ψ
    rw [embed_sub, A_sub, h.step_action hq.right l, h.step_action hq.right r',
      sub_sub_sub_comm, ← A_sub, ← embed_sub, ← embed_sub, Prod.fst_sub,
      Pi.sub_apply, Pi.sub_apply, h.A_slice (l.sub r'.toSlice) hi]
    change Holds _ _ (_ - (fault primary q w x i ψ - fault primary q w y i ψ))
    rw [fault_at _ _ _ hi, fault_at _ _ _ hi, ← proj_sub, ← proj_sub]
    exact (h.resid_second hx hy d hq hi ψ).symm.proj
  · rw [h.A_zero_pin a]
    exact .zero

omit d in
theorem contract :
    gauge primary j (step primary p q w x - step primary p q w y) ≲ₖ[haze]
      ε * gauge primary j (x-y) :=
  let f := hx.sub hy.toSlice
  (h.secant hx hy (gauge_caps f.cov f.cyclic _) hq).gauge

omit d in
theorem inverse_contraction (e : Caps primary j δ ((x-y) -
    (step primary p q w x - step primary p q w y))) :
    Caps primary j δ (x-y) := by
  have f := hx.sub hy.toSlice
  have b := gauge_caps f.cov f.cyclic j
  let g := gauge primary j (x-y)
  have l := h.secant hx hy b hq
  change Caps primary j (ε*g) _ at l
  have c : Caps primary j (|δ|+|ε*g|) (x-y) := by
    simpa using (e.weaken (V := |δ|+|ε*g|) (by kgrow [])).add (l.weaken (by kgrow []))
  apply b.weaken
  have a : g ≲ₖ[haze] |δ|+|ε*g| := c.gauge
  change g ≲ₖ[haze] δ
  kgrow [a, h.tiny]

omit d in
theorem error_bound (e : Caps primary j δ (x - step primary p q w x))
    (r : step primary p q w y = y) : Caps primary j δ (x-y) := by
  apply h.inverse_contraction hx hy hq
  rwa [r, sub_sub_sub_cancel_right]

omit d in
theorem two_roots {q' : Pairing} (k : Close primary q' q δ)
    (a : step primary p q' w x = x) (b : step primary p q w y = y) :
    Caps primary j δ (x-y) :=
  h.error_bound hx hy hq (by simpa only [a] using h.step_pair hx k) b

omit d in
theorem same_root (a : step primary p q w x = x) (b : step primary p q w y = y) :
    x = y :=
  hx.toTrimmedField.ext hy.toTrimmedField fun _ hi ψ =>
    sub_eq_zero.mp (((h.two_roots hx hy hq (.refl hq.right) a b).at_angle hi ψ).null)

omit d in
theorem residual_gap (e : Caps primary j δ (residual primary q w x))
    (b : step primary p q w y = y) : Caps primary j δ (x-y) := by
  refine h.error_bound hx hy hq ?_ b
  rw [step, sub_sub_cancel]
  have f := h.slice_fault hq.right (h.spot hx)
  exact h.pre_bound f ⟨f.cov, fun hi ψ => by
    rw [fault_at _ _ _ hi]
    exact (e.at_angle hi ψ).proj⟩

omit d hy in
theorem root_bound (k : Close primary p q δ)
    (a : step primary p q w x = x) : Caps primary j δ x := by
  simpa using (h.two_roots Bud.zero hx hq k h.step_zero a).symm

end Locale

theorem whirl_embed (t x) : whirl t (embed x) = embed (turn t x) :=
  Prod.ext rfl (pitch_zero t)

/-- Rotate the modulated pair, while keeping the chart fixed. -/
theorem step_turn {q' : Pairing} {t}
    (h : Unmod primary p w)
    (k : q.Sound primary) (sx : Spot primary w x)
    (d : Spun primary t q q') :
    step primary p q' w (turn t x) = turn t (step primary p q w x) := by
  have l := Stable.unmod h
  have a := (Spun.uniform (t := t) h.uniform).solved (.unmod h) l l
    (l.slice_fault k sx).emb
  rw [whirl_embed] at a
  unfold step precond
  rw [d.fault_eq (.unmod h) turned, a]
  rfl

theorem cov_step {p q : α → Pairing} {w x : α → States}
    (h : Patch primary p w s) (st : ∀ a ∈ s, Stable primary (p a) (w a))
    (l : Pairing.Joint q s primary) (k : ∀ a ∈ s, (q a).Sound primary)
    (c : CoveredOn primary 10 x s)
    (d : ∀ a ∈ s, Spot primary (w a) (x a)) :
    CoveredOn primary 10 (fun a => step primary (p a) (q a) (w a) (x a)) s := by
  have f : DomainOn primary (fun a => embed (fault primary (q a) (w a) (x a))) s :=
    ⟨fun _ ha => ((st _ ha).slice_fault (k _ ha) (d _ ha)).emb,
      cov_fault l k h.ten c (fun _ ha => (d _ ha).toOuterChart), .const _⟩
  exact fun i hi => (c i hi).sub ((h.domSolve st f).cov i hi)

/-! ## Retraction to slice for compact trials -/

def foldAvg (k : Fin 2) (x : States) :=
  (1/2 : K) • (x + foldField k x)

def route (w x : States) :=
  tau w (foldAvg 0 (foldAvg 1 x))

theorem route_sub (w x y) : route w (x-y) = route w x - route w y := by
  have a (k u v) : foldAvg k (u-v) = foldAvg k u - foldAvg k v := by
    funext i ψ
    simp [foldAvg, foldField, reflect_sub, sub_add_sub_comm, smul_sub]
  rw [route, a, a]
  funext i ψ
  simp [route, tau, perp_sub]

theorem Slice.route_eq (h : Slice primary w x) : route w x = x := by
  have a (k) : foldAvg k x = x := by
    have e : foldField k x = x := congrArg Prod.fst (h.fold_fixed k)
    rw [foldAvg, e]
    module
  rw [route, a, a, h.tau_eq h.toFiber]

theorem Fiber.avg (h : Fiber primary x) (k) : Fiber primary (foldAvg k x) :=
  (h.add (h.fold k)).smul _

theorem avg_center (x i ψ) : Centered i (foldAvg 0 (foldAvg 1 x) i ψ) := by
  apply centered_reflect
  intro k
  simp only [foldAvg, Pi.smul_apply, Pi.add_apply, foldField, reflect_smul, reflect_add]
  fin_cases k
  · simp only [Fin.zero_eta, reflect_reflect]
    module
  · simp only [Fin.mk_one, reflect_comm i _ 1 0, reflect_reflect]
    module

theorem Backdrop.route_slice (h : Backdrop primary p w) (hx : Fiber primary x) :
    Slice primary w (route w x) where
  toFiber := h.fiber_tau ((hx.avg 1).avg 0)
  zero_at hi ψ := kip_perp_zero (h.unit.val hi ψ) _
  center hi ψ := (h.good hi ψ).centered.perp (avg_center x _ ψ)

theorem route_cov {w x : α → States} (cw : CoveredOn primary 10 w s)
    (cx : CoveredOn primary 10 x s) :
    CoveredOn primary 10 (fun a => route (w a) (x a)) s := by
  intro i hi
  simp only [route, tau, foldAvg, Pi.smul_apply, Pi.add_apply, foldField]
  oclear [cw i hi, cx i hi]

theorem Backdrop.route_hold (h : Backdrop primary p w) (hi : i ∈ active primary) {ψ}
    (a : Holds j M (x i ψ)) :
    Holds j M (route w x i ψ) := by
  have l (k u) (g : Holds j M (u i ψ)) : Holds j M (foldAvg k u i ψ) :=
    (g.add ⟨soft_reflect g.soft i k, by rw [sob_reflect _ _ g.soft]; exact g.bound⟩).smulRight
      (by kgrow [])
  exact (h.holds j hi ψ).perp (l 0 _ (l 1 x a))

theorem Backdrop.route_bud (h : Backdrop primary p w) (hx : Fiber primary x)
    (a : Caps primary j M x) : Bud primary w j M (route w x) :=
  let f := h.route_slice hx
  ⟨f, f.cov, fun hi ψ => h.route_hold hi (a.at_angle hi ψ)⟩

/-! ## Existence and liftability -/

def radius : K := K.sqrt tol

theorem radius_pos : 0 < radius := K.sqrt_pos.mpr tol_pos
theorem radius_mul : radius * radius = tol := by
  rw [← pow_two, radius, K.sq_sqrt tol_pos.le]
theorem radius_tiny : radius ≺ₖ[haze] 1 := by unfold radius; kgrow [tol_pos, tol_haze]
theorem tol_radius : tol ≺ₖ[haze] radius := by
  rw [← radius_mul]; kgrow [radius_tiny, radius_pos]

structure Moving (primary : Bool) (q : Pairing) : Prop where
  has_speed : ∃ M : K, 0 < M ∧ ∀ t : K,
    ∃ q', Spun primary t q q' ∧ Close primary q' q (M*t)

structure Frame (primary : Bool) (p q : Pairing) (w : States) : Prop where
  base : Unmod primary p w
  close : Close primary p q tol
  moving : Moving primary q

namespace Frame

variable (h : Frame primary p q w)
include h

theorem locale (hj : 8 ≤ j) : Locale primary p w j radius :=
  ⟨Stable.unmod h.base,hj,radius_tiny⟩
theorem local8 : Locale primary p w 8 radius := h.locale le_rfl
theorem near : Close primary p q radius := h.close.weaken tol_radius.bound

variable (hj : 8 ≤ j) {L : K}
include hj

theorem step_bound (hx : Bud primary w j radius x) : Bud primary w j tol (step primary p q w x) := by
  let f := h.locale hj
  refine ⟨f.step_slice h.near.right (f.spot hx), ?_⟩
  have a := f.secant hx Bud.zero (δ := radius) (by simpa using hx.caps) h.near
  have b := f.step_pair Bud.zero h.close.symm
  rw [radius_mul] at a
  simpa [f.step_zero] using a.trans b

theorem step_shift {q' : Pairing} (hx : Bud primary w j radius x)
    (t g : K) (a : Spun primary t q q') (b : Close primary q' q (radius*g))
    (l : Caps primary j g (turn t x - x)) :
    Caps primary j (radius*g) (turn t (step primary p q w x) - step primary p q w x) := by
  let f := h.locale hj
  rw [← step_turn h.base h.close.right (f.spot hx) a]
  have r := hx.turned (Turned.unmod (t := t) h.base)
  have hy : Bud primary w j radius (turn t x) :=
    ⟨r,r.cov,fun hi _ => hx.caps.at_angle hi _⟩
  exact (f.step_pair hy b).trans (f.secant hy hx l h.near)

theorem route_shift {z : FieldPin} (hz : Ball primary j radius L z) (t : K) :
    Caps primary j (L*t) (turn t (route w z.1) - route w z.1) := by
  let f := h.locale hj
  have r := f.route_slice hz.toFiber
  refine ⟨(r.turn t).cov.sub r.cov, fun {i} hi ψ => ?_⟩
  have lip : Holds j (L*t) ((turn t z.1 - z.1) i ψ) := by
    simpa [turn] using hz.lipBound.lip hi (ψ+t) ψ
  have e : route w (turn t z.1) i ψ = route w z.1 i (ψ+t) := by
    simp [route, tau, h.base.const hi (ψ+t), h.base.const hi ψ, foldAvg, foldField, turn]
  rw [Pi.sub_apply, Pi.sub_apply, turn]
  simpa only [route_sub, Pi.sub_apply, e] using f.route_hold hi lip

theorem speed :
    ∃ n, ∀ z, Ball primary j radius (big n) z →
      Ball primary j radius (big n) (embed (step primary p q w (route w z.1))) := by
  obtain ⟨S,pos,move⟩ := h.moving.has_speed
  obtain ⟨n,b⟩ := exists_big (S/radius)
  have p₀ : 0 < big n := (div_pos pos radius_pos).trans_le b
  refine ⟨n,fun z hz => ?_⟩
  let f := h.locale hj
  have hx := f.route_bud hz.toFiber hz.lipBound.caps
  have r := h.step_bound hj hx
  refine LipBound.ball ⟨r.top r.caps, ?_⟩ tol_radius (L := radius*big n) ?_ radius_pos.le p₀.le
  · intro i hi ψ φ
    obtain ⟨q',a,c⟩ := move (ψ-φ)
    have l := h.step_shift hj hx _ _ a (c.weaken ?_) (h.route_shift hj hz _)
    · simpa [turn, mul_assoc, embed] using l.at_angle hi φ
    · rw [← mul_assoc]
      exact KBound.mul (KBound.of_le pos.le ((div_le_iff₀' radius_pos).mp b)) .rfl
  · kgrow [p₀, radius_tiny]

end Frame

def err (primary : Bool) (j : ℕ) (p q : Pairing) (w : States) (z : FieldPin) :=
  let x := route w z.1
  gauge primary j (x - step primary p q w x)

theorem cov_sub {w u : α → States} (h : CoveredOn primary r w s) (k : CoveredOn primary r u s) :
    CoveredOn primary r (fun a => w a - u a) s := fun _ hi => (h _ hi).sub (k _ hi)

theorem lifts_err {p q : α → Pairing} {w : α → States} {z : α → FieldPin}
    (h : ∀ a ∈ s, Frame primary (p a) (q a) (w a))
    (cp : Pairing.Joint p s primary) (cq : Pairing.Joint q s primary)
    (cw : CoveredOn primary 0 w s) (cz : DomainOn primary z s)
    (hj : 8 ≤ j)
    (bd : ∀ a ∈ s, Caps primary j radius (z a).1) :
    LiftsOn (fun a => err primary j (p a) (q a) (w a) (z a)) s :=
  let k : Patch primary p w s := ⟨fun _ ha => (h _ ha).local8.toFirm, cp, cw⟩
  let c := route_cov k.ten cz.cov
  lifts_gauge (cov_sub c (cov_step k (fun _ ha => (h _ ha).local8.toStable) cq
    (fun _ ha => (h _ ha).close.right) c fun _ ha =>
      let l := (h _ ha).locale hj
      l.spot (l.route_bud (cz.dom _ ha).toFiber (bd _ ha)))) j

theorem gauge_zero (primary j) : gauge primary j 0 = 0 := by
  have h : Caps primary j 0 0 := .zero
  kgrow [h.gauge]

theorem Fiber.of_gauge (f : Fiber primary x) (z : gauge primary j x = 0) : x = 0 := by
  have c := gauge_caps f.cov f.cyclic j
  rw [z] at c
  exact f.toTrimmedField.ext Fiber.zero.toTrimmedField fun _ hi ψ => (c.at_angle hi ψ).null

theorem big_pos' (n : ℕ) : 0 < big n := mon_pos _

theorem Frame.exists_fixed (h : Frame primary p q w) (hj : 8 ≤ j) :
    ∃ x, Bud primary w j radius x ∧ step primary p q w x = x ∧
      ∃ n, Ball primary j radius (big n) (embed x) := by
  let f := h.locale hj
  obtain ⟨n,k⟩ := h.speed hj
  obtain ⟨z,hz,m⟩ := ball_min primary j radius_pos.le (big_pos' n).le (err primary j p q w)
    (lifts_err (fun _ _ => h) f.sound.joint h.close.right.joint f.cov.const
      (trial_dom ..) hj (fun _ ht => (trial_ball ht).lipBound.caps))
  let x := route w z.1
  let y := step primary p q w x
  have hx : Bud primary w j radius x := f.route_bud hz.toFiber hz.lipBound.caps
  have hy : Bud primary w j radius y := (h.step_bound hj hx).weaken tol_radius.bound
  have by' := k z hz
  have l : gauge primary j (x-y) ≤ gauge primary j (y-step primary p q w y) := by
    have a := m (embed y) by'
    simp only [err, embed, hy.route_eq] at a
    exact a
  have d := hx.sub hy.toSlice
  have b : gauge primary j (x-y) ≲ₖ[haze] radius * gauge primary j (x-y) :=
    (KBound.of_le (gauge_nn d.cov _) l).trans (f.contract hx hy h.near)
  have e : x = y := sub_eq_zero.mp (d.of_gauge (j := j) (by kgrow [b,radius_tiny]))
  exact ⟨x,hx,e.symm,n,e.symm ▸ by'⟩

/-- Offsets solving the active nonlinear problem, for a target pairing
in an allowed frame. -/
def offset (primary : Bool) (p q : Pairing) (w : States) : States :=
  Classical.epsilon fun x => Bud primary w 8 radius x ∧ step primary p q w x = x

namespace Frame

variable (h : Frame primary p q w)
include h

theorem found :
    Bud primary w 8 radius (offset primary p q w) ∧
      step primary p q w (offset primary p q w) = offset primary p q w := by
  obtain ⟨x,hx,e,_⟩ := h.exists_fixed le_rfl
  exact Classical.epsilon_spec (p := fun x =>
    Bud primary w 8 radius x ∧ step primary p q w x = x) ⟨x,hx,e⟩

theorem spot : Spot primary w (offset primary p q w) := h.local8.spot h.found.1

theorem root : fault primary q w (offset primary p q w) = 0 :=
  (h.local8.step_iff h.close.right h.spot).mp h.found.2

theorem ball (hj : 8 ≤ j) :
    Bud primary w j radius (offset primary p q w) ∧
    ∃ n, Ball primary j radius (big n) (embed (offset primary p q w)) := by
  obtain ⟨x,hx,e,b⟩ := h.exists_fixed hj
  rw [h.local8.same_root h.found.1 (hx.down hj) h.near h.found.2 e]
  exact ⟨hx,b⟩

theorem small (j : ℕ) : Caps primary j tol (offset primary p q w) := by
  have l : 8 ≤ max j 8 := le_max_right _ _
  exact ((h.locale l).root_bound (h.ball l).1 h.near h.close h.found.2).down (le_max_left ..)

theorem low : Covered primary 0 (offset primary p q w) := fun i hi =>
  ⟨(h.spot.cov i hi).lifts, fun ψ _ =>
    (lowTame_iff_sob.mpr ⟨h.spot.soft hi ψ,
      fun j => ((h.small j).at_angle hi ψ).bound.trans tol_haze.bound⟩).band⟩

theorem resid (hi : i ∈ active primary) (ψ) :
    residual primary q w (offset primary p q w) i ψ = 0 := by
  have c := (cov_residual le_rfl h.close.right.joint (fun _ _ => h.close.right)
    h.local8.cov.const h.low.const (fun _ _ => h.spot.toOuterChart)).covered (Set.mem_univ (0 : K))
  rw [← (gal_ceiling le_rfl (by norm_num) (c.band hi ψ)).proj, ← fault_at _ _ _ hi, h.root]
  rfl

end Frame

theorem cov_offset {p q : α → Pairing} {w : α → States}
    (h : ∀ a ∈ s, Frame primary (p a) (q a) (w a))
    (cp : Pairing.Joint p s primary) (cq : Pairing.Joint q s primary)
    (cw : CoveredOn primary 0 w s) :
    CoveredOn primary 0 (fun a => offset primary (p a) (q a) (w a)) s := by
  let T n := trialSet 8 radius (big n)
  let e a z := err primary 8 (p a) (q a) (w a) (trial primary z)
  have fst (n) : LiftsOn Prod.fst (s ×ˢ T n) := by oclear
  have maps (n) : Set.MapsTo Prod.fst (s ×ˢ T n) s := fun _ ha => ha.1
  have D (n) : DomainOn primary (fun a => trial primary a.2) (s ×ˢ T n) :=
    (trial_dom primary 8 radius (big n)).comp (by oclear) (fun _ ha => ha.2)
  have tr : Trials s T e := by
    refine ⟨fun _ => compact_trial .., fun n => ?_, fun a ha => ?_⟩
    · exact lifts_err (fun _ hz => h _ hz.1)
        (cp.comp (fst n) (maps n)) (cq.comp (fst n) (maps n))
        (cw.comp (fst n) (maps n)) (D n) le_rfl (fun _ hz => (trial_ball hz.2).lipBound.caps)
    · have l := h a ha
      obtain ⟨n,b⟩ := (l.ball le_rfl).2
      obtain ⟨z,hz,k⟩ := b.from_trial
      refine ⟨n,z,hz,?_⟩
      simp only [e, k, embed, err, l.spot.route_eq, l.found.2, sub_self, gauge_zero]
  have l : DomainOn primary (fun a => embed (offset primary (p a) (q a) (w a))) s := by
    refine trial_fields tr (fun a z => embed (route (w a) (trial primary z).1))
      (fun _ ha => (h _ ha).spot.emb) (fun n => ?_) ?_
    · exact ⟨fun _ hz => ((h _ hz.1).local8.route_slice ((D n).dom _ hz).toFiber).emb,
        route_cov ((cw.comp (fst n) (maps n)).widen (by norm_num)) (D n).cov,
        .const _⟩
    · intro a ha n z hz
      have f := h a ha
      have b := trial_ball (primary := primary) hz
      have hx := f.local8.route_bud b.toFiber b.lipBound.caps
      have g := hx.sub (f.local8.step_slice f.close.right (f.local8.spot hx))
      have k := f.local8.error_bound hx f.found.1 f.near (gauge_caps g.cov g.cyclic _) f.found.2
      rw [← embed_sub]
      exact ((hx.sub f.spot.toSlice).top k).down (by decide)
  exact fun i hi =>
    ⟨(l.cov i hi).lifts, fun _ ha => (h _ ha.1).low.band hi _⟩

/-! ## From chart to states -/

structure Aligned (primary : Bool) (w : States) : Prop where
  phase {i : Species} : i ∈ active primary → ∀ ψ, (kip2 i.template (w i ψ)).im = 0

theorem Aligned.unmod (h : Unmod primary p w) : Aligned primary w := by
  refine ⟨fun {i} hi ψ => ?_⟩
  rw [h.const hi, kip2_kc]
  simp [im_integralZ, i.template_real, h.real hi]

def output (primary : Bool) (p q : Pairing) (w : States) :=
  dressed (w + offset primary p q w)

structure SameLines (primary : Bool) (u v : States) : Prop where
  same {i : Species} : i ∈ active primary → ∀ ψ, SameRay (u i ψ) (v i ψ)

theorem SameLines.op (h : SameLines primary u v)
    (hu : OuterChart primary u) (hv : UnitStates primary v)
    (p : Pairing) (i ψ a) :
    p.op primary (rays u) i ψ a = p.op primary v i ψ a := by
  have d : ∀ j ∈ active primary, ∀ φ, ∃ z : KC, z*conj z = 1 ∧
      rays u j φ = z • v j φ :=
    fun _ hj φ => ((h.same hj φ).symm.trans (hu.around hj φ).ray_same).phase
      (hv.val hj φ) (hu.unit.val hj φ)
  choose! z m e using d
  exact p.potential_phase _ _ _ _ _ _ _ _ _ z z m e e

theorem Spot.dressed_same (s : Spot primary w x) :
    SameLines primary (w+x) (dressed (w+x)) :=
  ⟨fun hi ψ => (s.around hi ψ).dress_same⟩

theorem Spot.dressed_unit (s : Spot primary w x) :
    UnitStates primary (dressed (w+x)) :=
  ⟨fun hi ψ => (s.around hi ψ).dress_unit⟩

theorem Spot.dressed_aligned (s : Spot primary w x) : Aligned primary (dressed (w+x)) :=
  ⟨fun hi ψ => (s.around hi ψ).dress_im⟩

theorem op_csmul (p : Pairing) (primary : Bool) (u : States) (i ψ) (z : KC) (a) :
    p.op primary u i ψ (z • a) = z • p.op primary u i ψ a :=
  p.potential_csmul_u ..

theorem Spot.residual_iff (s : Spot primary w x)
    (uw : UnitStates primary w) (uv : UnitStates primary v)
    (lines : SameLines primary (w+x) v)
    (k : q.Sound primary) (c : Covered primary 10 v) (hi : i ∈ active primary) (ψ) :
    residual primary q w x i ψ = 0 ↔
      q.op primary v i ψ (v i ψ) = q.cost primary v i ψ • v i ψ := by
  rw [residual, lines.op s.toOuterChart uv]
  have kip := s.kip uw hi ψ
  constructor
  · rw [defect, sub_eq_zero]
    intro r
    generalize kip2 (w i ψ) (q.op primary v i ψ (w i ψ + x i ψ)) = z at r
    have e : q.op primary v i ψ (v i ψ) = z • v i ψ := by
      obtain ⟨a,_,ea⟩ := lines.same hi ψ
      simp only [Pi.add_apply] at ea
      rw [ea, op_csmul, r, smul_comm]
    have r := k.real_cost (present_of_active hi) c (c.soft hi ψ)
    rw [e, kip2_smul_right, uv.val hi, mul_one] at r
    rw [e,r,kc_smul]
  · intro e
    have a : q.op primary v i ψ (w i ψ + x i ψ) =
        q.cost primary v i ψ • (w i ψ + x i ψ) := by
      obtain ⟨z,_,g⟩ := (lines.same hi ψ).symm
      simp only [Pi.add_apply] at g
      rw [g, op_csmul,e,smul_comm]
    rw [a,defect_parallel _ _ kip]

theorem dressed_caps (hx : OuterChart primary u) (hy : OuterChart primary v)
    (d : Caps primary j δ (u-v)) (k : Caps primary j 1 v) :
    Caps primary j δ (dressed u - dressed v) := by
  have cu : Covered primary 10 u := by simpa using d.cov.add k.cov
  exact ⟨fun _ hi =>
    (clear_dress (cu _ hi) (by norm_num) (fun _ _ => hx.around hi _)).sub
      (clear_dress (k.cov _ hi) (by norm_num) (fun _ _ => hy.around hi _)),
    fun hi ψ => (hx.around hi ψ).dress_diff (hy.around hi ψ)
      (d.at_angle hi ψ) (k.at_angle hi ψ)⟩

theorem cov_output {p q : α → Pairing} {w : α → States}
    (h : ∀ a ∈ s, Frame primary (p a) (q a) (w a))
    (cp : Pairing.Joint p s primary) (cq : Pairing.Joint q s primary)
    (cw : CoveredOn primary 0 w s) :
    CoveredOn primary 0 (fun a => output primary (p a) (q a) (w a)) s :=
  dressed_cov le_rfl (cov_add cw (cov_offset h cp cq cw)) fun _ ha => (h _ ha).spot.toOuterChart

namespace Frame

variable (h : Frame primary p q w)
include h

theorem aligned : Aligned primary (output primary p q w) := h.spot.dressed_aligned

theorem coverage : Covered primary 0 (output primary p q w) :=
  (cov_output (fun _ _ => h) h.base.sound.joint h.close.right.joint
    h.local8.cov.const).covered (Set.mem_univ (0:K))

theorem change (j) : Caps primary j tol (output primary p q w - w) := by
  have l := h.local8
  have d := dressed_caps h.spot.toOuterChart l.outer
    (δ := tol) (by simpa using h.small j) (l.caps j)
  refine ⟨(h.coverage.widen (by norm_num)).sub (l.caps j).cov, fun {i} hi ψ => ?_⟩
  have a := d.at_angle hi ψ
  have e : dressed w i ψ = w i ψ :=
    (l.outer.around hi ψ).dress_eq (l.unit.val hi ψ) ((Aligned.unmod h.base).phase hi ψ)
  rw [Pi.sub_apply, Pi.sub_apply, e] at a
  exact a

theorem center (hi : i ∈ active primary) (ψ) : Centered i (output primary p q w i ψ) :=
  (((h.base.good hi ψ).centered.add (h.spot.center hi ψ)).csmul _).smul _

theorem backdrop : Backdrop primary q (output primary p q w) where
  sound := h.close.right
  cyclic := by
    refine ⟨fun hi ψ _ hn => ?_⟩
    simp only [output, dressed, Pi.add_apply, h.local8.cyclic.val hi ψ hn, h.spot.cyclic.val hi ψ hn]
  half hi ψ := by simp only [output, dressed, Pi.add_apply, h.local8.half hi, h.spot.even hi]
  lifts hi := by simpa using (h.coverage _ hi).lifts
  station hi ψ := (h.spot.residual_iff h.local8.unit h.spot.dressed_unit h.spot.dressed_same
    h.close.right (h.coverage.widen (by norm_num)) hi ψ).mp (h.resid hi ψ)
  good {i} hi ψ := by
    refine ⟨h.coverage.soft hi ψ, h.spot.dressed_unit.val hi ψ, h.center hi ψ, fun j => ?_⟩
    have g := h.base.good hi ψ
    have d : Holds j tol (output primary p q w i ψ - w i ψ) := (h.change j).at_angle hi ψ
    rw [← sub_add_sub_cancel _ (w i ψ)]
    exact (KBound.of_le (sob_nonneg ..) (sob_add_le d.soft
      (show SoftZ (w i ψ - i.template) from g.soft.sub i.template_soft) j)).trans_strict
        ((d.bound.trans_strict tol_haze).down.add (g.approx j))

theorem near_output : Nearby primary p q w (output primary p q w) tol :=
  ⟨h.local8.toBackdrop, h.backdrop, h.close, fun j => (h.change j).symm⟩

theorem turned {t : K} {q' : Pairing} (k : Frame primary p q' w) (d : Spun primary t q q') :
    Turned primary t (output primary p q w) (output primary p q' w) := by
  have e0 := (Turned.unmod (t := t) h.base)
  have s := h.spot.turned e0
  have b := h.found.1.caps
  have e := k.local8.same_root k.found.1
    ⟨s,s.cov,fun hi _ => b.at_angle hi _⟩ k.near k.found.2
      (by rw [step_turn h.base h.close.right h.spot d, h.found.2])
  refine ⟨fun hi ψ => ?_⟩
  simp only [output, dressed, Pi.add_apply, e, turn]
  rw [e0.eq hi ψ]

theorem uniform (d : Spun primary 0 p q)
    (hi : i ∈ active primary) (ψ) : output primary p q w i ψ = w i ψ := by
  have tz : Turned primary 0 0 0 := ⟨fun _ _ => rfl⟩
  have z : fault primary q w 0 = 0 := by
    rw [d.fault_eq (.unmod h.base) tz, fault_zero h.local8.toBackdrop]; rfl
  have e := h.local8.same_root h.found.1 Bud.zero h.near h.found.2
    ((h.local8.step_iff h.close.right (.zero h.local8.outer)).mpr z)
  rw [output,e,add_zero]
  exact (h.local8.outer.around hi ψ).dress_eq (h.local8.unit.val hi ψ)
    ((Aligned.unmod h.base).phase hi ψ)

end Frame

/-! ## Return to the chart -/

def encode (primary : Bool) (w v : States) : States :=
  trimField primary (fun i ψ => chart (w i ψ) (v i ψ) - w i ψ)

theorem encode_at (w v) (hi : i ∈ active primary) (ψ) :
    encode primary w v i ψ = chart (w i ψ) (v i ψ) - w i ψ := by
  rw [encode,trim_at hi]

namespace Backdrop
variable (h : Backdrop primary p w) (k : Backdrop primary q v)
include h k

theorem encode_center (hi : i ∈ active primary) (ψ) :
    Centered i (encode primary w v i ψ) := by
  rw [encode_at _ _ hi]
  exact ((k.good hi ψ).centered.csmul _).sub (h.good hi ψ).centered

theorem encode_cov : Covered primary 0 (encode primary w v) := by
  intro i hi
  rw [encode, trim_at hi]
  exact (clear_chart (h.cov i hi) (k.cov i hi)
    (fun _ _ => (h.outer.around hi _).kip_nz (k.outer.around hi _))).sub (h.cov i hi)

theorem encode_spot : Spot primary w (encode primary w v) where
  off := (trim_field ..).off
  center := h.encode_center k
  zero_at hi ψ := by rw [encode_at _ _ hi, kip2_sub_right,
    (h.outer.around hi ψ).chart_kip (k.outer.around hi ψ), h.unit.val hi, sub_self]
  cov := (h.encode_cov k).widen (by norm_num)
  high hi ψ := gal_ceiling le_rfl (by norm_num) ((h.encode_cov k).band hi ψ)
  cyclic := ⟨fun hi ψ _ hn => by simp only [encode_at _ _ hi, h.cyclic.val hi ψ hn,
    k.cyclic.val hi ψ hn]⟩
  half hi ψ := by
    rw [reflect_center _ (h.encode_center k hi ψ)]
    simp only [encode_at _ _ hi, h.half hi, k.half hi]
  around hi ψ := by
    simp only [Pi.add_apply, encode_at _ _ hi, add_sub_cancel]
    exact (h.outer.around hi ψ).around_chart (k.outer.around hi ψ)

theorem encode_same : SameLines primary (w + encode primary w v) v :=
  ⟨fun hi ψ => by
    simp only [Pi.add_apply, encode_at _ _ hi, add_sub_cancel]
    exact ((h.outer.around hi ψ).chart_same (k.outer.around hi ψ)).symm⟩

theorem decode (a : Aligned primary v) (hi : i ∈ active primary) (ψ) :
    dressed (w + encode primary w v) i ψ = v i ψ :=
  ((h.encode_same k).same hi ψ).dress_eq i |>.trans
    ((k.outer.around hi ψ).dress_eq (k.unit.val hi ψ) (a.phase hi ψ))

theorem encode_bud (d : Caps primary j ε (v-w)) :
    Bud primary w j ε (encode primary w v) := by
  have f := h.encode_spot k
  refine ⟨f.toSlice,f.cov,fun hi ψ => ?_⟩
  have l := h.outer.around hi ψ
  have a := (k.outer.around hi ψ).chart_diff l l (d.at_angle hi ψ) (h.holds j hi ψ)
  rw [encode_at _ _ hi]
  simpa [chart, h.unit.val hi] using a

theorem encode_resid (hi : i ∈ active primary) (ψ) :
    residual primary q w (encode primary w v) i ψ = 0 :=
  ((h.encode_spot k).residual_iff h.unit k.unit (h.encode_same k)
    k.sound (k.caps 0).cov hi ψ).mpr (k.station hi ψ)

theorem encode_root : fault primary q w (encode primary w v) = 0 :=
  (trim_field ..).ext Fiber.zero.toTrimmedField fun _ hi ψ => by
    simp only [trim_at hi, h.encode_resid k hi, proj_zero, Pi.zero_apply]

end Backdrop

/-- A local comparison at any haze-tiny radius. -/
theorem Frame.local_gap {q' : Pairing} (h : Frame primary p q w)
    (k : Backdrop primary q' v) (a : Aligned primary v)
    (hj : 8 ≤ j) (tiny : ε ≺ₖ[haze] 1)
    (d : Caps primary j ε (v - output primary p q w))
    (c : Close primary q' q δ) :
    Caps primary j δ (v - output primary p q w) := by
  let η := |ε| + tol
  have l : Locale primary p w j η :=
    ⟨h.local8.toStable,hj,tiny.abs.add tol_haze⟩
  have t : tol ≲ₖ[haze] η := by unfold η; kgrow [tol_pos]
  have hy : Bud primary w j η (offset primary p q w) :=
    ⟨h.spot.toSlice,(h.small j).weaken t⟩
  have hx := l.encode_bud k ((d.weaken (by show ε ≲ₖ[haze] η; unfold η; kgrow [tol_pos])).trans
    ((h.change j).weaken t))
  have g := l.two_roots hx hy (h.close.weaken t) c
    ((l.step_iff k.sound (l.spot hx)).mpr (l.encode_root k)) h.found.2
  have e := dressed_caps (l.spot hx).toOuterChart h.spot.toOuterChart (δ := δ)
    (by simpa using g) (l.full hy)
  refine ⟨d.cov, fun hi ψ => ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, ← l.decode k a hi]
  exact e.at_angle hi ψ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
