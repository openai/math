module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloIncidenceFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Geodesic toolkit: ordinary stability

We put phase flow in the natural units to apply ODE theory. Growth factors
are affordable since the Lipschitz majorant (including the curvature term)
has bounded integral. We prepare the estimates also for the analytic part
and for use with arcs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith KArith.Vector

open Ultra Set ZoomCalc DSL
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Favor expected synthesizer paths (speed)

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas; assume relevant Base contracts through sections

set_option linter.unusedSectionVars false

section Estimates

/-!
## Pointwise estimates in Cartesian units

Internal estimates for phase-space stability. In particular, after scaling
there is a short list of inputs `Spot` from which the rescaled vector field
and its variation are just polynomial formulas (given also the metric
inverse). We bound those formulas in pairs to control perturbations.
-/

variable [GenericTheory] [Zoom]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]

/-! ## Max norm estimates -/

section
variable {r : K}

theorem size_pair_le {z : X × Y} : size z ≤ r ↔ size z.1 ≤ r ∧ size z.2 ≤ r := by
  rw [size_le_iff, size_le_iff, size_le_iff]
  refine ⟨fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, ⟨h.1, fun i => h.2 (.inr i)⟩⟩, ?_⟩
  rintro ⟨⟨h, h₁⟩, _, h₂⟩
  refine ⟨h, ?_⟩
  rintro (i|j)
  · exact h₁ i
  · exact h₂ j

theorem size_four_le {x : Fin 4 → X} : size x ≤ r ↔ ∀ i, size (x i) ≤ r := by
  simp only [size_le_iff]
  exact ⟨fun h i => ⟨h.1, fun j => h.2 ⟨i, j⟩⟩, fun h => ⟨(h 0).1, fun i => (h i.1).2 i.2⟩⟩

theorem size_row_le {g : Mat4 K} : size g ≤ r ↔ ∀ i, size (g i) ≤ r := by
  exact size_four_le (x := fun i => g i)

theorem size_four (x : Fin 4 → X) (i : Fin 4) : size (x i) ≤ size x :=
  size_four_le.mp le_rfl i

theorem size_sub_comm (x y : X) : size (x - y) = size (y - x) := by
  rw [← neg_sub y x, size_neg]

theorem size_triangle (x y z : X) : size (x - z) ≤ size (x - y) + size (y - z) := by
  simpa only [sub_add_sub_cancel] using size_add_le (x - y) (y - z)

theorem size_le_plus (x y : X) : size x ≤ size y + size (y - x) := by
  simpa only [size_sub_comm y x, add_comm (size y), sub_add_cancel] using size_add_le (x - y) y

theorem size_pos_mul {c : K} (hc : 0 < c) (x : X) : size (c • x) = c * size x := by
  rw [size_smul, abs_of_pos hc]

theorem size_inv_smul_le {x : X} {c : K} (hc : 0 < c) :
    size (c⁻¹ • x) ≤ r ↔ size x ≤ r * c := by
  rw [size_pos_mul (inv_pos.mpr hc), ← div_eq_inv_mul, div_le_iff₀ hc]

theorem size_smul_bound {x : X} {a s : K} (ha : size a ≤ r) (hx : size x ≤ s) :
    size (a • x) ≤ r * s := by
  rw [size_smul, ← size_k]
  exact mul_le_mul ha hx (size_nonneg _) ((size_nonneg _).trans ha)

theorem size_sum_four {f : Fin 4 → X} (h : ∀ i, size (f i) ≤ r) :
    size (∑ i, f i) ≤ 4 * r := by
  rw [Fin.sum_univ_four]
  refine (size_add_le ..).trans ?_
  karith [size_add_le (f 0 + f 1) (f 2), size_add_le (f 0) (f 1), h 0, h 1, h 2, h 3]

variable {s : K} {g g' : Mat4 K}

theorem size_mul_bound {a b : K} (ha : size a ≤ r) (hb : size b ≤ s) :
    size (a * b) ≤ r * s := by
  have h := size_smul_bound ha hb
  rwa [smul_eq_mul] at h

theorem size_mv {x : K4} (hg : size g ≤ r) (hx : size x ≤ s) :
    size (g *ᵥ x) ≤ 4 * (r * s) := by
  refine size_four_le.mpr fun i => ?_
  rw [Matrix.mulVec, dotProduct]
  refine size_sum_four fun j => ?_
  exact size_mul_bound (size_four_le.mp (size_row_le.mp hg i) j) (size_four_le.mp hx j)

theorem size_mm (hg : size g ≤ r) (hg' : size g' ≤ s) :
    size (g * g') ≤ 4 * (r * s) := by
  refine size_row_le.mpr fun i => size_four_le.mpr fun j => ?_
  rw [Matrix.mul_apply]
  refine size_sum_four fun k => ?_
  exact size_mul_bound (size_four_le.mp (size_row_le.mp hg i) k)
    (size_four_le.mp (size_row_le.mp hg' k) j)

theorem size_inv_sub {r' : K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hi : size g⁻¹ ≤ r) (hi' : size g'⁻¹ ≤ r') (h : size (g - g') ≤ s) :
    size (g⁻¹ - g'⁻¹) ≤ 16*r*s*r' := by
  have h' : size (g' - g) ≤ s := (size_sub_comm ..).trans_le h
  have e : g⁻¹ * (g' - g) * g'⁻¹ = g⁻¹ - g'⁻¹ := by
    rw [mul_sub, sub_mul, g.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hg),
      mul_assoc, g'.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hg'), mul_one, one_mul]
  rw [← e]
  exact (size_mm (size_mm hi h') hi').trans_eq (by karith)

/-- Concrete invertibility margin. -/
theorem also_invertible (hg : g.det ≠ 0) (hi : size g⁻¹ ≤ r)
    (h : size (g - g') ≤ s) (small : 32*r*s ≤ 1) :
    g'.det ≠ 0 ∧ size g'⁻¹ ≤ 2*r := by
  have hdet : g'.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y he
    have e : (g⁻¹ * (g-g')) *ᵥ (x-y) = x-y := by
      rw [mul_sub, Matrix.sub_mulVec, g.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hg),
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub g', he,
        sub_self, Matrix.mulVec_zero, sub_zero]
    have h0 := size_mv (x := x-y) (size_mm hi h) le_rfl
    rw [e] at h0
    refine sub_eq_zero.mp (size_eq_zero.mp ?_)
    have hp := size_nonneg (x-y)
    karith [hp, h0, small * hp]
  refine ⟨hdet, ?_⟩
  have hh := (size_le_plus g'⁻¹ g⁻¹).trans
    (add_le_add hi (size_inv_sub hg hdet hi le_rfl h))
  karith [hh, small * size_nonneg g'⁻¹]

end

/-! ## Pair bookkeeping

`Twin b e n r x x'`: both within the budget `b^n * r`,
difference within e times budget. Typically r=1 or r=D
for first variations with a perturbation of size D. -/

structure Twin (b e : K) (n : ℕ) (r : K) (x x' : X) : Prop where
  bound : 8 ≤ b
  err : 0 ≤ e
  left : size x ≤ b^n * r
  right : size x' ≤ b^n * r
  sub : size (x-x') ≤ b^n * r * e

namespace Twin
variable {b e e' : K} {n m : ℕ} {r s : K} {x x' y y' : X}

theorem pos (h : Twin b e n r x x') : 0 ≤ b^n * r :=
  (size_nonneg _).trans h.left

theorem weaken (h : Twin b e n r x x') (he : e ≤ e') : Twin b e' n r x x' :=
  ⟨h.bound, h.err.trans he, h.left, h.right,
    h.sub.trans (mul_le_mul_of_nonneg_left he h.pos)⟩

theorem widen (h : Twin b (e*s) n r x x') (hs : 1 ≤ s) :
    Twin b e n (s*r) x x' := by
  have he : 0 ≤ e := nonneg_of_mul_nonneg_left h.err (by karith [hs])
  have bd : b^n * r ≤ b^n * (s*r) := by karith [h.pos * hs]
  exact ⟨h.bound, he, h.left.trans bd, h.right.trans bd, h.sub.trans_eq (by karith)⟩

theorem pad (m : ℕ) (h : Twin b e n r x x') (hn : n ≤ m := by decide) :
    Twin b e m r x x' := by
  have hb : 0 < b := by karith [h.bound]
  have hr := nonneg_of_mul_nonneg_right h.pos (pow_pos hb n)
  have hp : b^n * r ≤ b^m * r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by karith [h.bound]) hn) hr
  exact ⟨h.bound, h.err, h.left.trans hp, h.right.trans hp,
    h.sub.trans (mul_le_mul_of_nonneg_right hp h.err)⟩

theorem neg (h : Twin b e n r x x') : Twin b e n r (-x) (-x') := by
  refine ⟨h.bound, h.err, (size_neg _).trans_le h.left, (size_neg _).trans_le h.right, ?_⟩
  rw [neg_sub_neg, size_sub_comm]
  exact h.sub

private theorem step (hb : 8 ≤ b) (hp : 0 ≤ b^n * r) :
    4 * (b^n * r) ≤ b^(n+1) * r := by
  rw [pow_succ]
  karith [hp, hb * hp]

theorem add (h : Twin b e n r x x') (g : Twin b e n r y y') :
    Twin b e (n+1) r (x+y) (x'+y') := by
  have bd : b^n*r + b^n*r ≤ b^(n+1)*r := by karith [step h.bound h.pos, h.pos]
  refine ⟨h.bound, h.err, (size_add_le ..).trans ((add_le_add h.left g.left).trans bd),
    (size_add_le ..).trans ((add_le_add h.right g.right).trans bd), ?_⟩
  rw [add_sub_add_comm]
  refine (size_add_le ..).trans ((add_le_add h.sub g.sub).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right bd h.err

theorem sum {f g : Fin 4 → X} (h : ∀ i, Twin b e n r (f i) (g i)) :
    Twin b e (n+1) r (∑ i, f i) (∑ i, g i) := by
  have h₀ := h 0
  have bd := step h₀.bound h₀.pos
  refine ⟨h₀.bound, h₀.err, (size_sum_four fun i => (h i).left).trans bd,
    (size_sum_four fun i => (h i).right).trans bd, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (size_sum_four fun i => (h i).sub).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right bd h₀.err

theorem smul {a a' : K} (h : Twin b e n r a a') (g : Twin b e m s x x') :
    Twin b e (n+m+1) (r*s) (a • x) (a' • x') := by
  have hb : 2 ≤ b := by karith [h.bound]
  have bd : b^n*r * (b^m*s) ≤ b^(n+m+1)*(r*s) := by
    rw [pow_succ, pow_add]
    have hb1 : 1 ≤ b := by karith [hb]
    karith [hb1 * h.pos * g.pos]
  refine ⟨h.bound, h.err, (size_smul_bound h.left g.left).trans bd,
    (size_smul_bound h.right g.right).trans bd, ?_⟩
  rw [show a • x - a' • x' = (a-a') • x + a' • (x-x') by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]]
  refine (size_add_le ..).trans ((add_le_add (size_smul_bound h.sub g.left)
    (size_smul_bound h.right g.sub)).trans ?_)
  rw [pow_succ, pow_add]
  karith [hb * h.pos * g.pos * h.err]

theorem pair {u u' : Y} (h : Twin b e n r x x') (g : Twin b e n r u u') :
    Twin b e n r (x,u) (x',u') := by
  refine ⟨h.bound, h.err, size_pair_le.mpr ⟨h.left, g.left⟩,
    size_pair_le.mpr ⟨h.right, g.right⟩, ?_⟩
  rw [Prod.mk_sub_mk]
  exact size_pair_le.mpr ⟨h.sub, g.sub⟩

theorem four {u u' : Fin 4 → X} (h : ∀ i, Twin b e n r (u i) (u' i)) :
    Twin b e n r u u' :=
  ⟨(h 0).bound, (h 0).err, size_four_le.mpr fun i => (h i).left,
    size_four_le.mpr fun i => (h i).right, size_four_le.mpr fun i => (h i).sub⟩

theorem eval {u u' : Fin 4 → X} (h : Twin b e n r u u') (i : Fin 4) :
    Twin b e n r (u i) (u' i) :=
  ⟨h.bound, h.err, size_four_le.mp h.left i, size_four_le.mp h.right i,
    size_four_le.mp h.sub i⟩

theorem row {u u' : Mat4 K} (h : Twin b e n r u u') (i : Fin 4) :
    Twin b e n r (u i) (u' i) :=
  ⟨h.bound, h.err, size_row_le.mp h.left i, size_row_le.mp h.right i,
    size_row_le.mp h.sub i⟩

variable {v v' w w' : K4} {p p' : Mat4 K}

theorem dot (h : Twin b e n r v v') (g : Twin b e m s w w') :
    Twin b e (n+m+2) (r*s) (v ⬝ᵥ w) (v' ⬝ᵥ w') := by
  unfold dotProduct
  refine sum fun i => ?_
  simpa only [smul_eq_mul] using (h.eval i).smul (g.eval i)

theorem mv (h : Twin b e n r p p') (g : Twin b e m s w w') :
    Twin b e (n+m+2) (r*s) (p *ᵥ w) (p' *ᵥ w') :=
  four fun i => (h.row i).dot g

theorem minusHalf {a a' : K} (h : Twin b e n r a a') :
    Twin b e n r (-a/2) (-a'/2) := by
  have H (c : K) : size (-c/2) ≤ size c := by
    rw [size_k, size_k, abs_div, abs_neg, abs_of_pos (by karith : (0 : K) < 2)]
    karith [abs_nonneg c]
  refine ⟨h.bound, h.err, (H _).trans h.left, (H _).trans h.right, ?_⟩
  rw [← sub_div, show -a - -a' = -(a-a') by karith]
  exact (H _).trans h.sub

theorem force {u : K} {k : ℕ} (h : Twin b e n r p p')
    (f : Twin b e m s v v') (g : Twin b e k u w w') :
    Twin b e (m+(n+k+2)+2) (s*(r*u)) (-bil p v w /2) (-bil p' v' w'/2) :=
  (f.dot (h.mv g)).minusHalf

end Twin

/-! ## Estimates for point jets -/

/-- Inputs to one evaluation of the rescaled vector field. -/
structure Spot where
  τ : K
  p : K4
  g : Mat4 K
  D : Fin 4 → Mat4 K

def spot (w : Scale) (g : Background K) (s : K) (z : Phase K) : Spot :=
  ⟨w.time s, w.p⁻¹ • z.2, g z.1, gradG w g z.1⟩

namespace Spot

def v (J : Spot) : K4 := -(J.g⁻¹ *ᵥ J.p)

def speed (J : Spot) : Phase K := (J.v, fun i => -bil (J.D i) J.v J.v / 2)

def rhs (J : Spot) : Phase K := J.τ • J.speed

/-- Roughly limited inputs. -/
structure Fits (b : K) (J : Spot) : Prop where
  time : |J.τ| ≤ b
  momentum : size J.p ≤ b
  det : J.g.det ≠ 0
  inv : size J.g⁻¹ ≤ b
  grad : size J.D ≤ b

/-- Tether on the inputs. The curvature majorant L can be large. -/
structure Similar (b e L : K) (J J' : Spot) : Prop where
  bound : 8 ≤ b
  err : 0 ≤ e
  large : 1 ≤ L
  left : Fits b J
  right : Fits b J'
  time : |J.τ - J'.τ| ≤ b*e
  momentum : size (J.p - J'.p) ≤ b*e
  metric : size (J.g - J'.g) ≤ b*e
  grad : size (J.D - J'.D) ≤ b*(e*L)

namespace Similar

variable {b e L : K} {J J' : Spot} (h : Similar b e L J J')
include h

theorem timeTwin : Twin b e 1 1 J.τ J'.τ := by
  refine ⟨h.bound, h.err, ?_, ?_, ?_⟩ <;> rw [size_k, pow_one, mul_one]
  exacts [h.left.time, h.right.time, h.time]

theorem invTwin : Twin b e 5 1 J.g⁻¹ J'.g⁻¹ := by
  have h1 : 1 ≤ b := by karith [h.bound]
  have h0 : 0 ≤ b := by karith [h1]
  have hpow : b ≤ b^5*1 := by
    rw [mul_one]
    exact le_self_pow₀ h1 (by decide)
  refine ⟨h.bound, h.err, h.left.inv.trans hpow, h.right.inv.trans hpow,
    (size_inv_sub h.left.det h.right.det h.left.inv h.right.inv h.metric).trans ?_⟩
  have h2 : 16 ≤ b*b := by karith [h.bound, h.bound * h.bound]
  karith [h2 * h0 * h0 * h0 * h.err]

theorem velTwin : Twin b e 8 1 J.v J'.v := by
  have hp : Twin b e 1 1 J.p J'.p := by
    refine ⟨h.bound, h.err, ?_, ?_, ?_⟩ <;> rw [pow_one, mul_one]
    exacts [h.left.momentum, h.right.momentum, h.momentum]
  simpa only [v, mul_one] using (h.invTwin.mv hp).neg

theorem le_scaled : e ≤ e*L := by karith [h.err * h.large]

theorem gradTwin : Twin b (e*L) 1 1 J.D J'.D := by
  refine ⟨h.bound, h.err.trans h.le_scaled, ?_, ?_, ?_⟩ <;> rw [pow_one, mul_one]
  exacts [h.left.grad, h.right.grad, h.grad]

theorem speedTwin : Twin b (e*L) 21 1 J.speed J'.speed := by
  have hh := h.velTwin.weaken h.le_scaled
  refine (hh.pad 21).pair (.four fun i => ?_)
  simpa only [mul_one] using (h.gradTwin.eval i).force hh hh

theorem diff : size (J.rhs - J'.rhs) ≤ b^23 * L * e := by
  have hh : Twin b (e*L) 23 1 J.rhs J'.rhs := by
    simpa only [rhs, mul_one] using (h.timeTwin.weaken h.le_scaled).smul h.speedTwin
  exact hh.sub.trans_eq (by rw [mul_one, mul_assoc, mul_comm L e])

end Similar

abbrev Curvature := Fin 4 → Fin 4 → Mat4 K

/-- Directional velocity correction. -/
def dv (J : Spot) (z : Phase K) : K4 :=
  -(J.g⁻¹ *ᵥ (z.2 + (∑ i, z.1 i • J.D i) *ᵥ J.v))

def dSpeed (J : Spot) (H : Curvature) (z : Phase K) : Phase K :=
  (J.dv z, fun i =>
    -bil ((∑ j, z.1 j • H j) i) J.v J.v / 2 +
    (-bil (J.D i) (J.dv z) J.v / 2 + -bil (J.D i) J.v (J.dv z) / 2))

def dRhs (J : Spot) (H : Curvature) (z : Phase K) (σ : K) : Phase K :=
  σ • J.speed + J.τ • J.dSpeed H z

namespace Similar
variable {b e L : K} {J J' : Spot} (h : Similar b e L J J')
variable {z z' : Phase K} {H H' : Curvature} {r : K}
include h

theorem dvTwin (hx : Twin b e 0 r z.1 z'.1) (hp : Twin b e 0 r z.2 z'.2) :
    Twin b (e*L) 21 r (J.dv z) (J'.dv z') := by
  have hv := h.velTwin.weaken h.le_scaled
  have ha := hx.weaken h.le_scaled
  have hd := (Twin.sum fun i => (ha.eval i).smul (h.gradTwin.eval i)).mv hv
  rw [mul_one, mul_one] at hd
  have hq := ((hp.weaken h.le_scaled).pad 13).add hd
  simpa only [dv, one_mul] using ((h.invTwin.weaken h.le_scaled).mv hq).neg

theorem dSpeedTwin (hc : Twin b e 0 L H H')
    (hx : Twin b e 0 r z.1 z'.1) (hp : Twin b e 0 r z.2 z'.2) :
    Twin b e 36 (L*r) (J.dSpeed H z) (J'.dSpeed H' z') := by
  have hv := h.velTwin.weaken h.le_scaled
  have hw := h.dvTwin hx hp
  refine ((hw.widen h.large).pad 36).pair (.four fun i => ?_)
  have hD := h.gradTwin.eval i
  have ha := ((Twin.sum fun j => (hx.eval j).smul (hc.eval j)).eval i).force h.velTwin h.velTwin
  rw [mul_one, one_mul, mul_comm r L] at ha
  have hd := hD.force hw hv
  have hf := hD.force hv hw
  simp only [one_mul, mul_one] at hd hf
  exact (ha.pad 35).add ((hd.add hf).widen h.large)

theorem dRhsTwin (hc : Twin b e 0 L H H') {σ σ' : K}
    (hx : Twin b e 0 r z.1 z'.1) (hp : Twin b e 0 r z.2 z'.2) (ht : Twin b e 0 r σ σ') :
    Twin b e 39 (L*r) (J.dRhs H z σ) (J'.dRhs H' z' σ') := by
  have ha := (ht.weaken h.le_scaled).smul h.speedTwin
  have hd := h.timeTwin.smul (h.dSpeedTwin hc hx hp)
  rw [mul_one] at ha
  rw [one_mul] at hd
  exact ((ha.widen h.large).pad 38).add hd

theorem mono {e' : K} (le : e ≤ e') : Similar b e' L J J' := by
  have hb : 0 ≤ b := by karith [h.bound]
  have hL : 0 ≤ L := by karith [h.large]
  have m := mul_le_mul_of_nonneg_left le hb
  exact ⟨h.bound, h.err.trans le, h.large, h.left, h.right, h.time.trans m,
    h.momentum.trans m, h.metric.trans m, h.grad.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le hL) hb)⟩

private theorem seed {x x' : X} (hx : size x ≤ r) (hx' : size x' ≤ r)
    (hd : size (x-x') ≤ e*r) : Twin b e 0 r x x' := by
  refine ⟨h.bound, h.err, ?_, ?_, ?_⟩ <;> rw [pow_zero, one_mul]
  exacts [hx, hx', hd.trans_eq (mul_comm ..)]

/-- Uniform perturbation bounds for the first variation formula.

No L factor needed to bound the velocity variation itself, just its
discrepancy. Note there's no L² on the discrepancy of the differentiated
RHS either. -/
theorem variation {σ σ' : K}
    (hc : size H ≤ L) (hc' : size H' ≤ L) (hh : size (H-H') ≤ e*L)
    (hz : size z ≤ r) (hz' : size z' ≤ r)
    (ht : |σ| ≤ r) (ht' : |σ'| ≤ r) (htd : |σ-σ'| ≤ e*r) :
    size (J.dv z) ≤ b^39 * r ∧ size (J.dRhs H z σ) ≤ b^39 * L * r ∧
    size (J.dv z - J'.dv z') ≤ b^39 * L * (e*r + size (z-z')) ∧
    size (J.dRhs H z σ - J'.dRhs H' z' σ') ≤ b^39 * L * (e*r + size (z-z')) := by
  have hr := (size_nonneg _).trans hz
  obtain ⟨d, hed, hd⟩ : ∃ d : K, e ≤ d ∧ d*r = e*r + size (z-z') := by
    rcases hr.eq_or_lt with hr0 | hr0
    · rw [← hr0] at hz hz'
      have az := size_eq_zero.mp (hz.antisymm (size_nonneg _))
      have az' := size_eq_zero.mp (hz'.antisymm (size_nonneg _))
      exact ⟨e, le_rfl, by rw [az, az', sub_self, size_zero, add_zero]⟩
    · refine ⟨_, (le_div_iff₀ hr0).mpr (le_add_of_nonneg_right (size_nonneg (z-z'))),
        div_mul_cancel₀ _ hr0.ne'⟩
  have g := h.mono hed
  have Hh := g.seed hc hc' (hh.trans (mul_le_mul_of_nonneg_right hed
    (by karith [h.large])))
  have dz : size (z-z') ≤ d*r := hd ▸ le_add_of_nonneg_left (mul_nonneg h.err hr)
  rw [size_pair_le, Prod.fst_sub, Prod.snd_sub] at dz
  rw [size_pair_le] at hz hz'
  have hx := g.seed hz.1 hz'.1 dz.1
  have hp := g.seed hz.2 hz'.2 dz.2
  rw [← size_k] at ht ht' htd
  have hs := g.seed ht ht' (htd.trans (mul_le_mul_of_nonneg_right hed hr))
  have hv := (g.dvTwin hx hp).pad 39
  have ha := g.dRhsTwin Hh hx hp hs
  rw [← hd]
  exact ⟨hv.left, ha.left.trans_eq (mul_assoc ..).symm,
    hv.sub.trans_eq (by ac_rfl), ha.sub.trans_eq (by ac_rfl)⟩

end Similar

theorem Fits.similar_self {b L : K} {J : Spot} (h : Fits b J) (hb : 8 ≤ b) (hL : 1 ≤ L) :
    Similar b 0 L J J := by
  refine ⟨hb, le_rfl, hL, h, h, ?_, ?_, ?_, ?_⟩ <;> simp [size_zero]

end Spot

/-! ## Scaling -/

namespace Scale
variable (w : Scale)

def unL : Phase K →ₗ[K] Phase K where
  toFun := w.un
  map_add' x y := by simp [un]
  map_smul' t z := by
    simp only [un, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_comm _ t]
    rfl

theorem unL_apply (z : Phase K) : w.unL z = w.un z := rfl

theorem un_zero : w.un 0 = 0 :=
  w.unL.map_zero

theorem un_add (x y : Phase K) : w.un (x+y) = w.un x + w.un y :=
  w.unL.map_add x y

theorem un_sub (x y : Phase K) : w.un (x-y) = w.un x - w.un y :=
  w.unL.map_sub x y

structure Positive : Prop where
  hx : 0 < w.x
  hp : 0 < w.p

variable {w : Scale}

theorem Positive.un_re (h : w.Positive) (z : Phase K) : w.un (w.re z) = z := by
  simp only [un, re, inv_smul_smul₀ h.hx.ne', inv_smul_smul₀ h.hp.ne']

theorem Positive.re_un (h : w.Positive) (z : Phase K) : w.re (w.un z) = z := by
  simp only [un, re, smul_inv_smul₀ h.hx.ne', smul_inv_smul₀ h.hp.ne']

def Positive.equiv (h : w.Positive) : Phase K ≃ₗ[K] Phase K where
  __ := w.unL
  invFun := w.re
  left_inv := h.re_un
  right_inv := h.un_re

theorem Positive.un_le (h : w.Positive) {z : Phase K} {r : K} :
    size (w.un z) ≤ r ↔ size z.1 ≤ r*w.x ∧ size z.2 ≤ r*w.p := by
  rw [un, size_pair_le, size_inv_smul_le h.hx, size_inv_smul_le h.hp]

theorem time_sub (w : Scale) (s s' : K) :
    w.time (s-s') = w.time s - w.time s' :=
  mul_sub ..

end Scale

section
variable {w : Scale}

theorem spot_v (g : Background K) (s : K) (z : Phase K) :
    (spot w g s z).v = w.p⁻¹ • vel g z := by
  simp only [spot, Spot.v, vel, Matrix.mulVec_smul, smul_neg]

theorem spot_rhs (h : w.Positive) (g : Background K) (s : K) (z : Phase K) :
    (spot w g s z).rhs = w.un (s • ham g z) := by
  have hx := h.hx.ne'
  have hp := h.hp.ne'
  rw [Spot.rhs, Spot.speed, spot_v, spot, Scale.time, ham, Scale.un]
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_smul]
    rw [show w.p / w.x * s * w.p⁻¹ = w.x⁻¹ * s by field_simp]
  funext i
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, gradG, bil, Matrix.mulVec_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct]
  field_simp

end

/-! ## Tank bookkeeping -/

section
variable {w : Scale} {B b r s t : K} {g : Background K}
variable {c : K → Phase K} {L : K → K}

theorem Scale.Positive.un_sub_le (h : w.Positive) {z y : Phase K} :
    size (w.un (z-y)) ≤ r ↔ size (z.1-y.1) ≤ r*w.x ∧ size (z.2-y.2) ≤ r*w.p := by
  rw [h.un_le, Prod.fst_sub, Prod.snd_sub]

theorem Breathes.mono {U V : Set K4} (h : Breathes g V) (hu : U ⊆ V) : Breathes g U := by
  obtain ⟨e, hl, hh⟩ := h
  refine ⟨e, hl.mono ?_, fun x hx => hh x (hu hx)⟩
  rintro y ⟨x, hx, hy⟩
  exact ⟨x, hu hx, hy⟩

theorem Bounds.mono {x : K4} {A A' : K} (h : Bounds w B A g x) (hb : B ≤ b) (ha : A ≤ A') :
    Bounds w b A' g x :=
  ⟨h.det_ne, h.val.trans hb, h.inv.trans hb, h.grad.trans hb, h.hess.trans ha⟩

namespace Tank
variable (h : Tank w B r L g c s)
include h

theorem positive : w.Positive :=
  ⟨h.pos_x, h.pos_p⟩

theorem here (t : K) : size (w.un (c t-c t)) ≤ r := by
  rw [sub_self, Scale.un_zero, size_zero]
  exact h.pos_r.le

theorem here_x (t : K) : size ((c t).1-(c t).1) ≤ r*w.x :=
  (h.positive.un_sub_le.mp (h.here t)).1

theorem core (ht : t ∈ Icc (0 : K) 1) : Bounds w B (L t) g (c t).1 :=
  h.bounds ht (h.here_x t)

theorem retime {s' : K} (hb : B ≤ b) (ht : |w.time s'| ≤ b) :
    Tank w b r L g c s' where
  __ := h
  one_le := h.one_le.trans hb
  budget := h.budget.trans hb
  time := ht
  momentum hm := (h.momentum hm).trans (mul_le_mul_of_nonneg_right hb h.pos_p.le)
  bounds hm hx := (h.bounds hm hx).mono hb le_rfl

theorem momentum_le (ht : t ∈ Icc (0 : K) 1) {z : Phase K}
    (hz : size (w.un (z-c t)) ≤ r) : size z.2 ≤ (B+1)*w.p := by
  apply (size_le_plus _ (c t).2).trans
  rw [size_sub_comm]
  karith [(h.positive.un_sub_le.mp hz).2, h.momentum ht, h.le_one * h.pos_p]

theorem shift {c' : K → Phase K} (hl : LiftsOn c' (Icc 0 1))
    (hc : ∀ t ∈ Icc (0 : K) 1, size (w.un (c' t-c t)) ≤ r/2) :
    Tank w (B+1) (r/2) L g c' s := by
  have hb : B ≤ B+1 := by karith
  have hr : r/2 ≤ r := by karith [h.pos_r]
  have transfer {t : K} {x : K4} (ht : t ∈ Icc (0 : K) 1)
      (hx : size (x - (c' t).1) ≤ r/2*w.x) : size (x-(c t).1) ≤ r*w.x := by
    karith [size_triangle x (c' t).1 (c t).1, hx, (h.positive.un_sub_le.mp (hc t ht)).1]
  refine {
    h.retime hb (h.time.trans hb) with
    lifts := hl
    pos_r := half_pos h.pos_r
    le_one := hr.trans h.le_one
    momentum := fun ht => h.momentum_le ht ((hc _ ht).trans hr)
    bounds := fun ht hx => (h.bounds ht (transfer ht hx)).mono hb le_rfl
    breathes := h.breathes.mono ?_
  }
  rintro x ⟨t, ht, hx⟩
  exact ⟨t, ht, transfer ht hx⟩

/- Lipschitz propagation into the point estimates. -/

theorem fits (hb : 32*B ≤ b) (ht : t ∈ Icc (0 : K) 1)
    {z : Phase K} (hz : size (w.un (z-c t)) ≤ r) :
    Spot.Fits b (spot w g s z) := by
  have hg := h.bounds ht (h.positive.un_sub_le.mp hz).1
  have h1 : B ≤ b := by karith [hb, h.one_le]
  have hp := (size_inv_smul_le h.pos_p).mpr (h.momentum_le ht hz)
  unfold spot
  exact ⟨h.time.trans h1, hp.trans (by karith [hb, h.one_le]),
    hg.det_ne, hg.inv.trans h1, hg.grad.trans h1⟩

omit h in
private theorem rescale {a d r p q x y : K} (hx : 0 < x)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (hr : 0 ≤ r) (hl : q ≤ p) (hy : y ≤ r*x)
    (ha : a*x ≤ q*d*y) : a ≤ p*(r*d) := by
  apply le_of_mul_le_mul_right _ hx
  karith [ha, hy * hq * hd, hl * hr * hx * hd]

theorem rhs_lip (hb : 32*B ≤ b) (ht : t ∈ Icc (0 : K) 1) {z z' : Phase K}
    (hz : size (w.un (z-c t)) ≤ r) (hz' : size (w.un (z'-c t)) ≤ r)
    (hg : size (g z.1 - g z'.1)*w.x ≤ 4*B*size (z.1-z'.1))
    (hd : size (gradG w g z.1 - gradG w g z'.1)*w.x ≤ 4*L t*size (z.1-z'.1)) :
    size (w.un (s • ham g z) - w.un (s • ham g z')) ≤
      b^23 * L t * size (w.un (z-z')) := by
  rw [← spot_rhs h.positive, ← spot_rhs h.positive]
  have hb' : 8 ≤ b := by karith [hb, h.one_le]
  have he := size_nonneg (w.un (z-z'))
  have h1 : size (w.un (z-z')) ≤ b*size (w.un (z-z')) := by karith [hb' * he, he]
  obtain ⟨hx, hp⟩ := h.positive.un_sub_le.mp (le_refl (size (w.un (z-z'))))
  refine Spot.Similar.diff ⟨hb', he, h.major ht, h.fits hb ht hz, h.fits hb ht hz',
    ?_, ?_, ?_, ?_⟩ <;> simp only [spot]
  · exact (by rw [sub_self, abs_zero]; exact he.trans h1)
  · rw [← smul_sub]
    exact ((size_inv_smul_le h.pos_p).mpr hp).trans h1
  · rw [← mul_one (size (w.un (z-z')))]
    rw [← mul_one (4*B)] at hg
    exact rescale h.pos_x (by karith [h.one_le]) zero_le_one he
      (by karith [h.one_le, hb]) hx hg
  · exact rescale h.pos_x (by karith) (by karith [h.major ht]) he (by karith [hb']) hx hd

theorem rhs_peer (hb : 32*B ≤ b) {z : Phase K} {g' : Background K} {s' ε : K}
    (hp : Peer w g c z s g' s' ε) (small : 32*B*ε ≤ 1)
    (ht : t ∈ Icc (0 : K) 1) :
    size (w.un (s' • ham g' (c t) - s • ham g (c t))) ≤ b^23 * ε := by
  rw [Scale.un_sub, ← spot_rhs h.positive, ← spot_rhs h.positive, ← mul_one (b^23)]
  have hb' : 8 ≤ b := by karith [hb, h.one_le]
  have he := (size_nonneg _).trans hp.init
  have h1 : ε ≤ b*ε := by karith [hb' * he, he]
  have dt := hp.dt
  rw [Scale.time_sub] at dt
  have hf := h.fits hb ht (h.here t)
  refine Spot.Similar.diff ⟨hb', he, le_rfl, ?_, hf, dt.trans h1, ?_,
    (hp.metric t ht).trans h1, ?_⟩
  · have cg := h.core ht
    obtain ⟨hg, hi⟩ := also_invertible cg.det_ne cg.inv
      ((size_sub_comm ..).trans_le (hp.metric t ht)) small
    have h2 : 2*B ≤ b := by karith [hb, h.one_le]
    have hc : B + ε ≤ b := by karith [h2, small, h.one_le, h.one_le * he]
    refine ⟨?_, hf.momentum, hg, hi.trans h2, ?_⟩ <;> simp only [spot]
    · karith [abs_sub_abs_le_abs_sub (w.time s') (w.time s), dt, h.time, hc]
    · refine (size_le_plus _ (gradG w g (c t).1)).trans ?_
      rw [size_sub_comm]
      exact (add_le_add cg.grad (hp.grad t ht)).trans hc
  · simp only [spot, sub_self, size_zero]
    exact he.trans h1
  · rw [mul_one]
    exact (hp.grad t ht).trans h1

end Tank

end

end Estimates

variable [Zoom]
variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable {Y S : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
variable [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]

/-! ## ODE transformations -/

section

variable {F : K → X → X} {G : K → Y → Y} {c : K → X} {d : K → Y} {I : Set K}

theorem solves_change (h : SolvesZ F c I) (e : X →ₗ[K] Y) (y : Y)
    (hd : ∀ t ∈ I, d t = e (c t) + y)
    (he : ∀ t ∈ I, G t (d t) = e (F t (c t))) : SolvesZ G d I := by
  refine ⟨((h.lifts.linear e).add (.const y)).congr fun t ht => (hd t ht).symm,
    (h.lifts_rhs.linear e).congr fun t ht => (he t ht).symm, ?_⟩
  intro a b hb
  rw [hd b (hb right_mem_uIcc), hd a (hb left_mem_uIcc), add_sub_add_right_eq_sub,
    ← map_sub, h.sub hb, map_integralZ]
  apply integralZ_congr'
  rw [boxZ_set_k]
  exact fun t ht => (he t (hb ht)).symm

theorem solves_linear (h : SolvesZ F c I) (e : X →ₗ[K] Y)
    (he : ∀ t ∈ I, G t (e (c t)) = e (F t (c t))) :
    SolvesZ G (fun t => e (c t)) I :=
  solves_change h e 0 (fun _ _ => (add_zero _).symm) he

theorem flow_change (h : FlowZ F c I) (e : X ≃ₗ[K] Y)
    (he : ∀ t x, G t (e x) = e (F t x)) :
    FlowZ G (fun t => e (c t)) I := by
  refine ⟨solves_linear h.toSolvesZ e.toLinearMap (fun t _ => he t (c t)), ?_⟩
  intro a b d hb hd ha
  have hm : SolvesZ F (fun t => e.symm (d t)) (uIcc a b) := by
    refine solves_linear hd e.symm.toLinearMap fun t _ => ?_
    change F t (e.symm _) = e.symm _
    apply e.injective
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact h.unique hb hm (by rw [ha, e.symm_apply_apply])

end

theorem short_mul (s : K) {t} (ht : t ∈ Icc (0 : K) 1) : s*t ∈ uIcc 0 s := by
  rcases le_total 0 s with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg h ht.1, mul_le_of_le_one_right h ht.2⟩
  · rw [uIcc_of_ge h]
    exact ⟨by karith [h * ht.2], mul_nonpos_of_nonpos_of_nonneg h ht.1⟩

theorem shorter {s t : K} (hs : s ∈ Icc (0 : K) 1) (ht : t ∈ Icc (0 : K) 1) :
    s*t ∈ Icc (0 : K) 1 :=
  ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_right hs.1 ht.2).trans hs.2⟩

theorem from_short {s t : K} (ht : t ∈ uIcc 0 s) :
    ∃ j ∈ Icc (0 : K) 1, t = s*j := by
  rcases lt_trichotomy 0 s with h|h|h
  · rw [uIcc_of_le h.le] at ht
    exact ⟨t/s, ⟨div_nonneg ht.1 h.le, (div_le_one h).mpr ht.2⟩, (mul_div_cancel₀ t h.ne').symm⟩
  · rw [← h, uIcc_self, mem_singleton_iff] at ht
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by rw [ht, mul_zero]⟩
  · rw [uIcc_of_ge h.le] at ht
    exact ⟨t/s, ⟨div_nonneg_of_nonpos ht.2 h.le, (div_le_one_of_neg h).mpr ht.1⟩,
      (mul_div_cancel₀ t h.ne).symm⟩

variable [IntegrationTheory] [GenericTheory] [SolveTheory]

private theorem lifts_single (f : K → X) : LiftsOn f ({0} : Set K) :=
  (LiftsOn.const (f 0)).congr fun _ h => congrArg f (mem_singleton_iff.mp h).symm

variable {g : Background K} {z : Phase K} {s : K}

theorem reaches_zero (g : Background K) (z : Phase K) : Reaches g z 0 := by
  rw [Reaches, uIcc_self]
  refine ⟨⟨lifts_single _, lifts_single _, ?_⟩, ?_⟩
  · intro a b h
    obtain rfl : a = 0 := h left_mem_uIcc
    obtain rfl : b = 0 := h right_mem_uIcc
    rw [sub_self]
    symm
    refine integralZ_eq_zero_of_mass_zero (by rw [boxZ_mass_k, sub_self]) ?_
    rw [boxZ_set_k, uIcc_self]
    exact lifts_single _
  · intro a b _ h
    obtain rfl : a = 0 := h left_mem_uIcc
    obtain rfl : b = 0 := h right_mem_uIcc
    exact fun _ => id

theorem track_flow (h : Reaches g z s) :
    FlowZ (fun _ y => s • ham g y) (track g z s) (Icc 0 1) := by
  have hm : MapsTo (fun t => 0 + t*s) (Icc 0 1) (uIcc 0 s) := by
    intro t ht
    dsimp only
    rw [zero_add, mul_comm]
    exact short_mul s ht
  unfold track
  simpa only [zero_add, mul_comm _ s] using h.flow.affine hm

theorem reaches_of_track {d : K → Phase K}
    (h : FlowZ (fun _ y => s • ham g y) d (Icc 0 1)) (hd : d 0 = z) :
    Reaches g z s := by
  by_cases hs : s = 0
  · exact hs ▸ reaches_zero g z
  have hm : MapsTo (fun t => 0 + t*s⁻¹) (uIcc 0 s) (Icc 0 1) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := from_short ht
    dsimp only
    rw [zero_add, mul_comm s, mul_inv_cancel_right₀ hs]
    exact hj
  have hf := h.affine hm
  simp only [inv_smul_smul₀ hs, zero_add] at hf
  rw [Reaches, sail_def]
  have hh := hf.flow ordConnected_uIcc left_mem_uIcc
  simpa only [zero_mul, hd] using hh

/-! ## Rescaled flow -/

variable {w : Scale}

/-- Units around any constant phase o. -/
def odeField (w : Scale) (g : Background K) (s : K) (o : Phase K)
    (_ : K) (y : Phase K) : Phase K :=
  w.un (s • ham g (w.re y + o))

def readPath (w : Scale) (c : K → Phase K) (o : Phase K) (t : K) : Phase K :=
  w.un (c t - o)

theorem reaches_of_rescaled {d : K → Phase K} (hw : w.Positive)
    (h : FlowZ (odeField w g s 0) d (Icc 0 1)) (hd : d 0 = w.un z) :
    Reaches g z s ∧ ∀ t ∈ Icc (0 : K) 1, w.un (track g z s t) = d t := by
  have hf : FlowZ (fun _ y => s • ham g y) (fun t => w.re (d t)) (Icc 0 1) := by
    refine flow_change h hw.equiv.symm fun t x => ?_
    change s • ham g (w.re x) = w.re (odeField ..)
    rw [odeField, hw.re_un, add_zero]
  have h0 : w.re (d 0) = z := by rw [hd, hw.re_un]
  have hr := reaches_of_track hf h0
  refine ⟨hr, fun t ht => ?_⟩
  have hs : uIcc 0 t ⊆ Icc 0 1 := ordConnected_Icc.uIcc_subset
    (left_mem_Icc.mpr zero_le_one) ht
  have e := hf.unique hs ((track_flow hr).toSolvesZ.mono hs)
    ((track_zero ..).trans h0.symm)
  rw [e, hw.un_re]

theorem solves_rescaled (hw : w.Positive) (h : Reaches g z s) (o : Phase K) :
    SolvesZ (odeField w g s o) (readPath w (track g z s) o) (Icc 0 1) := by
  refine solves_change (track_flow h).toSolvesZ w.unL (-w.un o) (fun t _ => ?_)
    (fun t _ => ?_)
  · rw [readPath, Scale.un_sub, sub_eq_add_neg, Scale.unL_apply]
  · rw [odeField, readPath, hw.re_un, sub_add_cancel, Scale.unL_apply]

variable {c : K → Phase K}

theorem defect_readPath (hw : w.Positive) (t : K) :
    size (defectZ (odeField w g s 0) 0 (w.un z) (readPath w c 0) t) =
      residual w g c z s t := by
  rw [residual, defectZ, defectZ]
  simp only [readPath, odeField, sub_zero, add_zero, hw.re_un, Scale.un_sub]
  rw [← Scale.unL_apply (z := integralZ ..), map_integralZ]
  simp only [Scale.unL_apply]

theorem size_readPath (hw : w.Positive) (t : K) (o x : Phase K) :
    size (w.un (w.re x + o - c t)) = size (x - readPath w c o t) := by
  rw [← sub_sub_eq_add_sub, Scale.un_sub, hw.un_re, readPath]

/-! ## Affordable Gronwall -/

variable {M C B : ℝ} {L : K → K} {a b t : K}

theorem segment (ht : t ∈ Icc (0 : K) 1) : uIcc 0 t ⊆ Icc (0 : K) 1 :=
  ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr zero_le_one) ht

theorem segment' (ht : t ∈ Icc (0 : K) 1) : (boxZ (0 : K) t).set ⊆ Icc 0 1 := by
  rw [boxZ_set_k]
  exact segment ht

theorem int_nonneg (hab : a ≤ b) (hl : LiftsOn L (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ L t) : 0 ≤ ∫ᶻ t in a..b, L t := by
  refine (integralZ_zero _).symm.trans_le
    (integralZ_mono_finite ?_ (.const _) ?_ ?_)
  · rw [boxZ_mass_k]
    exact sub_nonneg.mpr hab
  · rwa [boxZ_set_k, uIcc_of_le hab]
  · rwa [boxZ_set_k, uIcc_of_le hab]

theorem real_nonneg (h : 0 ≤ B) : 0 ≤ K.real B :=
  (map_zero _).symm.trans_le (K.real_strictMono.monotone h)

theorem one_real (h : 1 ≤ B) : 1 ≤ K.real B :=
  (map_one _).symm.trans_le (K.real_strictMono.monotone h)

structure Allowance (M : ℝ) (L : K → K) : Prop where
  lifts : LiftsOn L (Icc 0 1)
  nonneg : ∀ t ∈ Icc (0 : K) 1, 0 ≤ L t
  budget : (∫ᶻ t in (0 : K)..1, L t) ≤ K.real M

namespace Allowance

variable (h : Allowance M L)
include h

theorem scale (hc : 0 ≤ C) : Allowance (C*M) (fun t => K.real C * L t) := by
  have hc' := real_nonneg hc
  refine ⟨(LiftsOn.const _).mul h.lifts, fun t ht => mul_nonneg hc' (h.nonneg t ht), ?_⟩
  rw [map_mul, integralZ_const_mul]
  exact mul_le_mul_of_nonneg_left h.budget hc'

theorem slice (hs : uIcc a b ⊆ Icc 0 1) : |∫ᶻ t in a..b, L t| ≤ K.real M := by
  have hu := uIcc_of_le (show (0 : K) ≤ 1 from zero_le_one)
  have hu' : |∫ᶻ t in (0 : K)..1, L t| ≤ K.real M := by
    rw [abs_of_nonneg (int_nonneg zero_le_one h.lifts h.nonneg)]
    exact h.budget
  refine (SolveAPI.Gronwall.abs_int_mono ?_ ?_ ?_).trans hu'
  · rw [hu]; exact h.lifts
  · rw [hu]; exact h.nonneg
  · rwa [hu]

theorem growth (hs : uIcc a b ⊆ Icc 0 1) : growthZ L a b ≤ K.real (Real.exp M) := by
  rw [← K.exp_real]
  exact K.exp_le_exp (.real _) (h.slice hs)

end Allowance

private theorem on_tube {Y S : Type} [Reps Y S] {f : K → X → Y}
    {I : Set K} {D : K → Set X} {x : K → X}
    (hf : LiftsOn (Function.uncurry f) (tubeZ I D))
    (hx : LiftsOn x I) (hm : ∀ t ∈ I, x t ∈ D t) :
    LiftsOn (fun t => f t (x t)) I :=
  hf.comp (LiftsOn.id.pair hx) (fun t ht => ⟨ht, hm t ht⟩)

private theorem tube_ivp {F : K → X → X} {c : K → X} {x : X} {r E : K}
    (h : FlowLipZ F (Icc 0 1) (fun t => {z | size (z-c t) ≤ r}) L)
    (hc : LiftsOn c (Icc 0 1)) (hr : 0 < r) (ha : Allowance M L)
    (hd : ∀ t ∈ Icc 0 1, size (defectZ F 0 x c t) ≤ E)
    (hs : E * K.real (Real.exp M) < r) :
    FlowZ F (flowZ F 0 x) (Icc 0 1) ∧
      ∀ t ∈ Icc 0 1, size (flowZ F 0 x t - c t) ≤ E * K.real (Real.exp M) := by
  have h0 : (0 : K) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have he := (size_nonneg _).trans (hd 0 h0)
  have hg : 0 ≤ K.real (Real.exp M) := real_nonneg (Real.exp_pos M).le
  obtain ⟨hf, hi⟩ := h.ivp_ball ordConnected_Icc h0 hc (.const _)
    (x := x) (by
      intro b hb t ht
      exact (mul_le_mul_of_nonneg_left (ha.growth (segment hb)) (size_nonneg _)).trans_lt
        ((mul_le_mul_of_nonneg_right (hd t (segment hb ht)) hg).trans_lt hs))
  refine ⟨hf, fun t ht => ?_⟩
  have seg := segment ht
  have hcr u (_ : u ∈ Icc (0 : K) 1) : size (c u - c u) ≤ r := by
    rw [sub_self, size_zero]
    exact hr.le
  refine (SolveAPI.Gronwall.le_defect (M := E) (hf.toSolvesZ.mono seg) (hc.mono seg)
    ((on_tube h.lifts hc hcr).mono seg) (ha.lifts.mono seg)
    (fun u hu => ha.nonneg u (seg hu)) (h.expOK seg)
    (fun u hu => h.lip u (seg hu) _ (hi u (seg hu)).le _ (hcr u (seg hu))) ?_).trans
      (mul_le_mul_of_nonneg_left (ha.growth seg) he)
  rw [flowZ_self]
  exact fun u hu => hd u (seg hu)

/-! ## Lipschitz estimate on the background -/

variable {r : K}

variable [ArcTheory] [TransferTheory] [FilterTheory]

section
variable {U : Set K4}

theorem Breathes.lifts (h : Breathes g U) : LiftsOn g U := by
  obtain ⟨_, hl, _⟩ := h
  exact hl.mono fun x hx => ⟨_, hx, mem_disc_self⟩

theorem Breathes.atZ (h : Breathes g U) {x : K4} (hx : x ∈ U) :
    HolAt g x :=
  let ⟨e, _, hh⟩ := h
  ⟨e, hh x hx⟩

theorem Breathes.lifts_dif (h : Breathes g U) (v : K4) :
    LiftsOn (fun x => difZ g x v) U := by
  obtain ⟨e, hl, hh⟩ := h
  exact LiftsOn.difZ_family (f := fun _ => g)
    (hl.comp LiftsOn.id.snd (fun p hp => ⟨p.1, hp.1, hp.2⟩))
    hh .id (.const v)

theorem Breathes.lifts_grad (h : Breathes g U) : LiftsOn (gradG w g) U :=
  .pi fun _ => (LiftsOn.const _).smul (h.lifts_dif _)

theorem grad_hol {x : K4} (h : HolAt g x) : HolAt (gradG w g) x :=
  holAt_pi_iff.mpr fun i => (HolAt.const _).smul (h.holAt_difZ_const (Pi.single i 1))

end

theorem dif_axis {n : Type} [Fintype n] [DecidableEq n] {f : (n → K) → X} {x}
    (h : HolAt f x) (v : n → K) :
    difZ f x v = ∑ i, v i • difZ f x (Pi.single i 1) := by
  simp only [← h.difZ_dir_smul, ← h.difZ_dir_sum, ← Pi.single_smul, smul_eq_mul,
    mul_one, Finset.univ_sum_single]

private theorem lip_ball {f : K4 → X} {x y p : K4} {R c s : K} (hs : 0 < s)
    (hl : LiftsOn f {z | size (z-p) ≤ R})
    (hh : ∀ z, size (z-p) ≤ R →
      HolAt f z ∧ size (fun i => s • difZ f z (Pi.single i 1)) ≤ c)
    (hx : size (x-p) ≤ R) (hy : size (y-p) ≤ R) :
    size (f x - f y)*s ≤ 4*c*size (x-y) := by
  have hc := (size_nonneg _).trans (hh x hx).2
  have deriv (z : K4) (hz : size (z-p) ≤ R) (v : K4) (hv : size v ≤ 1) :
      ∃ d, HasDifZ f z v d ∧ size d ≤ 4*c/s := by
    obtain ⟨hf, hd⟩ := hh z hz
    refine ⟨_, hf.hasDifZ v, ?_⟩
    rw [le_div_iff₀ hs, mul_comm, ← size_pos_mul hs, dif_axis hf, Finset.smul_sum]
    refine size_sum_four fun i => ?_
    rw [smul_comm]
    exact (size_smul_bound (size_four_le.mp hv i) (size_four_le.mp hd i)).trans_eq (one_mul c)
  have line (t : K) (ht : t ∈ Icc (0 : K) 1) :
      size (y + t • (x-y) - p) ≤ R := by
    rw [show _ + _ - p = (1-t) • (y-p) + t • (x-p) by kmodule K]
    apply (size_add_le ..).trans
    have h1 := sub_nonneg.mpr ht.2
    rw [size_smul, size_smul, abs_of_nonneg ht.1, abs_of_nonneg h1]
    karith [ht.1 * hx, h1 * hy]
  have hxy : size (f x - f y) ≤ 4*c/s * size (x-y) :=
    size_sub_le_of_hasDifZ (div_nonneg (mul_nonneg (by karith) hc) hs.le) hl deriv line
  rwa [← le_div_iff₀ hs, mul_div_right_comm]

section
variable {A T : Type} [Reps A T] {S : Set A}

theorem lifts_bil {M : A → Mat4 K} {x y : A → K4}
    (hg : LiftsOn M S) (hx : LiftsOn x S) (hy : LiftsOn y S) :
    LiftsOn (fun a => bil (M a) (x a) (y a)) S := by
  unfold bil dotProduct
  exact LiftsOn.sum fun i _ => (hx.apply i).mul ((hg.mulVec hy).apply i)

theorem lifts_inv {n : Type} [Fintype n] [DecidableEq n] {f : A → Matrix n n K}
    (hf : LiftsOn f S) (hne : ∀ a ∈ S, (f a).det ≠ 0) :
    LiftsOn (fun a => (f a)⁻¹) S :=
  ⟨fun x => (hf.model x)⁻¹, fun _ ha _ hx => (hf.models ha hx).inv_mat (hne _ ha)⟩

theorem lifts_vel {z : A → Phase K} (hz : LiftsOn z S)
    (hg : LiftsOn (fun t => g (z t).1) S)
    (hne : ∀ t ∈ S, (g (z t).1).det ≠ 0) :
    LiftsOn (fun t => vel g (z t)) S := by
  exact ((lifts_inv hg hne).mulVec hz.snd).neg

end

theorem tank_lip {B : K} (h : Tank w B r L g c s)
    (ht : t ∈ Icc 0 1) {x y}
    (hx : size (x - (c t).1) ≤ r * w.x) (hy : size (y - (c t).1) ≤ r * w.x) :
    size (g x - g y) * w.x ≤ 4 * B * size (x-y) ∧
    size (gradG w g x - gradG w g y) * w.x ≤ 4 * L t * size (x-y) := by
  have m {x} (hx : size (x-(c t).1) ≤ r*w.x) : x ∈ tube w r c := ⟨t, ht, hx⟩
  constructor
  · refine lip_ball h.pos_x (h.breathes.lifts.mono (fun _ => m)) ?_ hx hy
    exact fun z hz => ⟨h.breathes.atZ (m hz), (h.bounds ht hz).grad⟩
  · refine lip_ball h.pos_x (h.breathes.lifts_grad.mono (fun _ => m)) ?_ hx hy
    exact fun z hz => ⟨grad_hol (h.breathes.atZ (m hz)), (h.bounds ht hz).hess⟩

theorem Tank.ham_lifts {B : K} (h : Tank w B r L g c s) :
    LiftsOn (ham g) {z | z.1 ∈ tube w r c} := by
  let D : Set (Phase K) := {z | z.1 ∈ tube w r c}
  have hv : LiftsOn (vel g) D := by
    refine lifts_vel .id (h.breathes.lifts.comp LiftsOn.id.fst (fun _ hz => hz)) ?_
    rintro z ⟨t, ht, hz⟩
    exact (h.bounds ht hz).det_ne
  unfold ham
  refine hv.pair (.pi fun i => ?_)
  have hd := (h.breathes.lifts_dif (Pi.single i 1)).comp
    (LiftsOn.id (U := D)).fst (fun _ hz => hz)
  exact (lifts_bil hd hv hv).neg.div (.const _) (fun _ _ => two_ne_zero)

/-! ## Geodesic stability -/

namespace Tank
variable (h : Tank w (K.real B) r L g c s)
include h

theorem allowance : Allowance B L :=
  ⟨h.lifts_major, fun _ ht => zero_le_one.trans (h.major ht), h.budget⟩

theorem read_lifts (o : Phase K) : LiftsOn (readPath w c o) (Icc 0 1) :=
  (h.lifts.sub (.const o)).linear w.unL

variable {b : K}

theorem soft (hb : 32*K.real B ≤ b) (hc : b^23 = K.real C) (hc0 : 0 ≤ C)
    (o : Phase K) :
    FlowSoftZ (odeField w g s o) (Icc 0 1)
      (fun t => {x | size (x-readPath w c o t) ≤ r}) (fun t => K.real C * L t) := by
  let D := fun t => {x | size (x-readPath w c o t) ≤ r}
  have close {t x} (hx : x ∈ D t) : size (w.un (w.re x+o-c t)) ≤ r := by
    rwa [size_readPath h.positive]
  have spotNear {t x} (hx : x ∈ D t) : size ((w.re x+o).1 - (c t).1) ≤ r*w.x :=
    (h.positive.un_sub_le.mp (close hx)).1
  have hl : LiftsOn (fun p : K × Phase K => w.re p.2 + o) (tubeZ (Icc 0 1) D) :=
    (LiftsOn.id.snd.linear h.positive.equiv.symm.toLinearMap).add (.const o)
  have ha := h.allowance.scale hc0
  refine FlowSoftZ.of_limited ?_ ?_ ha.lifts ha.nonneg (fun _ _ hs => ⟨_, ha.slice hs⟩)
  · have hl' := h.ham_lifts.comp hl (fun p hp => ⟨p.1, hp.1, spotNear hp.2⟩)
    exact ((LiftsOn.const s).smul hl').linear w.unL
  intro t ht x hx y hy
  obtain ⟨hg, hd⟩ := tank_lip h ht (spotNear hx) (spotNear hy)
  have est := h.rhs_lip hb ht (close hx) (close hy) hg hd
  rw [hc, add_sub_add_right_eq_sub, w.un_sub, h.positive.un_re, h.positive.un_re] at est
  exact est

theorem some_soft (o : Phase K) :
    ∃ l, FlowSoftZ (odeField w g s o) (Icc 0 1)
      (fun t => {x | size (x-readPath w c o t) ≤ r}) l := by
  let A := 32 * max B 1
  have hb : 32*K.real B ≤ K.real A := by
    simpa only [map_mul, map_ofNat] using K.real_strictMono.monotone
      (show 32*B ≤ A from mul_le_mul_of_nonneg_left (le_max_left ..) (by karith))
  have ha : 0 ≤ A := mul_nonneg (by karith) (le_max_of_le_right zero_le_one)
  exact ⟨_, h.soft hb (map_pow _ A 23).symm (pow_nonneg ha _) o⟩

theorem start (hb : 32*K.real B ≤ b) (hc : b^23 = K.real C) (hc0 : 0 ≤ C)
    {E k : K} (hd : ∀ t ∈ Icc (0 : K) 1, residual w g c z s t ≤ E)
    (hs : E * K.real (Real.exp (C*B)) ≤ k) (hk : k < r) :
    Success w g c z s k := by
  obtain ⟨hf, hi⟩ := tube_ivp (h.soft hb hc hc0 0).toFlowLipZ (h.read_lifts 0)
    h.pos_r (h.allowance.scale hc0)
    (fun t ht => (defect_readPath h.positive t).trans_le (hd t ht)) (hs.trans_lt hk)
  obtain ⟨hr, he⟩ := reaches_of_rescaled h.positive hf (flowZ_self ..)
  refine ⟨hr, fun t ht => ?_⟩
  have hh := (hi t ht).trans hs
  rw [readPath, sub_zero, ← he t ht, ← Scale.un_sub] at hh
  exact hh

theorem peer_cost {g' : Background K} {s' ε : K} (hp : Peer w g c z s g' s' ε)
    (hb : 32*K.real B ≤ b) (hc : b^23 = K.real C) (hc0 : 0 ≤ C)
    (small : 32*K.real B*ε ≤ 1) (ht : t ∈ Icc (0 : K) 1) :
    residual w g c z s t ≤ (1+K.real C)*ε := by
  let err := fun u => w.unL (s' • ham g' (c u) - s • ham g (c u))
  have he := (size_nonneg _).trans hp.init
  have hl := h.ham_lifts.comp h.lifts (fun u hu => ⟨u, hu, h.here_x u⟩)
  have herr : LiftsOn err (Icc 0 1) :=
    (hp.solves.lifts_rhs.sub ((LiftsOn.const s).smul hl)).linear w.unL
  have hbnd (u) (hu : u ∈ Icc (0 : K) 1) : size (err u) ≤ K.real C * ε := by
    rw [← hc]
    exact h.rhs_peer hb hp small hu
  have hi := size_integralZ_le (herr.mono (segment' ht)) (fun u hu => hbnd u (segment' ht hu))
  rw [boxZ_mass_k, sub_zero, abs_of_nonneg ht.1] at hi
  have hcost : size (∫ᶻ u in (0 : K)..t, err u) ≤ K.real C * ε :=
    hi.trans (mul_le_of_le_one_left (mul_nonneg (real_nonneg hc0) he) ht.2)
  have e0 : size (w.un (c 0-z)) ≤ ε := by
    rw [w.un_sub, size_sub_comm, ← w.un_sub]
    exact hp.init
  rw [residual, defectZ, show c t - z = (c 0-z) + (c t-c 0) by
      rw [add_comm, sub_add_sub_cancel],
    hp.solves.sub (segment ht), ← add_sub, ← integralZ_sub, w.un_add,
    ← Scale.unL_apply (z := integralZ ..), map_integralZ, add_mul, one_mul]
  exact (size_add_le ..).trans (add_le_add e0 hcost)

end Tank

private theorem Tank.paid {A D : ℝ} {ε : K} (h : Tank w (K.real B) r L g c s)
    (hb : 32*B ≤ A) (hc : A^23 = C) (hc0 : 0 ≤ C)
    (hk : 2*(1+C)*Real.exp (C*B) ≤ D)
    (he : 0 ≤ ε) (hs : K.real D * ε ≤ r)
    (hd : ∀ t ∈ Icc (0 : K) 1, residual w g c z s t ≤ (1+K.real C)*ε) :
    Success w g c z s (K.real D * ε / 2) := by
  apply h.start (b := K.real A) _ _ hc0 hd
  · have h' := K.real_strictMono.monotone hk
    rw [map_mul, map_mul, map_ofNat, map_add, map_one] at h'
    karith [h' * he]
  · karith [hs, h.pos_r]
  · simpa only [map_mul, map_ofNat] using K.real_strictMono.monotone hb
  · rw [← map_pow, hc]

omit [Zoom] in
private theorem stable {A D : ℝ} (hb : 32*B ≤ A) (hc : A^23 = C) (hc0 : 0 ≤ C)
    (hk : 2*(1+C)*Real.exp (C*B) ≤ D) (hn : 1 ≤ D) (ha : A ≤ D) :
    Stability B D where
  one_le := hn
  ivp h hd hs := by
    have he := (size_nonneg _).trans (hd 0 (left_mem_Icc.mpr zero_le_one))
    refine h.paid hb hc hc0 hk he hs (fun t ht => (hd t ht).trans ?_)
    karith [he * real_nonneg hc0]
  peer := by
    intro _ w g g' c L z r s s' ε h hp hs
    have he := (size_nonneg _).trans hp.init
    have hb' : 32*K.real B ≤ K.real A := by
      simpa only [map_mul, map_ofNat] using K.real_strictMono.monotone hb
    have small : 32*K.real B*ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hb'.trans (K.real_strictMono.monotone ha)) he).trans
        (hs.trans h.le_one)
    exact h.paid hb hc hc0 hk he hs (fun _ => h.peer_cost hp hb'
      (by rw [← map_pow, hc]) hc0 small)

omit [Zoom] in
theorem makeStability : StabilityAPI where
  stability B := by
    let A := max (32*B) 1
    have ha : 1 ≤ A := le_max_right ..
    exact ⟨_, stable (le_max_left ..) rfl
      (pow_nonneg (zero_le_one.trans ha) _) (le_max_left _ A)
      (ha.trans (le_max_right ..)) (le_max_right ..)⟩
  lip h _ ht _ _ hx hy := tank_lip h ht hx hy
  recenter h hs hb := h.shift (track_flow hs.reach).lifts
    (fun t ht => (hs.close t ht).trans hb)
  reachesZero := reaches_zero
  trackFlow h := track_flow h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod
