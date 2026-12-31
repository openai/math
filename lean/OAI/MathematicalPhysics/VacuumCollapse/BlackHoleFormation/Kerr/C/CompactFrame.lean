module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDiv
public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrWeylSpin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Frame calculus and curvature jet types

Minkowski algebra, torsion-free frames, Lorentz action on curvature jets,
principal jet conditions, slot operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open SmoothBranching
open scoped SmoothBranching.VRing
section
open scoped SmoothBranching.TensorLinear

/-!
## Frame conventions

Sign convention (-+++). Coordinate indices i, frame indices a. The coframe θ takes
a coordinate vector to its orthonormal-frame components with future-positive
time component. e=θ⁻¹. Γ is the Lorentz connection on internal components,
given as a 1-form in the coordinate basis.
-/

section

/-- Signature entries. -/
def esgn (a : Fin 4) : ℝ := if a = 0 then -1 else 1

def flat (v : V 4) : V 4 := fun a => esgn a * v a

/-- Future timelike. -/
def Timelike (v : V 4) : Prop := 0 < v 0 ∧ mdot v v < 0

/-- Future causal, includes zero. -/
def Causal (v : V 4) : Prop := 0 ≤ v 0 ∧ mdot v v ≤ 0

/-- Internal gradient from coordinate gradient. -/
def grad (e : Mat 4 4) (df : V 4) : V 4 := flat (eᵀ *ᵥ df)

/-- All-frame-index covariant derivative on a Lorentz representation,
pointwise in terms of coordinate derivatives. -/
def cov {E : Type} [AddCommGroup E] [Module ℝ E] (ρ : LorAlg → E → E)
    (e : Mat 4 4) (Γ : Frm LorAlg) (u : E) (du : Frm E) : Frm E :=
  fun a => ∑ i, e i a • (du i + ρ (Γ i) u)

def vol (θ : Mat 4 4) : ℝ := |θ.det|

/-! ## Basic frame algebra -/

lemma Timelike.causal {u : V 4} (h : Timelike u) : Causal u := ⟨h.1.le, h.2.le⟩

lemma e4_apply (a b : Fin 4) : e4 a b = if b = a then 1 else 0 :=
  Pi.single_apply ..

lemma esgn_mul_self (a : Fin 4) : esgn a * esgn a = 1 := by
  unfold esgn
  split <;> simp

lemma mdot_sum (v w : V 4) : mdot v w = ∑ a, esgn a * v a * w a := by vring

lemma mdot_flat (v w : V 4) : mdot v w = flat v ⬝ᵥ w :=
  mdot_sum v w

lemma mdot_e4 (a : Fin 4) (v : V 4) : mdot (e4 a) v = esgn a * v a := by
  simp [mdot_sum, e4_apply]

lemma mdot_act (A : LorAlg) (v w : V 4) : mdot (A.act v) w = - mdot v (A.act w) := by vring

lemma flat_flat (v : V 4) : flat (flat v) = v := by
  funext a
  simp [flat, ← mul_assoc, esgn_mul_self]

lemma mdot_grad (e : Mat 4 4) (df X : V 4) :
    mdot (grad e df) X = df ⬝ᵥ (e *ᵥ X) := by
  rw [mdot_flat, grad, flat_flat, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-! ## The future cone -/

lemma mdot_sp (u v : V 4) : mdot u v = sp u ⬝ᵥ sp v - u 0 * v 0 := by vring

variable {u v : V 4} {a : ℝ}

lemma causal_iff : Causal u ↔ rad (sp u) ≤ u 0 := by
  rw [Causal, mdot_sp, sub_nonpos, ← rad_sq, ← sq]
  have h := rad_nonneg (sp u)
  exact ⟨fun e => (sq_le_sq₀ h e.1).mp e.2, fun e => ⟨h.trans e, pow_le_pow_left₀ h e _⟩⟩

lemma timelike_iff : Timelike u ↔ rad (sp u) < u 0 := by
  rw [Timelike, mdot_sp, sub_neg, ← rad_sq, ← sq]
  have h := rad_nonneg (sp u)
  exact ⟨fun e => (sq_lt_sq₀ h e.1.le).mp e.2, fun e =>
    ⟨h.trans_lt e, (sq_lt_sq₀ h (h.trans e.le)).mpr e⟩⟩

lemma Causal.rad_le (hu : Causal u) : rad (sp u) ≤ u 0 := causal_iff.mp hu
lemma Timelike.rad_lt (hu : Timelike u) : rad (sp u) < u 0 := timelike_iff.mp hu

lemma Timelike.e4_zero : Timelike (e4 0) := by simp [timelike_iff, e4, sp_single_zero]

lemma Causal.add (hu : Causal u) (hv : Causal v) : Causal (u + v) := by
  rw [causal_iff, sp_add]
  exact (rad_add_le ..).trans (add_le_add hu.rad_le hv.rad_le)

lemma Causal.eq_zero (hu : Causal u) (ht : u 0 = 0) : u = 0 := by
  have e := rad_eq_zero.mp (le_antisymm (hu.rad_le.trans ht.le) (rad_nonneg _))
  rw [← tx_sp u, ht, e]
  simp

lemma Causal.smul (hu : Causal u) (ha : 0 ≤ a) : Causal (a • u) := by
  rw [causal_iff, sp_smul, rad_smul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hu.rad_le ha

lemma Timelike.smul (hu : Timelike u) (ha : 0 < a) : Timelike (a • u) := by
  rw [timelike_iff, sp_smul, rad_smul, abs_of_pos ha]
  exact mul_lt_mul_of_pos_left hu.rad_lt ha

lemma Timelike.mdot_causal (hu : Timelike u) (hv : Causal v) (hv₀ : v ≠ 0) :
    mdot u v < 0 := by
  rw [mdot_sp, sub_neg]
  refine lt_of_le_of_lt ((dotProduct_le ..).trans (mul_le_mul_of_nonneg_left hv.rad_le
    (rad_nonneg _))) (mul_lt_mul_of_pos_right hu.rad_lt ?_)
  exact hv.1.lt_of_ne (fun h => hv₀ (hv.eq_zero h.symm))

lemma Causal.of_mdot (hu : Timelike u) (hv : mdot v v ≤ 0) (h : mdot u v ≤ 0) : Causal v := by
  refine ⟨?_, hv⟩
  by_contra! hn
  have hc : Causal (-v) := ⟨(neg_pos.mpr hn).le,
    (show mdot (-v) (-v) = mdot v v by vring).le.trans hv⟩
  have nz : v ≠ 0 := by rintro rfl; exact lt_irrefl 0 hn
  have := hu.mdot_causal hc (neg_ne_zero.mpr nz)
  rw [show mdot u (-v) = - mdot u v by vring] at this
  exact h.not_gt (neg_lt_zero.mp this)

lemma Timelike.of_mdot (hu : Timelike u) (hv : mdot v v < 0) (h : mdot u v ≤ 0) : Timelike v := by
  have c := Causal.of_mdot hu hv.le h
  refine ⟨c.1.lt_of_ne fun he => ?_, hv⟩
  rw [c.eq_zero he.symm, mdot_sp] at hv
  simp at hv

end

/-!
## Volume divergence in frame variables

Pointwise algebra using first derivative data.
-/

/-- Connection matrix in the internal frame. γ_i^a_b = (Γ_i • basis_b)ᵃ -/
def lorMat (A : LorAlg) : Mat 4 4 := Matrix.of fun a b => (A.act (e4 b)) a

lemma lorMat_mulVec (A : LorAlg) (v : V 4) : lorMat A *ᵥ v = A.act v := by vring

lemma lorMat_skew (A : LorAlg) (a b : Fin 4) :
    esgn a * lorMat A a b = -(esgn b * lorMat A b a) := by
  rw [show esgn a * lorMat A a b = mdot (e4 a) (A.act (e4 b)) from (mdot_e4 a (A.act (e4 b))).symm,
      mdot_flip, mdot_act, mdot_e4]
  rfl

lemma lorMat_diag (A : LorAlg) (a : Fin 4) : lorMat A a a = 0 := by
  fin_cases a <;> vring

lemma lorMat_trace (A : LorAlg) : (lorMat A).trace = 0 :=
  Finset.sum_eq_zero fun i _ => lorMat_diag A i

/-- θ's covariant derivative in frame index only. -/
def frameD (θ : Mat 4 4) (Γ : Frm LorAlg) (dθ : Frm (Mat 4 4)) (i : Fin 4) :
    Mat 4 4 :=
  dθ i + lorMat (Γ i) * θ

/-- Torsion-free. -/
def TorsionFree (θ : Mat 4 4) (Γ : Frm LorAlg) (dθ : Frm (Mat 4 4)) : Prop :=
  ∀ (i j a : Fin 4), frameD θ Γ dθ i a j = frameD θ Γ dθ j a i

lemma torsionFree_iff (θ : Mat 4 4) (Γ : Frm LorAlg) (dθ : Frm (Mat 4 4)) :
    TorsionFree θ Γ dθ ↔ ∀ i j, (dθ i).col j + (Γ i).act (θ.col j) =
      (dθ j).col i + (Γ j).act (θ.col i) := by
  unfold TorsionFree frameD
  simp_rw [← lorMat_mulVec]
  simp_rw [funext_iff]
  rfl

lemma framed_piola (θ e : Mat 4 4) (Γ : Frm LorAlg)
    (dθ de : Frm (Mat 4 4)) (tor : TorsionFree θ Γ dθ)
    (hi : θ * e = 1) (hd : ∀ i, de i = -(e * dθ i * e)) (a : Fin 4) :
    (∑ i, ((e * dθ i).trace * e i a + de i i a)) =
      ∑ i, (e * lorMat (Γ i)) i a := by
  have hd' (i) : dθ i = frameD θ Γ dθ i - lorMat (Γ i) * θ := by
    rw [frameD, add_sub_cancel_right]
  unfold TorsionFree at tor
  have tr (i) : ∑ b, lorMat (Γ i) b b = 0 := lorMat_trace (Γ i)
  change (∑ i, ((∑ j, (e * dθ i) j j) * e i a + de i i a)) = _
  tensor_linear [hi, hd, tor, hd', tr]

lemma divergence_piola (θ e : Mat 4 4) (Γ : Frm LorAlg)
    (dθ de : Frm (Mat 4 4)) (tor : TorsionFree θ Γ dθ)
    (hi : θ * e = 1) (hd : ∀ i, de i = -(e * dθ i * e))
    (β : V 4) (dβ : Frm (V 4)) :
    (∑ i, ((e * dθ i).trace * (e *ᵥ flat β) i +
      ((de i *ᵥ flat β) i + (e *ᵥ flat (dβ i)) i))) =
      ∑ i, (e *ᵥ flat (dβ i - (lorMat (Γ i))ᵀ *ᵥ β)) i := by
  have sk (i a b : Fin 4) :
      lorMat (Γ i) a b * esgn b = -(lorMat (Γ i) b a * esgn a) := by
    rw [← one_mul (lorMat (Γ i) a b), ← esgn_mul_self a, mul_assoc _ (esgn a), lorMat_skew]
    tensor_linear [esgn_mul_self b]
  tensor_linear unfolding [flat] [framed_piola θ e Γ dθ de tor hi hd, sk]

/-!
## Frame fields on a zone

Validity separate so that cross-solution or moving-background expressions can
reuse these data and operations; validity needs all indices, all points in zone.
-/

structure FrameFields (z : Zone) where
  θ : Jet z (Mat 4 4)
  e : Jet z (Mat 4 4)
  Γ : Jet z (Frm LorAlg)
  dens : Jet z ℝ

structure FrameFields.Valid {z : Zone} (c : FrameFields z) : Prop where
  inv : ∀ [UIdx] (x : z.Loc), c.θ x * c.e x = 1
  torsion : ∀ [UIdx] (x : z.Loc), TorsionFree (c.θ x) (c.Γ x) (fun i => Jet.P i c.θ x)
  dens : ∀ [UIdx] (x : z.Loc), c.dens x = vol (c.θ x)

/-! ## Frame field operations -/

section
open scoped SmoothBranching.PolyFamily
section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def toCL (f : E → F) (h : IsLinearMap ℝ f) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap ⟨⟨f, h.map_add⟩, h.map_smul⟩

def toCB [FiniteDimensional ℝ F] (f : E → F → G) (h : IsBilinearMap ℝ f) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ f h.add_left h.smul_left h.add_right h.smul_right))

end

def lor : LorAlg →L[ℝ] V 4 →L[ℝ] V 4 :=
  toCB LorAlg.act (by poly_fam)

def mvL : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  toCB (fun m v => m *ᵥ v) (by poly_fam)

def gradL : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  toCB grad (by poly_fam)

def mdotL : V 4 →L[ℝ] V 4 →L[ℝ] ℝ :=
  toCB mdot (by poly_fam)

def flatL : V 4 →L[ℝ] V 4 :=
  toCL flat (by poly_fam)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Evaluate components of a one-form on a vector. -/
def evalFrm : V 4 →L[ℝ] Frm E →L[ℝ] E :=
  toCB (fun v w => ∑ a, v a • w a) (by poly_fam)

/-- Change components of a one-form via a matrix. -/
def changeFrm : Mat 4 4 →L[ℝ] Frm E →L[ℝ] Frm E :=
  toCB (fun m w a => ∑ i, m i a • w i) (by poly_fam)

/-- Apply a Lorentz algebra action to each component of a one-form. -/
def actFrm (ρ : LorAlg →L[ℝ] E →L[ℝ] E) : Frm LorAlg →L[ℝ] E →L[ℝ] Frm E :=
  toCB (fun Γ v i => ρ (Γ i) v) (by
    constructor <;> intros <;> funext i <;>
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul,
        add_apply, smul_apply])

lemma mvL_apply (m) (v) : mvL m v = m *ᵥ v := rfl
lemma mdotL_apply (u v) : mdotL u v = mdot u v := rfl

lemma evalFrm_apply (v) (w : Frm E) : evalFrm v w = ∑ a, v a • w a := rfl

lemma changeFrm_apply (m) (w : Frm E) (a) :
    changeFrm m w a = ∑ i, m i a • w i := rfl

lemma actFrm_apply (ρ) (Γ) (v : E) (i) :
    actFrm ρ Γ v i = ρ (Γ i) v := rfl

namespace FrameFields

variable {z : Zone} (c : FrameFields z)

/-- Coordinate vector to frame components. -/
def lift (X : Jet z (V 4)) : Jet z (V 4) :=
  ((Jet.const z mvL).ap c.θ).ap X

/-- Frame components to coordinate vector. -/
def lower (u : Jet z (V 4)) : Jet z (V 4) :=
  ((Jet.const z mvL).ap c.e).ap u

/-- Gradient (frame components). -/
def grad (f : Jet z ℝ) : Jet z (V 4) :=
  ((Jet.const z gradL).ap c.e).ap (Jet.pi (fun i => Jet.P i f))

/-- Covariant derivative (frame components including derivative index). -/
def cov (ρ : LorAlg →L[ℝ] E →L[ℝ] E) (u : Jet z E) : Jet z (Frm E) :=
  ((Jet.const z (changeFrm (E := E))).ap c.e).ap
    (Jet.pi (fun i => Jet.P i u) + ((Jet.const z (actFrm ρ)).ap c.Γ).ap u)

variable [UIdx] (x : z.Loc)

lemma run_lift (X) : c.lift X x = c.θ x *ᵥ X x := rfl
lemma run_lower (u) : c.lower u x = c.e x *ᵥ u x := rfl

lemma run_grad (f) : c.grad f x = C.grad (c.e x) (fun i => Jet.P i f x) := rfl

lemma run_cov (ρ) (u : Jet z E) :
    c.cov ρ u x = C.cov (fun Γ v => ρ Γ v) (c.e x) (c.Γ x) (u x)
      (fun i => Jet.P i u x) := rfl

lemma run_cov_apply (ρ) (u : Jet z E) (a : Fin 4) :
    c.cov ρ u x a = ∑ i, c.e x i a • (Jet.P i u x + ρ (c.Γ x i) (u x)) := rfl

end FrameFields

/-! ## Splitting endomorphisms in frame components -/

/-- One-form v ↦ g(x,v)u. -/
def rankOne : V 4 →L[ℝ] E →L[ℝ] Frm E :=
  toCB (fun x u a => mdot x (e4 a) • u) (by poly_fam)

lemma rankOne_apply (x) (u : E) (a) :
    rankOne x u a = mdot x (e4 a) • u := rfl

lemma evalFrm_e4 (a : Fin 4) (w : Frm E) : evalFrm (e4 a) w = w a := by
  simp [evalFrm_apply, e4_apply]

lemma evalFrm_e4_field (x : V 4) : evalFrm x e4 = x :=
  sum_e4 x

lemma evalFrm_rankOne (v x : V 4) (u : E) :
    evalFrm v (rankOne x u) = mdot x v • u := by
  simp_rw [evalFrm_apply, rankOne_apply, smul_smul, ← Finset.sum_smul]
  congr 1
  vring

/-- Inclusion of the Lie algebra into frame endomorphisms (e4-indexed). -/
def actBasis : LorAlg →L[ℝ] Frm (V 4) :=
  toCL (fun A a => A.act (e4 a)) (by poly_fam)

/-- Skew part. -/
def skewPart : Frm (V 4) →L[ℝ] LorAlg :=
  toCL (fun D => (1/2 : ℝ) • ∑ a, esgn a • skew (D a) (e4 a)) (by poly_fam)

/-- Symmetric part. -/
def symPart : Frm (V 4) →L[ℝ] Frm (V 4) :=
  ContinuousLinearMap.id ℝ _ - actBasis.comp skewPart

lemma symPart_eq (D) : symPart D = D - actBasis (skewPart D) := rfl

lemma actBasis_skewPart_add (D) : actBasis (skewPart D) + symPart D = D := by
  rw [symPart_eq, add_sub_cancel]

lemma skewPart_actBasis (A) : skewPart (actBasis A) = A := by vring

lemma symPart_actBasis (A) : symPart (actBasis A) = 0 := by
  rw [symPart_eq, skewPart_actBasis, sub_self]

lemma symPart_polar (D x y) :
    mdot x (evalFrm y (symPart D)) =
      (mdot x (evalFrm y D) + mdot y (evalFrm x D)) / 2 := by vring

lemma eq_of_mdot {x y : V 4} (h : ∀ v, mdot v x = mdot v y) : x = y := by
  funext a
  have e := h (e4 a)
  rw [mdot_e4, mdot_e4] at e
  replace e := congrArg (esgn a * ·) e
  simpa only [← mul_assoc, esgn_mul_self, one_mul] using e

lemma symPart_eq_zero {D} (h : ∀ x, mdot x (evalFrm x D) = 0) :
    symPart D = 0 := by
  have polar (x y) : mdot x (evalFrm y (symPart D)) = 0 := by
    rw [symPart_polar]
    have h' (z) : mdotL z (evalFrm z D) = 0 := h z
    have hh := h' (x+y)
    rw [map_add, add_apply, map_add, add_apply, map_add, map_add, h', h',
      zero_add, add_zero] at hh
    rw [mdotL_apply, mdotL_apply] at hh
    rw [hh, zero_div]
  funext a
  apply eq_of_mdot
  intro v
  rw [← evalFrm_e4 a (symPart D), polar]
  exact (map_zero (mdotL v)).symm

lemma symPart_ext {D D'} (h : ∀ x, mdot x (evalFrm x D) = mdot x (evalFrm x D')) :
    symPart D = symPart D' := by
  rw [← sub_eq_zero, ← map_sub]
  apply symPart_eq_zero
  intro x
  change mdotL x _ = _
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr (h x)

lemma rankOne_switch (x y : V 4) :
    rankOne x y - rankOne y x = actBasis (skew y x) := by vring

lemma symPart_rankOne_comm (x y : V 4) :
    symPart (rankOne x y) = symPart (rankOne y x) := by
  rw [← sub_eq_zero, ← map_sub, rankOne_switch, symPart_actBasis]

/-!
## Torsion identities for lifted vectors

These pointwise formulas transport Lie brackets and deformation tensors to
the orthonormal frame approach.
-/

lemma evalFrm_change (m) (v) (w : Frm E) :
    evalFrm v (changeFrm m w) = evalFrm (m *ᵥ v) w := by
  simp only [evalFrm_apply, changeFrm_apply, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma evalFrm_clm (v) (f : V 4 →L[ℝ] E) :
    evalFrm v (fun i => f (e4 i)) = f v := by
  simp only [evalFrm_apply, ← map_smul, ← map_sum, sum_e4]

lemma evalFrm_act (ρ : LorAlg →L[ℝ] E →L[ℝ] E) (v Γ u) :
    evalFrm v (actFrm ρ Γ u) = ρ (evalFrm v Γ) u := by
  simp only [evalFrm_apply, actFrm_apply, map_sum, sum_apply, map_smul, smul_apply]

lemma evalFrm_cov (ρ : LorAlg →L[ℝ] E →L[ℝ] E) (e Γ u du v) :
    evalFrm v (cov (fun A => ρ A) e Γ u du) =
      evalFrm (e *ᵥ v) du + ρ (evalFrm (e *ᵥ v) Γ) u := by
  change evalFrm v (changeFrm e (du + actFrm ρ Γ u)) = _
  rw [evalFrm_change, map_add, evalFrm_act]

variable {θ e : Mat 4 4} {dθ : Frm (Mat 4 4)} {Γ : Frm LorAlg}

private lemma evalFrm_lor (X) (Γ : Frm LorAlg) (v) :
    (evalFrm X Γ).act v = ∑ i, X i • (lorMat (Γ i) *ᵥ v) := by
  change lor (evalFrm X Γ) v = _
  simp only [evalFrm_apply, map_sum, map_smul, sum_apply, smul_apply, lorMat_mulVec]
  rfl

lemma TorsionFree.swap (h : TorsionFree θ Γ dθ) (X Y) :
    evalFrm X dθ *ᵥ Y + (evalFrm X Γ).act (θ *ᵥ Y) =
    evalFrm Y dθ *ᵥ X + (evalFrm Y Γ).act (θ *ᵥ X) := by
  rw [evalFrm_lor, evalFrm_lor, evalFrm_apply, evalFrm_apply]
  unfold TorsionFree frameD at h
  tensor_linear [h]

/-- Derivative data for the frame components of X. -/
structure LiftData (θ : Mat 4 4) (dθ : Frm (Mat 4 4)) (X : V 4) (dX : Frm (V 4))
    (x : V 4) (dx : Frm (V 4)) : Prop where
  val : x = θ *ᵥ X
  partials (i) : dx i = dθ i *ᵥ X + θ *ᵥ dX i

namespace LiftData

variable {X Y x y : V 4} {dX dY dx dy : Frm (V 4)}
  (hx : LiftData θ dθ X dX x dx) (hy : LiftData θ dθ Y dY y dy)
  (hi : θ * e = 1) (ht : TorsionFree θ Γ dθ)

include hx hi

lemma eval (Y) :
    evalFrm (θ *ᵥ Y) (cov LorAlg.act e Γ x dx) =
      (evalFrm Y dθ *ᵥ X + (evalFrm Y Γ).act (θ *ᵥ X)) +
      θ *ᵥ evalFrm Y dX := by
  have d : evalFrm Y dx = evalFrm Y dθ *ᵥ X + θ *ᵥ evalFrm Y dX := by
    rw [evalFrm_apply, evalFrm_apply, evalFrm_apply]
    tensor_linear [hx.partials]
  change evalFrm (θ *ᵥ Y) (cov (fun A => lor A) e Γ x dx) = _
  rw [evalFrm_cov, hx.val, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hi, Matrix.one_mulVec,
    d, add_right_comm]
  rfl

include ht

include hy in
lemma bracket :
    evalFrm x (cov LorAlg.act e Γ y dy) - evalFrm y (cov LorAlg.act e Γ x dx) =
      θ *ᵥ (evalFrm X dY - evalFrm Y dX) := by
  nth_rw 1 [hx.val]
  rw [hy.eval hi, hy.val, hx.eval hi, ht.swap X Y, add_sub_add_left_eq_sub,
    Matrix.mulVec_sub]

lemma deform (Y) :
    mdot (θ *ᵥ Y) (evalFrm (θ *ᵥ Y) (cov LorAlg.act e Γ x dx)) =
    mdot (θ *ᵥ Y) (evalFrm X dθ *ᵥ Y + θ *ᵥ evalFrm Y dX) := by
  have z (A : LorAlg) (v) : mdotL v (A.act v) = 0 := by
    rw [mdotL_apply]
    exact eq_zero_of_neg_eq ((mdot_act A v v).symm.trans (mdot_flip _ _))
  rw [hx.eval hi, ht.swap Y X, ← mdotL_apply, map_add, map_add, z, add_zero,
    ← map_add, mdotL_apply]

end LiftData
end

/-! ## Covariant derivative formulas for frame fields -/

variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma evalFrm_parts (f : Jet z E) [UIdx] (x : z.Loc) (v) :
    evalFrm v (f.parts x) = f.jac x v :=
  evalFrm_clm v (f.jac x)

lemma evalFrm_parts_D (X : Jet z (V 4)) (f : Jet z E) [UIdx] (x : z.Loc) :
    evalFrm (X x) (f.parts x) = Jet.D X f x :=
  evalFrm_parts f x (X x)

namespace FrameFields

lemma eval_cov (c : FrameFields z) (ρ) (f : Jet z E) [UIdx] (x : z.Loc) (v) :
    evalFrm v (c.cov ρ f x) = f.jac x (c.e x *ᵥ v) +
      ρ (evalFrm (c.e x *ᵥ v) (c.Γ x)) (f x) := by
  rw [run_cov, evalFrm_cov, ← evalFrm_parts]
  rfl

namespace Valid

variable {c : FrameFields z} (h : c.Valid)
include h

lemma lift_lower (X : Jet z (V 4)) : c.lift (c.lower X) = X := by
  refine Jet.ext fun x => ?_
  rw [run_lift, run_lower, Matrix.mulVec_mulVec, h.inv, Matrix.one_mulVec]

lemma lower_lift (X : Jet z (V 4)) : c.lower (c.lift X) = X := by
  refine Jet.ext fun x => ?_
  rw [run_lower, run_lift, Matrix.mulVec_mulVec, mul_eq_one_comm.mp (h.inv x),
    Matrix.one_mulVec]

lemma lower_data (X : Jet z (V 4)) [UIdx] (x : z.Loc) :
    LiftData (c.θ x) (c.θ.parts x) (c.lower X x) ((c.lower X).parts x) (X x) (X.parts x) := by
  let Z := c.lower X
  have e : X = Jet.bilin mvL c.θ Z := (h.lift_lower X).symm
  change LiftData _ _ (Z x) (Z.parts x) _ _
  rw [e]
  constructor
  · rfl
  · intro i
    rw [Jet.run_parts, Jet.P, Jet.D_bilin]
    rfl

lemma bracket (X Y : Jet z (V 4)) [UIdx] (x : z.Loc) :
    evalFrm (X x) (c.cov lor Y x) - evalFrm (Y x) (c.cov lor X x) =
      c.θ x *ᵥ (Jet.D (c.lower X) (c.lower Y) x - Jet.D (c.lower Y) (c.lower X) x) := by
  rw [← evalFrm_parts_D, ← evalFrm_parts_D]
  exact (h.lower_data X x).bracket (h.lower_data Y x) (h.inv x) (h.torsion x)

end Valid
end FrameFields
end

/-!
## Tower of frame component arrays

`Tensor n`: a spin-2 curvature value with `n` covariant derivative indices (outermost
first). Defined recursively. `Tensor (n+1)` is definitionally `Fin 4 → Tensor n`.
-/

section
namespace Tower

-- Packaging instances ensures they unfold in lockstep with the space.

structure Space where
  carrier : Type
  [add : NormedAddCommGroup carrier]
  [mod : NormedSpace ℝ carrier]
  [fd : FiniteDimensional ℝ carrier]

attribute [local instance] Space.add Space.mod Space.fd

def step (s : Space) : Space where
  carrier := Fin 4 → s.carrier

def space : ℕ → Space :=
  Nat.rec { carrier := Spin } fun _ => step

end Tower

/-- Frame indices of curvature derivatives, outermost first. -/
def Tensor (n : ℕ) := (Tower.space n).carrier

instance (n : ℕ) : NormedAddCommGroup (Tensor n) := (Tower.space n).add
instance (n : ℕ) : NormedSpace ℝ (Tensor n) := (Tower.space n).mod
instance (n : ℕ) : FiniteDimensional ℝ (Tensor n) := (Tower.space n).fd

variable {n : ℕ}

/-- Extract a row. Prefer to use this rather than apply a tensor to an index as if
a function; unfolding to a raw function type exposes awkward nested recursor terms. -/
def row (a : Fin 4) : Tensor (n+1) →L[ℝ] Tensor n :=
  ContinuousLinearMap.proj (φ := fun _ => Tensor n) a

def pack : (Fin 4 → Tensor n) →L[ℝ] Tensor (n+1) :=
  ContinuousLinearMap.id ℝ _

def spin : Tensor 0 →L[ℝ] Spin :=
  ContinuousLinearMap.id ℝ _

def ofSpin : Spin →L[ℝ] Tensor 0 :=
  ContinuousLinearMap.id ℝ _

@[simp] theorem row_pack (a : Fin 4) (t : Fin 4 → Tensor n) :
    row a (pack t) = t a := rfl

theorem row_ext {s t : Tensor (n+1)} (h : ∀ a, row a s = row a t) : s = t :=
  congrArg pack (funext h)

@[simp] theorem spin_ofSpin (w : Spin) : spin (ofSpin w) = w := rfl
@[simp] theorem ofSpin_spin (t : Tensor 0) : ofSpin (spin t) = t := rfl

theorem spin_injective : Function.Injective spin := fun _ _ h => h

def evalSlot : V 4 →L[ℝ] Tensor (n+1) →L[ℝ] Tensor n :=
  evalFrm (E := Tensor n)

lemma evalSlot_apply (v : V 4) (t : Tensor (n+1)) :
    evalSlot v t = ∑ a, v a • row a t := rfl

lemma evalSlot_single (a : Fin 4) (t : Tensor (n+1)) :
    evalSlot (Pi.single a 1) t = row a t :=
  evalFrm_e4 a (fun b => row b t)

/-!
## Lorentz action and Bianchi symbol spaces on the curvature tower

The principal symbol condition is defined recursively; symmetry of the outer
slots plus the lower symbol condition in each row. Vanishing traces (required
to use the superenergy current) follow inductively from this definition.
-/

/-- The infinitesimal Lorentz action at next order: act on the tensor row and on
the extra covector index. -/
def stepAction (r : LorAlg →L[ℝ] Tensor n →L[ℝ] Tensor n) :
    LorAlg →L[ℝ] Tensor (n+1) →L[ℝ] Tensor (n+1) :=
  toCB (fun m t => pack fun a => r m (row a t) - evalSlot (lor m (e4 a)) t)
    (by
      constructor <;> intros <;> apply row_ext <;> intro
      all_goals simp only [row_pack, map_add, map_smul, smul_sub,
        add_apply, smul_apply]
      all_goals abel)

def action : ∀ n, LorAlg →L[ℝ] Tensor n →L[ℝ] Tensor n :=
  Nat.rec (toCB Spin.act Spin.bilin_act) fun _ => stepAction

lemma spin_action (m : LorAlg) (t : Tensor 0) :
    spin (action 0 m t) = Spin.act m (spin t) := rfl

lemma row_action (m : LorAlg) (t : Tensor (n+1)) (a : Fin 4) :
    row a (action (n+1) m t) = action n m (row a t) - evalSlot (lor m (e4 a)) t := rfl

lemma evalSlot_e4 (t : Tensor (n+1)) (a : Fin 4) :
    evalSlot (e4 a) t = row a t :=
  evalSlot_single ..

lemma evalSlot_action (m : LorAlg) (t : Tensor (n+1)) (v : V 4) :
    evalSlot v (action (n+1) m t) =
      action n m (evalSlot v t) - evalSlot (lor m v) t := by
  rw [← sum_e4 v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, evalSlot_e4, row_action,
    smul_sub, Finset.sum_sub_distrib]

def swap (t : Tensor (n+2)) : Prop :=
  ∀ a b : Fin 4, row a (row b t) = row b (row a t)

def stepGood (s : Submodule ℝ (Tensor (n+1))) :
    Submodule ℝ (Tensor (n+2)) where
  carrier := {t | (∀ a, row a t ∈ s) ∧ swap t}
  zero_mem' := by simp [swap]
  add_mem' hx hy := by
    constructor
    · intro a
      rw [map_add]
      exact s.add_mem (hx.1 a) (hy.1 a)
    · intro a b
      simp only [map_add]
      rw [hx.2 a b, hy.2 a b]
  smul_mem' c _ hx := by
    constructor
    · intro a
      rw [map_smul]
      exact s.smul_mem _ (hx.1 a)
    · intro a b
      simp only [map_smul]
      rw [hx.2 a b]

def good : ∀ n, Submodule ℝ (Tensor (n+1)) :=
  Nat.rec Spin.good fun _ => stepGood

lemma good_zero_iff (t : Tensor 1) :
    t ∈ good 0 ↔ (fun a => spin (row a t)) ∈ Spin.good := Iff.rfl

lemma good_succ_iff (t : Tensor (n+2)) :
    t ∈ good (n+1) ↔ (∀ a, row a t ∈ good n) ∧ swap t := Iff.rfl

lemma good_swap {t : Tensor (n+2)} (ht : t ∈ good (n+1)) (a b : Fin 4) :
    row a (row b t) = row b (row a t) :=
  ((good_succ_iff t).mp ht).2 a b

lemma good_row {t : Tensor (n+2)} (ht : t ∈ good (n+1)) (a : Fin 4) :
    row a t ∈ good n :=
  ((good_succ_iff t).mp ht).1 a

lemma good_slot {t : Tensor (n+2)} (ht : t ∈ good (n+1)) (v : V 4) :
    evalSlot v t ∈ good n := by
  rw [evalSlot_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (good_row ht _)

lemma row_slot {t : Tensor (n+2)} (ht : swap t) (a : Fin 4) (v : V 4) :
    row a (evalSlot v t) = evalSlot v (row a t) := by
  simp only [evalSlot_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun b _ => congrArg _ (ht a b)

lemma swap_action (m : LorAlg) {t : Tensor (n+2)} (ht : swap t) :
    swap (action _ m t) := by
  intro a b
  simp only [row_action, map_sub, row_slot ht]
  rw [ht a b]
  abel

theorem action_good (m : LorAlg)
    {t : Tensor (n+1)} (ht : t ∈ good n) :
    action _ m t ∈ good n := by
  induction n with
  | zero =>
    rw [good_zero_iff]
    simp only [row_action, evalSlot_apply, map_sub, map_sum, map_smul, spin_action]
    exact Spin.act_good _ _ ((good_zero_iff _).mp ht)
  | succ n ih =>
    rw [good_succ_iff]
    refine ⟨fun a => ?_, swap_action _ (good_swap ht)⟩
    rw [row_action]
    exact Submodule.sub_mem _ (ih (good_row ht a)) (good_slot ht _)

lemma lor_br (m p : LorAlg) (v : V 4) :
    lor (m.br p) v = lor m (lor p v) - lor p (lor m v) := by
  change (m.br p).act v = m.act (p.act v) - p.act (m.act v)
  vring

theorem action_br (m p : LorAlg) (t : Tensor n) :
    action _ (m.br p) t = action _ m (action _ p t) - action _ p (action _ m t) := by
  induction n with
  | zero =>
    apply spin_injective
    simp only [map_sub, spin_action, Spin.act_br]
  | succ n ih =>
    refine row_ext fun a => ?_
    simp only [map_sub, row_action, evalSlot_action, ih, lor_br, sub_apply]
    abel

private lemma row_cycle {t : Tensor (n+3)} (ht : t ∈ good (n+2)) (a b : Fin 4) :
    row b (row a (row a t)) = row a (row a (row b t)) := by
  rw [good_swap (good_row ht a) b a, good_swap ht b a]

theorem good_trace {t : Tensor (n+2)} (ht : t ∈ good (n+1)) :
    -row 0 (row 0 t) + row 1 (row 1 t) + row 2 (row 2 t) + row 3 (row 3 t) = 0 := by
  induction n with
  | zero =>
    apply spin_injective
    simp only [map_add, map_neg, map_zero]
    exact Spin.trace (fun a b => spin (row b (row a t)))
      (fun a => (good_zero_iff _).mp (good_row ht a))
      (fun a b => congrArg spin (good_swap ht b a))
  | succ n ih =>
    refine row_ext fun b => ?_
    rw [map_add, map_add, map_add, map_neg, map_zero]
    rw [row_cycle ht 0 b, row_cycle ht 1 b, row_cycle ht 2 b, row_cycle ht 3 b]
    exact ih (good_row ht b)

end

/-! ## A projection along the Bianchi symbol space -/

/-- An arbitrary projection with kernel `good n`. No equivariance required. -/
def badProj (n : ℕ) : Tensor (n+1) →L[ℝ] Tensor (n+1) :=
  LinearMap.toContinuousLinearMap
    (Submodule.projection _ _ (good n).exists_isCompl.choose_spec.symm)

lemma sub_badProj_mem {n : ℕ} (t : Tensor (n+1)) :
    t - badProj n t ∈ good n :=
  Submodule.sub_projection_mem (good n).exists_isCompl.choose_spec.symm t

lemma badProj_eq_zero_iff {n : ℕ} {t : Tensor (n+1)} :
    badProj n t = 0 ↔ t ∈ good n :=
  Submodule.projection_apply_eq_zero_iff (good n).exists_isCompl.choose_spec.symm

/-! ## Algebraic operators in the coordinate derivative recurrence -/

def pullJet (j : ℕ) : Mat 4 4 →L[ℝ] Tensor (j+1) →L[ℝ] Frm (Tensor j) :=
  changeFrm (E := Tensor j)

def connJet (j : ℕ) : Frm LorAlg →L[ℝ] Tensor j →L[ℝ] Frm (Tensor j) :=
  actFrm (action j)

def pushJet (j : ℕ) : Mat 4 4 →L[ℝ] Frm (Tensor j) →L[ℝ] Tensor (j+1) :=
  changeFrm (E := Tensor j)

variable {j : ℕ} {θ e : Mat 4 4}

lemma pullJet_apply (θ : Mat 4 4) (t : Tensor (j+1)) (i : Fin 4) :
    pullJet j θ t i = evalSlot (θ.col i) t := (evalSlot_apply (θ.col i) t).symm

lemma row_pushJet (e : Mat 4 4) (p : Frm (Tensor j)) (a : Fin 4) :
    row a (pushJet j e p) = ∑ i, e i a • p i := rfl

private lemma col_col {E : Type} [AddCommGroup E] [Module ℝ E]
    (h : θ * e = 1) (p : Fin 4 → E) (a : Fin 4) :
    (∑ i, e i a • ∑ b, θ b i • p b) = p a := by
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← smul_assoc, smul_eq_mul, mul_comm (e _ a), ← Finset.sum_smul, ← Matrix.mul_apply]
  rw [h]
  simp [Matrix.one_apply]

lemma push_pullJet (h : θ * e = 1) (t : Tensor (j+1)) :
    pushJet j e (pullJet j θ t) = t := by
  refine row_ext fun a => ?_
  simp only [row_pushJet, pullJet_apply, evalSlot_apply]
  exact col_col h (fun b => row b t) a

lemma pull_pushJet (h : θ * e = 1) (p : Frm (Tensor j)) :
    pullJet j θ (pushJet j e p) = p := by
  funext i
  simp only [pullJet_apply, evalSlot_apply, row_pushJet]
  exact col_col (mul_eq_one_comm.mp h) p i

def pullAt (j : ℕ) (i : Fin 4) : Mat 4 4 →L[ℝ] Tensor (j+1) →L[ℝ] Tensor j :=
  (ContinuousLinearMap.compL ℝ _ _ _ (row (n := j) i)).comp (pullJet j)

def connAt (j : ℕ) (i : Fin 4) : Frm LorAlg →L[ℝ] Tensor j →L[ℝ] Tensor j :=
  (ContinuousLinearMap.compL ℝ _ _ _ (row (n := j) i)).comp (connJet j)

lemma pullAt_apply (i : Fin 4) (θ : Mat 4 4) (t : Tensor (j+1)) :
    pullAt j i θ t = evalSlot (θ.col i) t :=
  pullJet_apply θ t i

lemma connAt_apply (i : Fin 4) (Γ : Frm LorAlg) (t : Tensor j) :
    connAt j i Γ t = action j (Γ i) t := rfl

/-- Covariant derivative, including the extra index as an outer tensor slot. -/
def FrameFields.covJet {z : Zone} (fr : FrameFields z) (u : Jet z (Tensor j)) :
    Jet z (Tensor (j+1)) :=
  fr.cov (E := Tensor j) (action j) u

def prepend (j : ℕ) : V 4 →L[ℝ] Tensor j →L[ℝ] Tensor (j+1) :=
  toCB (fun α u => pack fun a => α a • u) (by
    constructor <;> intros <;> apply row_ext <;> intro
    all_goals simp only [map_add, map_smul, row_pack, Pi.add_apply, Pi.smul_apply, add_smul,
      smul_add, smul_assoc]
    exact smul_comm ..)

lemma row_prepend (α : V 4) (u : Tensor j) (a : Fin 4) :
    row a (prepend j α u) = α a • u := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
