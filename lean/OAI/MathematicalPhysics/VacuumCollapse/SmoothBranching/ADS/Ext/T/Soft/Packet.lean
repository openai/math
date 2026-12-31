module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.SoftSize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Log
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchLuma
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The packets and their gravitational signature

ADS `ttorus`, “The sign of the logarithmic source”, “The transverse
connection”, “The scalar equation”, and spin computation.

The soft solve (global or on a private disk) takes one packet at each
center. We think of the packet as the effective energy tensor of the
two beams there. It is a normalized source, in covariant components.
Unlike the general density conversion, we convert here using just the
chart metric at the origin; the difference won't affect these estimates.

`Signature` is the sharp output on a ring needed e.g. to deduce the
pp form. It contains in particular the tilt (uses actual, not target
mass) and a shift derivative estimate to the precision needed for spin.
We don't make an additional meridian coordinate change here; we detect
also in the meridian components the small conformal variation to be
taken out (a feature of the isothermal chart in use).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

open scoped Matrix
open Ell.Mer

def fiber (i : Hand) : Fin 4 := i.castAdd 2
def mer (a : Fin 2) : Fin 4 := a.natAdd 2

@[simp] lemma fiber_0 : fiber 0 = 0 := rfl
@[simp] lemma fiber_1 : fiber 1 = 1 := rfl
@[simp] lemma mer_0 : mer 0 = 2 := rfl
@[simp] lemma mer_1 : mer 1 = 3 := rfl

variable [Request] [Design] [Block]

/-- The origin form (two paired nulls). -/
def eta : KMat 4 4 :=
  diag2 (Matrix.of (vec2 (vec2 0 1) (vec2 1 0))) 1

/-- Both lower/raise indices and trace reverse (at eta). -/
def dual (a : KMat 4 4) : KMat 4 4 :=
  EE.rev eta eta (EE.raise eta a)

/-- Two null squares. -/
def duo (f : Hand → K) : KMat 4 4 := diag2 (Matrix.diagonal f) 0

/-- Packet to density. Thus in Laplacian form we have leading
Δg = -4π (h/r)² packet. -/
def toDen (a : KMat 4 4) : KMat 4 4 :=
  (4 * K.pi * (hZ/rZ)^2) • dual a

def ofDen (s : KMat 4 4) : KMat 4 4 :=
  (4 * K.pi * (hZ/rZ)^2)⁻¹ • dual s

/-- Density in atlas coordinates. -/
def source [Ridge] (j : Center) (p : ProfileM) : ProfileM :=
  fun x => toDen (p (pinpoint j x))

abbrev Shapes := Hand → KV 2 → K
abbrev Currents := Hand → Fin 2 → KV 2 → K

def mass (f : Shapes) (i : Hand) : K :=
  ∫ᶻ Z, f i Z

def field (f : KV 2 → K) (Z : KV 2) : K :=
  2 * K.pi * pot f Z

/-- Potential (ADS scalar approximation), from compact metric value. -/
def potential (i : Hand) (g : KMat 4 4) : K :=
  - g (fiber i) (fiber i) / (2 * hZ ^ 2)

def ref : ProfileM := fun x => Atlas.metric (atX x)

/-- Packet domain. Ring units throughout. -/
structure Packet (p : ProfileM) : Prop where
  lifts : Lifts p
  core : Luma.SmoothCore p
  ring {Z} : p Z ≠ 0 → Luma.Ring Z
  price : Price (-0.01 * hVal) p
  symm (Z) : (p Z).IsSymm

/-- Envelope conditions, no normalization. -/
structure Envelope (v : KV 2 → K) : Prop where
  lifts : Lifts v
  core : Luma.SmoothCore v
  ring {Z} : v Z ≠ 0 → Luma.Ring Z
  price : Price (-2 * τVal) v

/-- Relation with the leading beam shapes and currents. -/
structure Sharp (p : ProfileM) (f : Shapes) (J : Currents) : Prop where
  shapes (i) : Envelope (f i)
  currents (i a) : Envelope (J i a)
  dust (Z) : Price (hVal - 2*τVal) (p Z - duo (fun i => f i Z))
  mixed (Z i a) :
    Price (hVal + 0.8*τVal - 2*τVal) (p Z (fiber i) (mer a) - hZ * J i a Z)

/-- First-order conformal coefficient of Kerr. -/
def affine (x : KV 2) : K :=
  K.real (2 * Real.sqrt 3 / 9) * x 0

/-- Excludes the two null-square components. -/
def NotSquare (a b : Fin 4) : Prop :=
  a ≠ b ∨ a.val ≥ 2

section Ring
variable [Ridge]

/-- Tilt vector (per wave), including disk slope. The linear
term in the potential is ε times this coefficient dotted into Z. -/
def gradient (M : Center → Hand → K) (j : Center) (B : Hand → KV 2) (i : Hand) :
    KV 2 :=
  B i - vec2 (incident offsetZ M j i) 0

/-- Ring metric arguments. -/
def here (j : Center) (g : ProfileM) (Z : KV 2) : KMat 4 4 :=
  g (place j Z)

def baseline (j : Center) (g : ProfileM) (f : Shapes) (i : Hand) : K :=
  potential i (g (loc j)) - field (f i) 0

/-- Output of sharp estimates on one ring. -/
structure Signature (j : Center) (g : ProfileM) (f : Shapes) (J : Currents)
    (grad : Hand → KV 2) : Prop where
  tilt {Z} (hZ' : Price 0 Z) (i : Hand) :
    Price (2 * εVal)
      (potential i (here j g Z) - (baseline j g f i + field (f i) Z + εZ * (grad i ⬝ᵥ Z)))
  spin {Z} (hZ' : Price 0 Z) (i a) {v} (hv : Price 0 v) :
    Price (3 * hVal + 0.8 * τVal)
      (difZ (fun Y => here j g Y (fiber i) (mer a) + 2 * hZ^3 * field (J i a) Y) Z v)
  affine_value {Z} (hZ' : Price 0 Z) (a b : Fin 4) (hne : NotSquare a b) :
    Price (2 * hVal) (here j g Z a b - (1 + affine (place j Z)) * eta a b)
  affine_variation {Z} (hZ' : Price 0 Z) (a b : Fin 4) (hne : NotSquare a b) :
    Price (2 * hVal + εVal)
      (here j g Z a b - g (loc j) a b - rZ * affine Z * eta a b)

/-! ## Payload for global solves -/

def Reversed (p : ProfileM) : Prop :=
  ∀ Z, p (swap Z) = switch (p Z)

def payload (p : Center → ProfileM) : Ell.KFieldM :=
  injectS (∑ j, source j (p j))

/-- Solver on naked packet payload plus seam sources S,H.
These are also Cartesian (density, gauge). -/
def globalSolve [Ell.KRespond] (p : Center → ProfileM) (S : Ell.KFieldM) (H : Ell.KFieldV) :
    Ell.KFieldM :=
  Ell.kcr hZ Atlas.spin 0 (payload p + S) H

end Ring

/-! ## Origin algebra -/

lemma eta_apply (i j : Fin 4) :
    eta i j = if Equiv.swap 0 1 i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

lemma eta_symm : eta.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma eta_price : Price 0 eta := by
  rw [price_matrix_iff]
  intro i j
  rw [eta_apply]
  split <;> zprice []

lemma eta_mul (a : KMat 4 4) (i j) :
    (eta * a) i j = a (Equiv.swap 0 1 i) j := by
  simp [Matrix.mul_apply, eta_apply]

lemma mul_eta (a : KMat 4 4) (i j) :
    (a * eta) i j = a i (Equiv.swap 0 1 j) := by
  change (a * eta)ᵀ j i = _
  rw [Matrix.transpose_mul, eta_symm.eq, eta_mul]
  rfl

lemma eta_det : eta.det = -1 := by
  rw [show eta = (1 : KMat 4 4).submatrix (Equiv.swap 0 1) id by
        ext i j; rw [Matrix.submatrix_apply, Matrix.one_apply, eta_apply]; rfl]
  simp [Matrix.det_permute]

lemma eta_inv : eta⁻¹ = eta := by
  apply Matrix.inv_eq_left_inv
  ext i j; simp [eta_mul, eta_apply, Matrix.one_apply]

lemma eta_metric : EE.IsMetric eta :=
  ⟨eta_symm, eta_det.symm ▸ isUnit_one.neg⟩

lemma ref_zero : ref 0 = eta := by
  simp only [ref, Ell.Mer.atX, Atlas.metric, eta, bot2_stack2, Atlas.factor_zero, Matrix.diagonal_one]
  congr 1
  ext i j
  rw [Atlas.fiber_zero]
  fin_cases i <;> fin_cases j <;> rfl

lemma dual_add (a b : KMat 4 4) : dual (a + b) = dual a + dual b := by
  rw [dual, EE.raise_add, EE.rev_add]; rfl

lemma dual_smul (u : K) (a : KMat 4 4) : dual (u • a) = u • dual a := by
  rw [dual, EE.raise_smul, EE.rev_smul]; rfl

@[simp] lemma dual_dual (a : KMat 4 4) : dual (dual a) = a := by
  have h := eta_metric.rev_raise a
  have h' := eta_metric.lower_raise (EE.rev eta eta a)
  have h'' := eta_metric.rev_rev (Fintype.card_fin _) a
  rw [eta_inv] at h h' h''
  rw [dual, dual, h, h', h'']

lemma dual_symm {a : KMat 4 4} (ha : a.IsSymm) : (dual a).IsSymm :=
  Matrix.IsSymm.sub (by unfold EE.raise Matrix.IsSymm; simp [eta_symm.eq, ha.eq, mul_assoc])
    (eta_symm.smul _)

lemma dual_apply (a : KMat 4 4) (i j) :
    dual a i j =
      a (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) -
      EE.half * (a 0 1 + a 1 0 + a 2 2 + a 3 3) * eta i j := by
  have h := eta_metric.pair_raise_self a
  rw [eta_inv] at h
  have hh : EE.pair eta a = a 0 1 + a 1 0 + a 2 2 + a 3 3 := by
    simp [EE.pair, eta_apply]
    rw [Fin.sum_univ_four]
    rfl
  rw [dual, EE.rev, h, hh, Matrix.sub_apply, EE.raise, mul_eta, eta_mul]
  rfl

lemma dual_price {a : KMat 4 4} {p : ℝ} (ha : Price p a) : Price p (dual a) := by
  have hv : Price 0 (EE.half : K) := by
    rw [EE.half, map_inv₀, map_ofNat]
    zprice []
  rw [price_matrix_iff]
  intro i j
  rw [dual_apply]
  zprice [ha, hv, eta_price]

def dualMap : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun := dual
  map_add' := dual_add
  map_smul' := dual_smul

@[simp] lemma dualMap_apply (a) : dualMap a = dual a := rfl
@[simp] lemma dual_zero : dual 0 = 0 := map_zero dualMap

lemma dual_switch (a : KMat 4 4) :
    dual (switch a) = switch (dual a) := by
  let s := vec4 (-1:K) (-1) 1 (-1)
  have hs (x : KMat 4 4) (i j) : switch x i j = s i * x i j * s j := by
    rw [switch, flipMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hv (i) : s (Equiv.swap 0 1 i) = s i := by fin_cases i <;> rfl
  ext i j
  rw [dual_apply, hs (dual a), dual_apply]
  simp only [hs a, hv]
  simp only [s, vec4_0, vec4_1, vec4_2, vec4_3, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
  rw [eta_apply]
  split
  · next hij =>
      subst j
      have ht (x : K) : s i * x * s (Equiv.swap 0 1 i) = x := by
        rw [hv]
        fin_cases i <;> simp [s]
      unfold s at ht
      rw [ht, ht]
  · simp

@[simp] lemma toDen_ofDen (a : KMat 4 4) : toDen (ofDen a) = a := by
  rw [toDen, ofDen, dual_smul, dual_dual, smul_inv_smul₀ (by zprice [])]

@[simp] lemma ofDen_toDen (a : KMat 4 4) : ofDen (toDen a) = a := by
  rw [ofDen, toDen, dual_smul, dual_dual, inv_smul_smul₀ (by zprice [])]

lemma toDen_price {p} {a : KMat 4 4} (h : Price p a) :
    Price (p - 4 * εVal) (toDen a) := by
  unfold toDen; zprice [dual_price h]

lemma ofDen_price {p} {a : KMat 4 4} (h : Price p a) :
    Price (p + 4 * εVal) (ofDen a) := by
  unfold ofDen; zprice [dual_price h]

def toDenMap : KMat 4 4 →ₗ[K] KMat 4 4 :=
  (4 * K.pi * (hZ/rZ)^2) • dualMap

@[simp] lemma toDenMap_apply (a) : toDenMap a = toDen a := rfl

@[simp] lemma toDen_zero : toDen 0 = 0 := map_zero toDenMap

lemma toDen_symm {a : KMat 4 4} (ha : a.IsSymm) : (toDen a).IsSymm :=
  (dual_symm ha).smul _

lemma toDen_switch (a) : toDen (switch a) = switch (toDen a) := by
  simp only [toDen, dual_switch]
  rw [switch, switch, Matrix.mul_smul, Matrix.smul_mul]

def ofDenMap : KMat 4 4 →ₗ[K] KMat 4 4 :=
  (4 * K.pi * (hZ/rZ)^2)⁻¹ • dualMap

@[simp] lemma ofDenMap_apply (a) : ofDenMap a = ofDen a := rfl

@[simp] lemma ofDen_zero : ofDen 0 = 0 := map_zero ofDenMap

lemma ofDen_symm {a : KMat 4 4} (ha : a.IsSymm) : (ofDen a).IsSymm :=
  (dual_symm ha).smul _

lemma ofDen_switch (a) : ofDen (switch a) = switch (ofDen a) := by
  simp only [ofDen, dual_switch]
  rw [switch, switch, Matrix.mul_smul, Matrix.smul_mul]

@[simp] lemma source_place [Ridge] (j : Center) (p : ProfileM) (Z) :
    source j p (place j Z) = toDen (p Z) := by
  rw [source, pinpoint_place]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft
