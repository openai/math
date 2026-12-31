module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Base
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Variables putting constraints in constant-coefficient principal form

For Riemannian `h` and symmetric `k` (constraints need not hold), `encode` is the change of variables
`H = det(h) h⁻¹`, `K = h⁻¹ k h⁻¹ − tr_h(k) h⁻¹`, with inverse `decode`.

Then for sufficiently regular data,
`(-det h · (Hamiltonian − 2Λ), h⁻¹ Momentum)` =
`(∂i ∂j Hⁱʲ, ∂j Kⁱʲ) + NΛ(H, ∂H, K)`.
We define the lower-order expression `N` here; its derivative `DN` is used to formulate
a linear-image density hypothesis in the supported repair for a wide collar.

See the manuscript proof Zd1.1 (principal-part reduction); we allow a cosmological
constant Λ for the reflecting result.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Elementwise

local notation "M" => Mat 3 3
local notation "ι" => Fin 3

def toH (h : M) : M := h.det • h⁻¹

def toK (h k : M) : M := h⁻¹ * k * h⁻¹ - (h⁻¹ * k).trace • h⁻¹

def fromH (H : M) : M := √H.det • H⁻¹

/-- Recover `k` given `h` and `K`. -/
def fromK (h K : M) : M := h * K * h - ((h * K).trace / 2) • h

/-- Pointwise change `(h,k) ↦ (H,K)`. -/
def enc (z : M × M) := (toH z.1, toK z.1 z.2)

/-- Pointwise inverse. -/
def dec (z : M × M) := (fromH z.1, fromK (fromH z.1) z.2)

def encode (w : Pair) : Pair := fun x => enc (w x)

def decode (w : Pair) : Pair := fun x => dec (w x)

namespace Change

/-- Jet `((H,K),∂H)`. -/
abbrev Jet := (M × M) × (ι → M)

def jet (v : Pair) (x : V 3) : Jet :=
  (v x, fun i => pd i (fst v) x)

/-- Christoffels from a first-order metric jet (upper index first). -/
def gamma (h : M) (dh : ι → M) (i a b : ι) : ℝ :=
  2⁻¹ * ∑ j, h⁻¹ i j * (dh a b j + dh b a j - dh j a b)

/-- `−det h · scalar − ∂∂H` in first-order form. -/
def lowScalar (H : M) (dH : ι → M) (Γ : ι → ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ i, (
    dH i a b * Γ i a b - dH a a b * Γ i i b -
    H a b * (∑ j, (Γ i i j * Γ j a b - Γ i a j * Γ j i b)))

def extrinsic (Λ : ℝ) (h k : M) : ℝ :=
  let A := h⁻¹ * k
  h.det * ((A * A).trace - A.trace ^ 2 + 2 * Λ)

/-- Connection terms of `div K`. -/
def lowMom (K : M) (Γ : ι → ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ∑ a, (Γ j j a * K a i + Γ i j a * K j a)

/-- All nonlinear terms in the rescaled constraint. -/
def lower (Λ : ℝ) (z : Jet) : ℝ × V 3 :=
  let h := (dec z.1).1
  let k := (dec z.1).2
  let Γ := gamma h (fun i => fderiv ℝ fromH z.1.1 (z.2 i))
  (lowScalar z.1.1 z.2 Γ + extrinsic Λ h k, lowMom z.1.2 Γ)

end Change

/-- Nonlinear remainder on fields of pairs `(H,K)`. -/
def N (Λ : ℝ) (v : Pair) : Source := fun x => Change.lower Λ (Change.jet v x)

/-- Linearization of `N` via first-order jets. -/
def DN (Λ : ℝ) (v w : Pair) : Source := fun x =>
  fderiv ℝ (Change.lower Λ) (Change.jet v x) (Change.jet w x)

namespace Change

variable {h : M} {d : ℝ}

/-! ## Cofactor -/

lemma det_toH (hd : 0 < h.det) : (toH h).det = h.det ^ 2 := by
  rw [toH, Matrix.det_smul, Fintype.card_fin, pow_succ h.det 2,
    mul_assoc, mul_comm h.det, Matrix.det_nonsing_inv_mul_det _ hd.ne'.isUnit, mul_one]

lemma det_fromH (hd : 0 < h.det) : (fromH h).det = √h.det := by
  rw [fromH, Matrix.det_smul, Fintype.card_fin, pow_succ' (√h.det) 2,
    Real.sq_sqrt hd.le, mul_assoc, mul_comm h.det, Matrix.det_nonsing_inv_mul_det _ hd.ne'.isUnit,
    mul_one]

private lemma scale_inverse (hh : 0 < h.det) (hd : 0 < d) : d • (d • h⁻¹)⁻¹ = h := by
  have hi : (d • h⁻¹)⁻¹ = d⁻¹ • h := Matrix.inv_eq_left_inv (by
    rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hd.ne',
      Matrix.mul_nonsing_inv _ hh.ne'.isUnit])
  rw [hi, smul_inv_smul₀ hd.ne']

lemma fromH_toH (hd : 0 < h.det) : fromH (toH h) = h := by
  rw [fromH, det_toH hd, Real.sqrt_sq hd.le, toH, scale_inverse hd hd]

lemma toH_fromH (hd : 0 < h.det) : toH (fromH h) = h := by
  rw [toH, det_fromH hd, fromH, scale_inverse hd (Real.sqrt_pos.2 hd)]

lemma toH_posDef (hh : h.PosDef) : (toH h).PosDef := hh.inv.smul hh.det_pos

lemma fromH_posDef (hh : h.PosDef) : (fromH h).PosDef :=
  hh.inv.smul (Real.sqrt_pos.mpr hh.det_pos)

/-! ## Trace reversal -/

private def rev (a : ℝ) (g k : M) : M :=
  g * k * g - (a * (g * k).trace) • g

private lemma rev_rev {a b : ℝ} {g : M} (k : M) (hab : a + b = 3 * a * b)
    (h₁ : h * g = 1) (h₂ : g * h = 1) : rev b h (rev a g k) = k := by
  have hrev : h * rev a g k = k * g - (a * (g * k).trace) • (1 : M) := by
    rw [rev, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, h₁, one_mul]
  have c : a * (g * k).trace + b * ((g * k).trace - a * (g * k).trace * 3) = 0 := by
    linear_combination (g * k).trace * hab
  rw [rev, hrev, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat, Matrix.trace_mul_comm k,
    sub_mul, mul_assoc k, h₂, mul_one, smul_mul_assoc, one_mul,
    sub_sub, ← add_smul, c, zero_smul, sub_zero]

private lemma toK_rev (h k : M) : toK h k = rev 1 h⁻¹ k := by rw [rev, one_mul]; rfl

private lemma fromK_rev (h k : M) : fromK h k = rev (1 / 2) h k := by
  rw [fromK, rev, one_div, mul_comm _ (h * k).trace, div_eq_mul_inv]

lemma fromK_toK (hd : 0 < h.det) (k : M) : fromK h (toK h k) = k := by
  rw [fromK_rev, toK_rev]
  exact rev_rev _ (by norm_num) (Matrix.mul_nonsing_inv h hd.ne'.isUnit)
    (Matrix.nonsing_inv_mul h hd.ne'.isUnit)

lemma toK_fromK (hd : 0 < h.det) (k : M) : toK h (fromK h k) = k := by
  rw [toK_rev, fromK_rev]
  exact rev_rev _ (by norm_num) (Matrix.nonsing_inv_mul h hd.ne'.isUnit)
    (Matrix.mul_nonsing_inv h hd.ne'.isUnit)

private lemma sandwich_symm (hh : h.IsSymm) {k : M} (hk : k.IsSymm) : (h * k * h).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hh.eq, hk.eq, mul_assoc]

lemma toK_symm (hh : h.IsSymm) {k : M} (hk : k.IsSymm) : (toK h k).IsSymm :=
  (sandwich_symm hh.inv hk).sub (hh.inv.smul _)

lemma fromK_symm (hh : h.IsSymm) {k : M} (hk : k.IsSymm) : (fromK h k).IsSymm :=
  (sandwich_symm hh hk).sub (hh.smul _)

/-! ## Change of variables -/

lemma dec_enc {z : M × M} (hd : 0 < z.1.det) : dec (enc z) = z := by
  simp only [dec, enc, fromH_toH hd, fromK_toK hd, Prod.mk.eta]

lemma enc_dec {z : M × M} (hd : 0 < z.1.det) : enc (dec z) = z := by
  have hp : 0 < (fromH z.1).det := (det_fromH hd).symm ▸ Real.sqrt_pos.2 hd
  simp only [enc, dec, toH_fromH hd, toK_fromK hp, Prod.mk.eta]

lemma encode_valid {w : Pair} (hw : Valid w) : Valid (encode w) :=
  ⟨fun x => ⟨(hw.1 x).1.inv.smul _, toK_symm (hw.1 x).1 (hw.1 x).2⟩, fun x => toH_posDef (hw.2 x)⟩

lemma decode_valid {w : Pair} (hw : Valid w) : Valid (decode w) :=
  ⟨fun x =>
    have hh : (fromH (w x).1).IsSymm := (hw.1 x).1.inv.smul _
    ⟨hh, fromK_symm hh (hw.1 x).2⟩, fun x => fromH_posDef (hw.2 x)⟩

lemma decode_encode {w : Pair} (hw : Valid w) : decode (encode w) = w :=
  funext fun x => dec_enc (hw.2 x).det_pos

lemma encode_decode {w : Pair} (hw : Valid w) : encode (decode w) = w :=
  funext fun x => enc_dec (hw.2 x).det_pos

end Change

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
