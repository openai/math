module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Symmetry for the compact WKB construction — motion vocabulary

We prove naturality of the vacuum and optical solvers: given *two* sets
of inputs carried to one another on a suitable domain by a symmetry, the
outputs agree under the symmetry as well. This is exact in the priced
field. In particular, for inputs symmetric under e.g. a period or a
reversal we'll have an exactly symmetric solution. Cf. ADS bchirp, breact
and the construction of the stacks.

Here we give basic vocabulary (and elementary lemmas) for the geometric
data used to specify a symmetry:
* an orthogonal affine transformation (`Iso`)
* optional complex conjugation as well (`Map`)
* dilation in momentum
* optional sign reversal in clocks (`Mirror`)

Convention: active, from the first invocation to the second. E.g. for
position `x` and metric coefficient matrix `b`, their transforms are
`φ.iso.pos x` and `φ.mat b`. In the optical case we will carry a dilation
factor `c` in addition, transforming momentum `p` as `c • φ.iso.m.mulVec p`,
and a Hamiltonian value `h` as `c ^ 2 • φ.scalar h`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open scoped Matrix ComplexConjugate

variable [Zoom]

/-- Real matrices (in K, as opposed to KC). -/
abbrev RM := Matrix (Fin 4) (Fin 4) K

/-- A Euclidean motion of K⁴. -/
structure Iso where
  m : RM
  a : K4
  orth : m.transpose * m = 1

namespace Iso

variable (i j : Iso)

/-- Action on points. -/
def pos (x : K4) := i.m.mulVec x + i.a

/-- Linear part viewed as complex. -/
def mc : KM := Matrix.of fun j k => i.m j k

/-- Backward action on rank-two tensors. -/
def unmat (b : KM) := i.mcᵀ * b * i.mc

/-- Forward action on rank-two tensors. -/
def mat (b : KM) := i.mc * b * i.mcᵀ

/-- Pullback of fields. -/
def pull (f : MF) : MF := fun x => i.unmat (f (i.pos x))

theorem orth' : i.m * i.mᵀ = 1 := mul_eq_one_comm.mp i.orth

def ident : Iso :=
  ⟨1, 0, by rw [Matrix.transpose_one, mul_one]⟩

def symm : Iso :=
  ⟨i.mᵀ, -(i.mᵀ *ᵥ i.a), by rw [Matrix.transpose_transpose, orth']⟩

/-- Composition, `i` then `j`. -/
def trans : Iso :=
  ⟨j.m * i.m, j.pos i.a, by
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc j.mᵀ, orth, one_mul, orth]⟩

@[simp] theorem mc_apply (j k) : i.mc j k = i.m j k := rfl

theorem orth_mc : i.mcᵀ * i.mc = 1 := by
  let u : RM →+* KM := (algebraMap K KC).mapMatrix
  change u i.mᵀ * u i.m = 1
  rw [← map_mul, orth, map_one]

theorem orth_mc' : i.mc * i.mcᵀ = 1 := mul_eq_one_comm.mp i.orth_mc

theorem ext {i j : Iso} (hm : i.m = j.m) (ha : i.a = j.a) : i = j := by
  cases i
  cases j
  cases hm
  cases ha
  rfl

variable (x : K4) (b : KM) (f : MF)

@[simp] theorem m_ident : ident.m = 1 := rfl
@[simp] theorem a_ident : ident.a = 0 := rfl
@[simp] theorem pos_ident : ident.pos x = x := by rw [pos, m_ident, Matrix.one_mulVec, a_ident, add_zero]
@[simp] theorem mc_ident : ident.mc = 1 := map_one ((algebraMap K KC).mapMatrix : RM →+* KM)
@[simp] theorem mat_ident : ident.mat b = b := by simp [mat]
@[simp] theorem unmat_ident : ident.unmat b = b := by simp [unmat]
@[simp] theorem pull_ident : ident.pull f = f := by funext x; rw [pull, unmat_ident, pos_ident]

@[simp] theorem m_trans : (i.trans j).m = j.m * i.m := rfl
@[simp] theorem a_trans : (i.trans j).a = j.pos i.a := rfl
@[simp] theorem mc_trans : (i.trans j).mc = j.mc * i.mc :=
  map_mul ((algebraMap K KC).mapMatrix : RM →+* KM) _ _

theorem pos_trans : (i.trans j).pos x = j.pos (i.pos x) := by
  simp only [pos, a_trans, m_trans, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

theorem mat_trans : (i.trans j).mat b = j.mat (i.mat b) := by
  simp only [mat, mc_trans, Matrix.transpose_mul, mul_assoc]

theorem unmat_trans : (i.trans j).unmat b = i.unmat (j.unmat b) := by
  simp only [unmat, mc_trans, Matrix.transpose_mul, mul_assoc]

theorem pull_trans : (i.trans j).pull f = i.pull (j.pull f) := by
  funext x
  rw [pull, unmat_trans, pos_trans]
  rfl

@[simp] theorem m_symm : i.symm.m = i.mᵀ := rfl
@[simp] theorem a_symm : i.symm.a = -(i.mᵀ *ᵥ i.a) := rfl

@[simp] theorem mc_symm : i.symm.mc = i.mcᵀ := rfl
@[simp] theorem mat_symm : i.symm.mat b = i.unmat b := rfl
@[simp] theorem unmat_symm : i.symm.unmat b = i.mat b := rfl

@[simp] theorem symm_ident : ident.symm = ident := by apply ext <;> simp
@[simp] theorem symm_symm : i.symm.symm = i := by
  apply ext
  · rfl
  · simp only [a_symm, m_symm, Matrix.transpose_transpose, Matrix.mulVec_neg, neg_neg,
      Matrix.mulVec_mulVec, orth', Matrix.one_mulVec]

@[simp] theorem trans_symm : i.trans i.symm = ident := by
  apply ext
  · exact i.orth
  · rw [a_trans, pos, m_symm, a_symm, add_neg_cancel, a_ident]

@[simp] theorem symm_trans : i.symm.trans i = ident := by
  simpa only [symm_symm] using i.symm.trans_symm

@[simp] theorem pos_symm_pos : i.symm.pos (i.pos x) = x := by
  rw [← pos_trans, trans_symm, pos_ident]
@[simp] theorem pos_pos_symm : i.pos (i.symm.pos x) = x := by
  rw [← pos_trans, symm_trans, pos_ident]
@[simp] theorem mat_unmat : i.mat (i.unmat b) = b := by
  rw [← mat_symm, ← mat_trans, symm_trans, mat_ident]
@[simp] theorem unmat_mat : i.unmat (i.mat b) = b := by
  rw [← mat_symm, ← mat_trans, trans_symm, mat_ident]
@[simp] theorem pull_symm_pull : i.symm.pull (i.pull f) = f := by
  rw [← pull_trans, symm_trans, pull_ident]
@[simp] theorem pull_pull_symm : i.pull (i.symm.pull f) = f := by
  rw [← pull_trans, trans_symm, pull_ident]

theorem pull_eq_iff (g : MF) : i.pull g = f ↔ ∀ x, g (i.pos x) = i.mat (f x) := by
  refine ⟨?_, ?_⟩
  · rintro rfl x; rw [pull, mat_unmat]
  · intro h; funext x; rw [pull, h, unmat_mat]

theorem pos_sub (y : K4) : i.pos x - i.pos y = i.m *ᵥ (x - y) := by
  rw [pos, pos, add_sub_add_right_eq_sub, Matrix.mulVec_sub]

theorem pos_add (y : K4) : i.pos (x + y) = i.pos x + i.m *ᵥ y := by
  rw [pos, pos, Matrix.mulVec_add, add_right_comm]

theorem mat_transpose : i.mat bᵀ = (i.mat b)ᵀ := by
  rw [mat, mat, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]

@[simp] theorem mat_zero : i.mat 0 = 0 := by simp [mat]
@[simp] theorem mat_one : i.mat 1 = 1 := by rw [mat, mul_one, orth_mc']

theorem mat_add (c : KM) : i.mat (b + c) = i.mat b + i.mat c := by
  rw [mat, mat, mat, mul_add, add_mul]

theorem mat_smul (c : KC) : i.mat (c • b) = c • i.mat b := by
  rw [mat, mat, Matrix.mul_smul, Matrix.smul_mul]

theorem mat_mul (c : KM) : i.mat (b * c) = i.mat b * i.mat c := by
  simp only [mat, mul_assoc]
  rw [← mul_assoc _ i.mc, orth_mc, one_mul]

/-- Bundled forward action on rank-two tensors. -/
@[no_expose]
def alg : KM →ₐ[KC] KM :=
  AlgHom.ofLinearMap
    { toFun := i.mat
      map_add' := i.mat_add
      map_smul' := fun c b => i.mat_smul b c }
    i.mat_one i.mat_mul

@[simp] theorem alg_apply : i.alg b = i.mat b := by rfl

end Iso

/-- The spacetime and scalar parts of a transformation. -/
structure Map where
  iso : Iso
  star : Bool

namespace Map

variable (φ ψ : Map)

/-- Action on complex scalars; conjugate if `star`. -/
@[no_expose]
def scalar : KC →ₐ[K] KC where
  toFun x := bif φ.star then conj x else x
  map_one' := by simp
  map_zero' := by simp
  map_add' := by intro x y; cases φ.star <;> simp
  map_mul' := by intro x y; cases φ.star <;> simp
  commutes' := by simp

/-- Forward tensor action with possible conjugation. -/
@[no_expose]
def mat : KM →ₐ[K] KM :=
  (φ.iso.alg.restrictScalars K).comp φ.scalar.mapMatrix

/-- Phase space action with momentum dilation factor `c`. -/
def lift (c : K) (z : K4 × K4) : K4 × K4 :=
  (φ.iso.pos z.1, c • (φ.iso.m *ᵥ z.2))

variable (y : KC) (b : KM) (c : K) (z : K4 × K4)

theorem scalar_apply : φ.scalar y = bif φ.star then conj y else y := by rfl
@[simp] theorem scalar_ofK : φ.scalar c = c := φ.scalar.commutes c

theorem mat_apply : φ.mat b = φ.iso.mat (b.map φ.scalar) := by rfl

theorem mat_transpose : φ.mat bᵀ = (φ.mat b)ᵀ := by
  rw [mat_apply, mat_apply, Matrix.transpose_map, Iso.mat_transpose]

theorem mat_smul : φ.mat (y • b) = φ.scalar y • φ.mat b := by
  have h : (y • b).map φ.scalar = φ.scalar y • b.map φ.scalar := by
    apply Matrix.ext
    intro j k
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [mat_apply, h, Iso.mat_smul, mat_apply]

theorem scalar_map_mc (i : Iso) : i.mc.map φ.scalar = i.mc :=
  Matrix.ext fun _ _ => φ.scalar_ofK _

theorem scalar_map_mat (i : Iso) : (i.mat b).map φ.scalar = i.mat (b.map φ.scalar) := by
  rw [Iso.mat, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, scalar_map_mc]
  rfl

def ident : Map := ⟨.ident, false⟩
def symm : Map := ⟨φ.iso.symm, φ.star⟩
def trans : Map := ⟨φ.iso.trans ψ.iso, xor φ.star ψ.star⟩

theorem ext {φ ψ : Map} (hi : φ.iso = ψ.iso) (hs : φ.star = ψ.star) : φ = ψ := by
  cases φ
  cases ψ
  cases hi
  cases hs
  rfl

@[simp] theorem iso_ident : ident.iso = .ident := rfl
@[simp] theorem star_ident : ident.star = false := rfl
@[simp] theorem scalar_ident : ident.scalar y = y := by simp [scalar_apply]
@[simp] theorem mat_ident : ident.mat b = b := by
  rw [mat_apply, iso_ident, Iso.mat_ident]
  exact Matrix.ext fun _ _ => scalar_ident _
@[simp] theorem lift_ident : ident.lift 1 z = z := by simp [lift]

@[simp] theorem iso_trans : (φ.trans ψ).iso = φ.iso.trans ψ.iso := rfl
@[simp] theorem star_trans : (φ.trans ψ).star = xor φ.star ψ.star := rfl

theorem scalar_trans : (φ.trans ψ).scalar y = ψ.scalar (φ.scalar y) := by
  simp only [scalar_apply, star_trans]
  cases φ.star <;> cases ψ.star <;> simp

theorem mat_trans : (φ.trans ψ).mat b = ψ.mat (φ.mat b) := by
  rw [mat_apply, mat_apply, mat_apply, iso_trans, Iso.mat_trans, scalar_map_mat]
  exact congrArg ψ.iso.mat (congrArg φ.iso.mat <| Matrix.ext fun _ _ => scalar_trans ..)

theorem lift_trans (c d : K) (z : K4 × K4) :
    (φ.trans ψ).lift (d * c) z = ψ.lift d (φ.lift c z) := by
  simp only [lift, iso_trans, Iso.pos_trans, Iso.m_trans, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, mul_smul]

@[simp] theorem iso_symm : φ.symm.iso = φ.iso.symm := rfl
@[simp] theorem star_symm : φ.symm.star = φ.star := rfl
@[simp] theorem symm_ident : ident.symm = ident := by apply ext <;> simp
@[simp] theorem symm_symm : φ.symm.symm = φ := by apply ext <;> simp
@[simp] theorem trans_symm : φ.trans φ.symm = ident := by apply ext <;> simp
@[simp] theorem symm_trans : φ.symm.trans φ = ident := by apply ext <;> simp

@[simp] theorem scalar_symm : φ.symm.scalar = φ.scalar := by
  exact DFunLike.ext _ _ fun x => by simp only [scalar_apply, star_symm]
@[simp] theorem scalar_scalar : φ.scalar (φ.scalar y) = y := by
  simp only [scalar_apply]; cases φ.star <;> simp

@[simp] theorem mat_symm_mat : φ.symm.mat (φ.mat b) = b := by
  rw [← mat_trans, trans_symm, mat_ident]
@[simp] theorem mat_mat_symm : φ.mat (φ.symm.mat b) = b := by
  rw [← mat_trans, symm_trans, mat_ident]

theorem lift_symm_lift {c : K} (hc : c ≠ 0) (z : K4 × K4) : φ.symm.lift c⁻¹ (φ.lift c z) = z := by
  rw [← lift_trans, trans_symm, inv_mul_cancel₀ hc, lift_ident]

theorem lift_lift_symm {c : K} (hc : c ≠ 0) (z : K4 × K4) : φ.lift c (φ.symm.lift c⁻¹ z) = z := by
  rw [← lift_trans, symm_trans, mul_inv_cancel₀ hc, lift_ident]

end Map

variable {α i : Type} {ι : α → Type}

/-- How to match clock arguments. Without flip, use equal shifts. With flip,
we will require matching for *both* `θ' = -θ` (preserves zero) and
`θ' = 1 - θ` (preserves the unit cube). -/
def Mirror (flip : Bool) (θ θ' : Clock i) : Prop :=
  bif flip then θ' = -θ ∨ θ' = 1 - θ else θ' = θ

/-- How to match all clocks. -/
def Mirrors (flip : α → Bool) (θ θ' : Clocks ι) : Prop :=
  ∀ a, Mirror (flip a) (θ a) (θ' a)

@[simp] theorem mirror_false {θ θ' : Clock i} : Mirror false θ θ' ↔ θ' = θ := Iff.rfl

theorem mirror_true {θ θ' : Clock i} : Mirror true θ θ' ↔ θ' = -θ ∨ θ' = 1 - θ := Iff.rfl

theorem Mirror.zero (flip : Bool) : Mirror flip (0 : Clock i) 0 := by
  cases flip
  · exact mirror_false.mpr rfl
  · exact mirror_true.mpr (.inl (neg_zero.symm))

theorem Mirror.symm {flip : Bool} {θ θ' : Clock i} (h : Mirror flip θ θ') : Mirror flip θ' θ := by
  cases flip
  · exact mirror_false.mpr (mirror_false.mp h).symm
  rw [mirror_true] at h ⊢
  rcases h with rfl|rfl
  · exact .inl (neg_neg _).symm
  · exact .inr (sub_sub_cancel _ _).symm

theorem Mirrors.zero (flip : α → Bool) : Mirrors flip (0 : Clocks ι) 0 :=
  fun _ => .zero _

variable {flip : α → Bool} {θ θ' : Clocks ι}

theorem Mirrors.symm (h : Mirrors flip θ θ') : Mirrors flip θ' θ :=
  fun a => (h a).symm

theorem Mirrors.update [DecidableEq α] {a : α} {t t' : Clock (ι a)}
    (h : Mirrors flip θ θ') (ht : Mirror (flip a) t t') :
    Mirrors flip (Function.update θ a t) (Function.update θ' a t') := by
  intro b
  by_cases hb : b = a
  · subst b; simpa only [Function.update_self]
  · simpa only [Function.update_of_ne hb] using h b

/-! ### Axial rotations and time translations -/

namespace Iso

def azMat (b : K) : RM :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 | 3, 3 => 1
    | 1, 1 | 2, 2 => b.cos
    | 2, 1 => b.sin
    | 1, 2 => -b.sin
    | _, _ => 0

variable (a b c d : K) (x : K4)

omit [Zoom] in
private theorem all4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by intro i; fin_cases i <;> assumption

theorem azMat_mulVec :
    azMat b *ᵥ x = ![x 0, b.cos * x 1 - b.sin * x 2, b.sin * x 1 + b.cos * x 2, x 3] := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  revert i; apply all4 <;> simp [azMat, sub_eq_add_neg]

@[simp] theorem azMat_zero : azMat 0 = 1 := by
  rw [azMat, K.cos_zero, K.sin_zero, neg_zero]
  apply Matrix.ext
  apply all4 <;> apply all4 <;> rfl

theorem azMat_add : azMat (a + b) = azMat a * azMat b := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, azMat_mulVec, azMat_mulVec a, azMat_mulVec b, K.cos_add, K.sin_add]
  simp only [Matrix.cons_val]
  have h (x y z w x' y' : K) (hx : x = x') (hy : y = y') :
      ![z, x, y, w] = ![z, x', y', w] := by rw [hx, hy]
  apply h <;> ring

theorem azMat_neg : azMat (-b) = (azMat b)ᵀ := by
  rw [azMat, azMat, K.cos_neg, K.sin_neg, neg_neg]
  apply Matrix.ext
  apply all4 <;> apply all4 <;> rfl

/-- Time translation by `a` and axial rotation by `b` (radians). -/
def az (a b : K) : Iso where
  m := azMat b
  a := ![a, 0, 0, 0]
  orth := by rw [← azMat_neg, ← azMat_add, neg_add_cancel, azMat_zero]

@[simp] theorem m_az : (az a b).m = azMat b := rfl
@[simp] theorem a_az : (az a b).a = ![a, 0, 0, 0] := rfl

theorem pos_az :
    (az a b).pos x = ![x 0 + a, b.cos * x 1 - b.sin * x 2, b.sin * x 1 + b.cos * x 2, x 3] := by
  rw [pos, m_az, a_az, azMat_mulVec]
  simp

@[simp] theorem az_zero : az 0 0 = ident := by
  apply ext
  · simp
  · funext i; fin_cases i <;> rfl

theorem az_add : az (a + c) (b + d) = (az a b).trans (az c d) := by
  apply ext
  · rw [m_az, m_trans, m_az, m_az, ← azMat_add, add_comm]
  · rw [a_az, a_trans, pos_az, a_az]
    simp only [Matrix.cons_val, mul_zero, sub_zero, add_zero]

@[simp] theorem symm_az : (az a b).symm = az (-a) (-b) := by
  apply ext
  · rw [m_symm, m_az, m_az, azMat_neg]
  · rw [a_symm, m_az, ← azMat_neg, azMat_mulVec]
    simp

end Iso

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
