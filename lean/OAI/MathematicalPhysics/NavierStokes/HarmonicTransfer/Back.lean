module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leibniz
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# The back frame

For scalar and vector transport on the lanes of Paper II. We work with
profiles on the physical tile in packet variables `(t,z,θ,ψ,y,q)`; the
motion is in the three advancing coordinates `(z,θ,q)`.

A back frame consists of offsets `B` and inverse volume `d`. Adding
the offsets to the identity gives three materially conserved labels, and
we track the reciprocal Jacobian determinant explicitly. Its existence
on released lanes lets one conjugate Lie transport to scalar transport,
avoiding any derivative iteration losses. This is useful both for Jacobi
calculations and for the string vector. Also, multiplying a transported
density by `d` makes a conserved scalar.

Here also some shared calculus on motions (including the density
transport operator), and the identities used to build frames
and solve vector transport. For a construction of the frame
see `BackAPI`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Combinatorics.Fin
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

section

/-! Product rule for determinants. -/

open Matrix CrossMatrix

variable {R : Type} [CommRing R] (d : R →+ R) (hd : Leibniz d)
include hd

private lemma der_det_mul (M X : Matrix (Fin 3) (Fin 3) R)
    (h : ∀ i j, d (M i j) = (M * X) i j) :
    d M.det = X.trace * M.det := by
  have row (i) : d ∘ M i = Xᵀ *ᵥ M i := by
    rw [mulVec_transpose]
    exact funext (h i)
  unfold Leibniz at hd
  have cross (u v : Fin 3 → R) :
      d ∘ (u ⨯₃ v) = ((d ∘ u) ⨯₃ v) + (u ⨯₃ (d ∘ v)) := by
    funext i
    simp only [Pi.add_apply, Function.comp_apply, cross_product_apply, map_sub, hd]
    exact add_sub_add_comm ..
  have dot (u v : Fin 3 → R) :
      d (u ⬝ᵥ v) = (d ∘ u) ⬝ᵥ v + u ⬝ᵥ (d ∘ v) := by
    simp only [dotProduct, Function.comp_apply, map_sum, hd, Finset.sum_add_distrib]
  have det : M.det = M 0 ⬝ᵥ M 1 ⨯₃ M 2 := by
    rw [triple_product_eq_det]
    exact congrArg Matrix.det (Matrix.ext_row (cases_fin_three rfl rfl rfl))
  rw [det, dot, cross, row, row, row, dotProduct_add, triple_product_permutation (M 0) (_ *ᵥ _),
    ← triple_product_permutation _ (M 0) (M 1), ← add_assoc, triple_trace, trace_transpose]

end

open scoped Matrix
variable [Scale]

variable {a : Tile QSite}

namespace Motion

/-- Advancing-coordinate vector (axial, angle, speed). -/
abbrev Arrow (a : Tile QSite := physQ) := Fin 3 → TrigonometricField a

/-- Advancing directions in the tile. -/
def advanceDir : Fin 3 → QSite :=
  ![Frame.ez, ((((0, 1), 0), 0), 0), (0, 1)]

abbrev pde (i : Fin 3) : TrigonometricField a →L[𝓒] TrigonometricField a :=
    TrigonometricField.pd (advanceDir i)

/-- Derivative along a profile vector. -/
def along (v : Arrow a) (f : TrigonometricField a) :=
  v 0 * TrigonometricField.dz f + v 1 * da f + v 2 * dq f

variable (l : Motion a)

def vel : Arrow a := ![l.u, l.v, l.w]

/-- Lie transport operator `∂_t + [velocity, ·]`. -/
def bracket (v : Arrow a) : Arrow a :=
  fun i => l.D (v i) - along v (l.vel i)

/-- Offset and volume. -/
abbrev Back (a : Tile QSite := physQ) := Arrow a × TrigonometricField a

namespace Back

variable (h : Back a)

abbrev B := h.1
abbrev d := h.2

/-- Label Jacobian. -/
def jac : Matrix (Fin 3) (Fin 3) (TrigonometricField a) :=
  1 + Matrix.of fun i j => pde j (h.B i)

/-- Inverse Jacobian via the adjugate. -/
def inv : Matrix (Fin 3) (Fin 3) (TrigonometricField a) :=
  h.d • h.jac.adjugate

/-- Carry a vector on the lane back to its components in the label coordinates. -/
def pull (v : Arrow a) : Arrow a := h.jac *ᵥ v

/-- Push label components forward to a vector in the lane coordinates. -/
def push (v : Arrow a) : Arrow a := h.inv *ᵥ v

/-- Backtracking equations. Transport the volume as well, to track invertibility. -/
structure Moves (h : Back a) (l : Motion a) : Prop where
  offset (i : Fin 3) : l.D (h.B i) = -l.vel i
  volume : l.D h.d = l.div * h.d

/-- Backtracking with inverse determinant identity. -/
structure Good (h : Back a) (l : Motion a) : Prop extends h.Moves l where
  det : h.d * h.jac.det = 1

end Back

end Motion

namespace FastPack

fast_stage (Motion.Arrow a)
fast_stage (Motion.Back a)

end FastPack

/-! ## Moving calculus -/

namespace Motion

variable (l : Motion a)

theorem pde_mul (i) (f g : TrigonometricField a) :
    pde i (f * g) = pde i f * g + f * pde i g :=
  TrigonometricField.pd_mul _ _ _

theorem pde_comm (i j) (f : TrigonometricField a) :
    pde i (pde j f) = pde j (pde i f) :=
  TrigonometricField.pd_comm _ _ _

theorem pde_dt (i) (f : TrigonometricField a) :
    pde i (TrigonometricField.dt f) = TrigonometricField.dt (pde i f) :=
  TrigonometricField.pd_comm _ _ _

theorem along_sum (v : Arrow a) (f) :
    along v f = ∑ i, v i * pde i f := by
  rw [Fin.sum_univ_three]
  rfl

theorem along_mul (v : Arrow a) (f g) :
    along v (f * g) = along v f * g + f * along v g := by
  have p (i) : Leibniz (pde (a := a) i) := pde_mul i
  exact ((((p 0).mul _).axpy (p 1) _).axpy (p 2) _) f g

theorem D_eq (f) : l.D f = TrigonometricField.dt f + along l.vel f := by
  rw [along, ← add_assoc, ← add_assoc]
  rfl

theorem D_add (f g) : l.D (f + g) = l.D f + l.D g := by
  simp only [D_eq, along_sum, map_add, mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem D_zero : l.D 0 = 0 := by
  simp only [D, map_zero, mul_zero, add_zero]

theorem D_mul (f g) : l.D (f * g) = l.D f * g + f * l.D g := by
  simp only [D_eq]
  exact Leibniz.add (TrigonometricField.pd_mul _) (along_mul l.vel) f g

def DAdd : TrigonometricField a →+ TrigonometricField a where
  toFun := l.D
  map_add' := l.D_add
  map_zero' := l.D_zero

theorem D_neg (f) : l.D (-f) = -l.D f := map_neg l.DAdd _

theorem D_sub (f g) : l.D (f - g) = l.D f - l.D g := map_sub l.DAdd _ _

theorem D_one : l.D 1 = 0 := Leibniz.one l.D_mul

theorem D_sum {ι : Type*} (s : Finset ι) (f : ι → TrigonometricField a) :
    l.D (∑ i ∈ s, f i) = ∑ i ∈ s, l.D (f i) := map_sum l.DAdd f s

theorem D_pde (j) (f) :
    l.D (pde j f) = pde j (l.D f) - ∑ k, pde j (l.vel k) * pde k f := by
  simp only [D_eq, along_sum, map_add, pde_dt, map_sum,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pde_mul, pde_comm k, add_sub_cancel_left]

def grad : Matrix (Fin 3) (Fin 3) (TrigonometricField a) :=
  Matrix.of fun i j => pde j (l.vel i)

theorem trace_grad : l.grad.trace = l.div := by
  rw [Matrix.trace, Fin.sum_univ_three]
  rfl

theorem bracket_eq (v : Arrow a) :
    l.bracket v = (fun i => l.D (v i)) - l.grad *ᵥ v := by
  funext i
  simp only [bracket, along_sum, Pi.sub_apply]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => mul_comm _ _)

theorem D_mulVec (M K : Matrix (Fin 3) (Fin 3) (TrigonometricField a))
    (h : ∀ i j, l.D (M i j) = K i j) (v : Arrow a) (i) :
    l.D ((M *ᵥ v) i) = (K *ᵥ v) i + (M *ᵥ (fun j => l.D (v j))) i := by
  simp only [Matrix.mulVec, dotProduct, D_sum, D_mul, h, Finset.sum_add_distrib]

theorem D_delta (m : Motion a) (f : TrigonometricField a) :
    l.D f - m.D f = along (l.vel - m.vel) f := by
  simp only [D_eq, add_sub_add_left_eq_sub, along_sum, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

lemma op_add (spin : Bool) (f g : TrigonometricField a) :
    l.op spin (f + g) = l.op spin f + l.op spin g := by
  rw [op, op, op, D_add]
  split
  · rw [mul_add, add_sub_add_comm]
  · simp only [sub_zero]

section
variable {l} {m : 𝓡 → Motion a} {f : 𝓡 → TrigonometricField a}

theorem disc_vel (hm : Disc m) : Disc (fun z => (m z).vel) :=
  Disc.pi (cases_fin_three hm.fst.fst hm.fst.snd hm.snd.fst)

theorem disc_D (hm : Disc m) (hf : Disc f) : Disc (fun z => (m z).D (f z)) :=
  (((hf.cmap _).add (hm.fst.fst.mul (hf.cmap _))).add
    (hm.fst.snd.mul (hf.cmap _))).add (hm.snd.fst.mul (hf.cmap _))

theorem disc_div (hm : Disc m) : Disc (fun z => (m z).div) :=
  ((hm.fst.fst.cmap _).add (hm.fst.snd.cmap _)).add (hm.snd.fst.cmap _)

theorem disc_op (spin) (hm : Disc m) (hf : Disc f) :
    Disc (fun z => (m z).op spin (f z)) := by
  apply (disc_D hm hf).sub
  split
  · exact (disc_div hm).mul hf
  · exact Disc.const _

end

/-! ## Densities -/

omit [Scale] in
theorem add_sum_three {A : Type*} [AddCommMonoid A] (x : A) (f : Fin 3 → A) :
    x + ∑ i, f i = x + f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three, ← add_assoc, ← add_assoc]

/-- Transport operator on densities. -/
def density : TrigonometricField a →+ TrigonometricField a :=
  l.DAdd + AddMonoidHom.mulLeft l.div

theorem density_div (f) : l.density f = l.D f + l.div * f := rfl

theorem density_mul (f g) :
    l.density (f * g) = l.density f * g + f * l.D g := by
  simp only [density_div, D_mul, add_mul, mul_assoc]
  exact add_right_comm ..

theorem density_eq (f) :
    l.density f = TrigonometricField.dt f + TrigonometricField.dz
      (f * l.u) + da (f * l.v) + dq (f * l.w) := by
  rw [density_div, mul_comm l.div, cont_expand_fld]
  rfl

theorem density_sum (f) :
    l.density f = TrigonometricField.dt f + ∑ i, pde i (f * l.vel i) := by
  rw [density_eq, add_sum_three]
  rfl

theorem density_pde (i f) :
    l.density (pde i f) = pde i (l.density f) - ∑ j, pde j (f * pde i (l.vel j)) := by
  simp only [density_sum, map_add, pde_dt, map_sum,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by
    simp only [pde_comm i j, pde_mul i, map_add, add_sub_cancel_right])

/-! ## Conjugation by the back frame -/

namespace Back

variable {l} {f : Back a}

section
variable (ho : ∀ i, l.D (f.B i) = -l.vel i)
include ho

theorem D_jac (i j) :
    l.D (f.jac i j) = (f.jac * -l.grad) i j := by
  have hd : l.D ((1 : Matrix _ _ (TrigonometricField a)) i j) = 0 := by
    rw [Matrix.one_apply]
    split
    · exact l.D_one
    · exact l.D_zero
  simp only [Back.jac, Matrix.add_apply, D_add, hd, zero_add, Matrix.of_apply, D_pde, ho,
    map_neg, mul_neg, add_mul, one_mul, Matrix.neg_apply, neg_add, sub_eq_add_neg]
  simp only [grad, Matrix.mul_apply, Matrix.of_apply]
  congr 2
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem D_det :
    l.D f.jac.det = -l.div * f.jac.det :=
  (der_det_mul l.DAdd l.D_mul _ _ (D_jac (f := f) ho)).trans (by rw [Matrix.trace_neg, trace_grad])

end

/-- By Jacobi's identity, agreement of `d` with inverse determinant
only needs checking once per trajectory. -/
theorem Moves.invariant (hf : f.Moves l) :
    l.D (f.d * f.jac.det) = 0 := by
  rw [D_mul, hf.volume, D_det hf.offset, neg_mul, mul_neg, mul_comm l.div f.d, mul_assoc,
    add_neg_cancel]

/-- Pullback conjugates vector transport with scalar transport component by component. -/
theorem Moves.pull_bracket (hf : f.Moves l) (v : Arrow a) (i) :
    f.pull (l.bracket v) i = l.D (f.pull v i) := by
  simp only [pull, bracket_eq, Matrix.mulVec_add, Pi.add_apply,
    D_mulVec _ _ _ (D_jac (f := f) hf.offset), ← Matrix.mulVec_mulVec,
    Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.neg_apply, sub_eq_add_neg]
  exact add_comm _ _

theorem Good.left (hf : f.Good l) : f.inv * f.jac = 1 := by
  rw [inv, smul_mul_assoc, Matrix.adjugate_mul, smul_smul, hf.det, one_smul]

theorem Good.right (hf : f.Good l) : f.jac * f.inv = 1 := by
  rw [inv, mul_smul_comm, Matrix.mul_adjugate, smul_smul, hf.det, one_smul]

theorem Good.pull_push (hf : f.Good l) (v) : f.pull (f.push v) = v := by
  rw [pull, push, Matrix.mulVec_mulVec, hf.right, Matrix.one_mulVec]

theorem Good.push_pull (hf : f.Good l) (v) : f.push (f.pull v) = v := by
  rw [push, pull, Matrix.mulVec_mulVec, hf.left, Matrix.one_mulVec]

theorem Good.bracket_push (hf : f.Good l) (v : Arrow a) :
    l.bracket (f.push v) = f.push (fun i => l.D (v i)) := by
  have h : f.pull (l.bracket (f.push v)) = (fun i => l.D (v i)) := by
    funext i; rw [hf.pull_bracket, hf.pull_push]
  rw [← h, hf.push_pull]

end Back
end Motion
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
