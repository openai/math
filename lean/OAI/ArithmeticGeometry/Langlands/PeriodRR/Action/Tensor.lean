module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Action.Cocycle
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Tensor operations on cocycles

Duals and tensor products; the BK input for the rectangular Hom case.
Also, tensoring with a trivialized factor doesn't affect potential triviality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix Filter
open scoped Kronecker

variable {K G : Type} [Field K] {P : Pair K}

namespace Action

variable {D : Action P G} {g : G}
variable {i j : Type} [Fintype i] [Fintype j]
variable {c : G → Matrix i i K} {d : G → Matrix j j K}

def tensor (c : G → Matrix i i K) (d : G → Matrix j j K)
    (g : G) : Matrix (i × j) (i × j) K := c g ⊗ₖ d g

section

variable {k l : Type} [Fintype k] [Fintype l]
variable {a : G → Matrix k k K} {b : G → Matrix l l K}

theorem Arrow.tensor {X : Matrix j i K} {Y : Matrix l k K}
    (hx : D.Arrow g c d X) (hy : D.Arrow g a b Y) :
    D.Arrow g (tensor c a) (tensor d b) (X ⊗ₖ Y) := by
  rw [Arrow, tensor_map, Action.tensor, Action.tensor, tensor_mul, tensor_mul, hx.eq, hy.eq]

end

variable [DecidableEq i] [DecidableEq j]

omit [Fintype i] [Fintype j] in
theorem tensor_one :
    tensor (1 : G → Matrix i i K) (1 : G → Matrix j j K) = 1 :=
  funext fun _ => one_kronecker_one

theorem Framed.tensor (hc : D.Framed c) (hd : D.Framed d) :
    D.Framed (tensor c d) := by
  obtain ⟨T,ht,hc⟩ := hc
  obtain ⟨U,hu,hd⟩ := hd
  refine ⟨T ⊗ₖ U, .of_right (Y := T⁻¹ ⊗ₖ U⁻¹) ?_, fun g => by
    rw [← tensor_one]; exact (hc g).tensor (hd g)⟩
  rw [tensor_mul, ht.mul_inv, hu.mul_inv, one_kronecker_one]

theorem Potential.tensor (hc : D.Potential c) (hd : D.Potential d) :
    D.Potential (tensor c d) := by
  obtain ⟨k, _, _, x,y,hx,hy,u,h⟩ := hc
  obtain ⟨l, _, _, a,b,ha,hb,v,h'⟩ := hd
  refine ⟨k × l, inferInstance, inferInstance, _, _, hx.tensor ha, hy.tensor hb, ?_, ?_⟩
  · rw [tensor_mul, u, v, one_kronecker_one]
  · rw [← tensor_one]
    exact (h.and h').mono fun _ hh => ⟨hh.1.1.tensor hh.2.1, hh.1.2.tensor hh.2.2⟩

def dual (c : G → Matrix i i K) (g : G) : Matrix i i K := (c g)⁻¹ᵀ

theorem dual_one : dual (1 : G → Matrix i i K) = 1 := by
  funext g
  simp [dual]

theorem Arrow.dual {X : Matrix j i K}
    (hx : D.Arrow g c d X) (hc : UnitMat (c g)) (hd : UnitMat (d g)) :
    D.Arrow g (dual d) (dual c) Xᵀ := by
  have e : (d g)⁻¹ * X = X.map (D.σ g) * (c g)⁻¹ := by
    apply hc.cancel_right
    rw [hc.inv_mul_right, Matrix.mul_assoc, hx.eq, hd.inv_mul_left]
  have := congrArg Matrix.transpose e
  rw [transpose_mul, transpose_mul] at this
  exact this

theorem Framed.dual (h : D.Framed c) : D.Framed (dual c) := by
  obtain ⟨T,ht,h'⟩ := h
  have hu := Framed.unit (D := D) ⟨T,ht,h'⟩
  refine ⟨_, ht.inv.transpose, fun g => ?_⟩
  rw [← dual_one]
  exact ((h' g).inv ht).dual .one (hu g)

theorem Potential.dual (hp : D.Potential c) (hf : D.Framed c) : D.Potential (dual c) := by
  obtain ⟨k, _, _, x,y,hx,hy,u,h⟩ := hp
  refine ⟨k, inferInstance, inferInstance, _, _, hy.transpose, hx.transpose, ?_, ?_⟩
  · rw [← transpose_mul, u, transpose_one]
  · rw [← dual_one]
    exact h.mono fun g hh => ⟨hh.2.dual (hf.unit g) .one, hh.1.dual .one (hf.unit g)⟩

/-- Off-diagonal coboundary. -/
def boundary (D : Action P G) (c : G → Matrix i i K) (d : G → Matrix j j K)
    (z : Matrix i j K) (g : G) : Matrix i j K :=
  c g * z.map (D.σ g) - z * d g

/-- Hom version of the BK input. -/
theorem Laws.hom (L : D.Laws)
    (hc : ∀ g, Lives (P.A ⊓ P.O) (c g)) (fc : D.Framed c) (pc : D.Potential c)
    (hd : ∀ g, Lives (P.A ⊓ P.O) (d g)) (fd : D.Framed d) (pd : D.Potential d)
    (z : Matrix i j K) (hz : ∀ g, Lives (P.A ⊓ P.O) (D.boundary c d z g)) :
    ∃ w, Lives D.S w ∧ D.boundary c d w = D.boundary c d z := by
  let e := tensor (dual d) c
  have hi (g) : Lives (P.A ⊓ P.O) (d g)⁻¹ := by
    have ht := (hd g).det
    exact (hd g).inv (P.constants ht.1 ht.2)
  have he (g) : Lives (P.A ⊓ P.O) (e g) :=
    (hi g).transpose.tensor (hc g)
  have hb (x : Matrix i j K) (g) :
      e g *ᵥ (D.σ g ∘ x.vec) - x.vec =
        (D.boundary c d x g * (d g)⁻¹).vec := by
    unfold e
    rw [tensor, dual, ← vec_map, kronecker_mulVec_vec, transpose_transpose,
      boundary, Matrix.sub_mul, (fd.unit g).mul_inv_right, vec_sub]
  obtain ⟨w,hw,h⟩ := L.bk he (fd.dual.tensor fc) ((pd.dual fd).tensor pc) z.vec (by
    intro g t
    rw [hb]
    exact ((hz g).mul (hi g)) t.2 t.1)
  obtain ⟨w,rfl⟩ := vec_bijective.2 w
  refine ⟨w, fun a b => hw (b,a), ?_⟩
  funext g
  specialize h g
  rw [hb, hb, vec_inj] at h
  exact (fd.unit g).inv.cancel_right h

private theorem potential_tensor_one (hp : D.Potential (tensor c (1 : G → Matrix j j K)))
    (a : j) : D.Potential c := by
  let X : Matrix i (i × j) K :=
    Matrix.of fun r z => if a = z.2 then (1 : Matrix i i K) r z.1 else 0
  have hx : Lives D.S X := by
    intro r z
    simp only [X, of_apply]
    split
    · exact Lives.one r _
    · exact D.S.zero_mem
  refine hp.retract hx hx.transpose ?_ ?_ ?_
  · ext
    simp [X, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · intro g
    ext r ⟨s,t⟩
    simp [X, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, tensor]
    split <;> simp [apply_ite (D.σ g)]
  · intro g
    ext ⟨r,t⟩ s
    simp [X, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, tensor]
    split <;> simp [apply_ite (D.σ g)]

theorem potential_tensor [Nonempty j] (hp : D.Potential (tensor c d))
    {M} (hm : GoodMat D.S M) (h : ∀ g, D.Arrow g d 1 M) :
    D.Potential c := by
  refine potential_tensor_one (j := j) (hp.transport ?_) (Classical.arbitrary j)
  let U : Matrix i i K := 1
  refine ⟨U ⊗ₖ M, U ⊗ₖ M⁻¹, Lives.one.tensor hm.lives, Lives.one.tensor hm.lives_inv,
    ?_, ?_, fun g => Arrow.id.tensor (h g)⟩
  · unfold U
    rw [tensor_mul, hm.unit.mul_inv, mul_one, one_kronecker_one]
  · unfold U
    rw [tensor_mul, hm.unit.inv_mul, mul_one, one_kronecker_one]

end Action
end OAI.ArithmeticGeometry.Langlands.PeriodRR
