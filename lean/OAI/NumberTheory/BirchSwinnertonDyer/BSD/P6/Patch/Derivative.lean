module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker

/-! Horizontal derivative of a Plücker coordinate at a forced row.
Used for singular descent. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
open Matrix

variable {R : Type} [CommRing R] {I J U : Type} [Fintype I] [Fintype J]

section Block
variable {L : Type} [Fintype L]

/-- Trade top rows after a lower-low-rank update by the old top rows. -/
private theorem turn_trade [DecidableEq L]
    (D : Matrix I J R) (T F : Matrix L J R) (K : Matrix I L R)
    (X : Matrix L L R) (A : Matrix L I R)
    (h : X * F - A * (D + K * T) = T) :
    turn (fromRows T D) = X.det * turn (fromRows F (D + K * T)) := by
  classical
  have e : fromBlocks X (-A) 0 1 * fromRows F (D + K * T) =
      fromBlocks 1 0 K 1 * fromRows T D := by
    rw [fromBlocks_mul_fromRows, fromBlocks_mul_fromRows]
    rw [sub_eq_add_neg] at h
    simp [h, add_comm]
  have b := congrArg turn e
  rw [turn_mul_left, turn_mul_left, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] at b
  simpa using b.symm

end Block

namespace Screen

variable (S : Screen R U)

section Bend
variable {L : Type} [Fintype L]

/-- Update the equations via low rank from sightings at t. -/
@[instance_reducible]
def bend (t : L → U) (K : Matrix S.Row L R) : Screen R U where
  Row := S.Row
  Col := S.Col
  D := S.D + K * S.read.submatrix t id
  read := S.read
  detect := by
    intro M _ _ x hx h
    apply S.detect _ _ h
    have : act (S.read.submatrix t id) x = 0 := funext fun i => congrFun h (t i)
    rwa [add_act, mul_act, this, act_zero, add_zero] at hx

variable (t f : L → U) (K : Matrix S.Row L R)
  (X : Matrix L L R) (A : Matrix L S.Row R)

private theorem psi_bend [DecidableEq L]
    (h : X * S.read.submatrix f id - A * (S.bend t K).D = S.read.submatrix t id) :
    S.psi t = X.det * (S.bend t K).psi f :=
  turn_trade S.D _ _ K X A h

end Bend

section Scalar

variable (X : R)

private def rel (f : U) (a : S.Row → R) : Prop :=
  a ᵥ* S.D = X • (S.read f)

private theorem has_rel (f : U)
    (law : ∀ {M : Type} [AddCommGroup M] [Module R M] (y : U → M),
      S.Accepts y → X • y f = 0) :
    ∃ a, S.rel X f a := by
  unfold rel
  rw [← mem_rowMod_vecMul, mem_rowMod_iff]
  intro M _ _ x hx
  rw [smul_bill]
  exact law _ (S.accepts_read hx)

private theorem fill {a : I → R} (h : ∃ i, IsUnit (a i)) (r : R) :
    ∃ k, dotProduct a k = r := by
  classical
  obtain ⟨i,h⟩ := h
  obtain ⟨z,hz⟩ := h.dvd (a:=r)
  exact ⟨Pi.single i z, by rw [dotProduct_single,hz]⟩

private theorem unimodular (f : U)
    (law : ∀ {M : Type} [AddCommGroup M] [Module R M] (y : U → M),
      S.Accepts y → X • y f = 0)
    {K : Type} [Field K] (π : R →+* K) [IsLocalHom π] (onto : Function.Surjective π)
    (simple : X ∉ RingHom.ker π ^ 2) {z : U → K}
    (res : (S.map π).Accepts z) (hf : z f ≠ 0) :
    ∃ a, S.rel X f a ∧ ∃ i, IsUnit (a i) := by
  obtain ⟨a,r⟩ := S.has_rel X f (fun y => law y)
  refine ⟨a,r,?_⟩
  by_contra! nu
  obtain ⟨v,d,e⟩ := res
  choose x hx using fun j => onto (v j)
  have eq : π ∘ x = v := funext hx
  have q (u : U) : π (bill (S.read u) x) = z u := by
    rw [← act_apply,act_eq,π.map_mulVec,eq]
    exact congrFun e u
  have w : IsUnit (bill (S.read f) x) := by
    apply isUnit_of_map_unit π
    rw [q]
    exact isUnit_iff_ne_zero.mpr hf
  apply simple
  unfold rel at r
  rw [← Ideal.unit_mul_mem_iff_mem _ w, mul_comm, ← smul_eq_mul, ← smul_bill,
    ← r, vecMul_bill, bill, pow_two]
  refine Submodule.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ ?_
  · by_contra p
    exact nu i (isUnit_of_map_unit π _ (isUnit_iff_ne_zero.mpr p))
  · rw [RingHom.mem_ker,act_eq,π.map_mulVec,eq]
    exact congrFun d i

variable {L : Type} [Fintype L]

/-- Bend at a forced row, so that mute readings at t still satisfy the system.
No sign: arrange the rank-one row update for exact derivative compatibility.
The residual solution and simplicity of X detect that the row relation is
unimodular. -/
theorem derivative (t f : L → U) (l : L) (he : ∀ i ≠ l, t i = f i)
    (s : S.Size (Fintype.card L))
    (law : ∀ {M : Type} [AddCommGroup M] [Module R M] (y : U → M),
      S.Accepts y → X • y (f l) = 0)
    {k : Type} [Field k] (π : R →+* k) [IsLocalHom π] (onto : Function.Surjective π)
    (simple : X ∉ RingHom.ker π ^ 2) {z : U → k}
    (res : (S.map π).Accepts z) (hf : z (f l) ≠ 0) :
    ∃ T : Screen R U, T.Size (Fintype.card L) ∧
      (∀ {M : Type} [AddCommGroup M] [Module R M] (y : U → M),
        S.Accepts y → y (t l) = 0 → T.Accepts y) ∧
      S.psi t = X * T.psi f := by
  classical
  obtain ⟨a,r,unit⟩ := S.unimodular X (f l) law π onto simple res hf
  obtain ⟨b,hb⟩ := fill unit (-1)
  let K : Matrix S.Row L R := of fun i => Pi.single l (b i)
  let A : Matrix L S.Row R := of (Pi.single l a)
  let P : Matrix L L R := diagonal fun i => if i = l then X else 1
  refine ⟨S.bend t K,s,?_,?_⟩
  · rintro M _ _ _ ⟨x,hx,rfl⟩ hz
    refine ⟨x,?_,rfl⟩
    change act (S.D + K * S.read.submatrix t id) x = _
    rw [add_act,mul_act,hx,zero_add]
    have : act (S.read.submatrix t id) x l = 0 := hz
    ext i
    rw [act_apply, show K i = Pi.single l (b i) from rfl, single_bill,this,smul_zero]
    rfl
  · rw [S.psi_bend t f K P A]
    · simp [P]
    change _ - A * (S.D + K * S.read.submatrix t id) = _
    have ak : A * K = Matrix.single l l (-1) := by
      ext i j
      rw [← hb]
      by_cases hi : i = l <;> by_cases hj : j = l <;>
        simp [mul_apply, A, K, hi, hj, dotProduct, Matrix.single,
          show l = i ↔ i = l from eq_comm, show l = j ↔ j = l from eq_comm]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ak]
    ext i j
    have ad : (A * S.D) i j = if i = l then X * S.read (f l) j else 0 := by
      split
      · subst i
        rw [mul_apply,show A l = a by ext; simp [A]]
        exact congrFun r j
      · rename_i h; simp [mul_apply,A,h]
    rw [Matrix.sub_apply, Matrix.add_apply, ad]
    by_cases hi : i = l <;> simp [P,hi]
    rw [he i hi]

end Scalar

end Screen

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
