module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Degree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.AbsDegree

/-!
# Absolute degree via places
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Base
variable (B : Base)

lemma V.deg_pointDegree {B : Base} (v : B.V) :
    v.deg = B.deg * B.π.pointDegree v.x := v.deg_finrank

/-- Order of the meromorphic section given by `a` in the generic frame. -/
def order (L : B.X.Line) (a : B.K) (v : B.V) : ℤ :=
  B.X.ord (L.fiberValue v.x a) v.x

def primeEquiv : B.V ≃ B.X.PrimeDiv where
  toFun v := ⟨v.x, v.coheight⟩
  invFun p := ⟨p, closure_subset_iff_isClosed.mp (by
    intro x hx
    have h := specializes_iff_mem_closure.mpr hx
    exact (h.antisymm (p.isMin B.krullDim_eq_one.le h)).eq.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma finite_support_order (L : B.X.Line) (a : B.K) :
    (Function.support (B.order L a)).Finite := by
  have : AlgebraicGeometry.IsNoetherian B.X := {}
  exact (L.divisor a).hasFiniteSupport.preimage B.primeEquiv.injective.injOn

theorem absDeg_eq (L : B.X.Line) (a : B.K) (ha : a ≠ 0) :
    B.absDeg (B.X.pic L) = ∑ᶠ v, v.deg * B.order L a v := by
  have : AlgebraicGeometry.IsNoetherian B.X := {}
  have h : L.degree B.π = ∑ᶠ p, L.divisor a p * B.π.pointDegree p := by
    rw [L.degree_eq_sum B.π B.krullDim_eq_one.le B.π.isRegularLocalRing ha]
    exact (finsum_eq_sum_of_support_subset _ (by
      intro p hp
      exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp))).symm
  rw [absDeg,Scheme.Pic.degree_pic,h, ← finsum_comp_equiv B.primeEquiv,mul_finsum]
  apply finsum_congr
  intro v
  rw [V.deg_pointDegree,Nat.cast_mul,mul_assoc,mul_comm _ (B.order ..)]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
