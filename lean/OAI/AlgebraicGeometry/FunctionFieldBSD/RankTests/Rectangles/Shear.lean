module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Rectangles.Strip

/-!
# Shear lower bound by three-fold composition
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Rectangle
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Kronecker

open OAI.NumberTheory.Transcendence.MatrixApprox

variable (k) (G : Type) [AddCommGroup G]

/-- Add Alice's symbol to Bob's register. -/
def shear : Matrix (G × G) (G × G) k := basisMap k fun x => (x.1, x.1 + x.2)

def back : Matrix (G × G) (G × G) k := basisMap k fun x => (x.2 + x.1, x.2)

variable [Fintype G]

lemma triplet (h2 : ∀ g : G, g + g = 0) :
    shear k G * back k G * shear k G = basisMap k Prod.swap := by
  unfold shear back
  rw [← basisMap_comp, ← basisMap_comp]
  congr 1
  funext ⟨x,y⟩
  change (x+y+x, x+y+x+(x+y)) = (y,x)
  rw [add_right_comm x y x, h2, zero_add, add_comm x y, ← add_assoc, h2, zero_add]

lemma cost_back (p : Price k Plane) (a b u v : Plane) :
    cost p (pair a b) (pair u v) (back k G) =
      cost p (pair b a) (pair v u) (shear k G) := by
  classical
  refine cost_reindex _ _ _ _ _ _ _ (Equiv.prodComm ..) (Equiv.prodComm ..)
    (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ _ _ h => ⟨h.2,h.1⟩) ?_
  rintro ⟨x,y⟩ ⟨z,t⟩
  simp [back,shear,basisMap_apply,and_comm]


lemma cost_swap (p : Price k Plane) (a b u v : Plane) :
    cost p (pair a b) (pair u v) (basisMap k (Prod.swap : G × G → _)) =
      p.d a v * bits G + p.d b u * bits G := by
  classical
  rw [← cost_pair_one]
  refine cost_reindex _ _ _ _ _ _ _ (Equiv.refl _) (Equiv.prodComm ..)
    (fun _ _ _ h => h) (fun _ _ _ h => ⟨h.2,h.1⟩) ?_
  intro i j
  rw [basisMap_apply, Matrix.one_apply]
  rfl

lemma shear_hard [Prices.Existence] [Fact (ringChar k).Prime]
    (h2 : ∀ g : G, g + g = 0) (hG : 1000 ≤ bits G)
    (cheap : ∀ s : Strip k G, s.excess (shear k G) ≤ 25) : False := by
  obtain ⟨p,hp⟩ := Prices.Existence.plane k (ringChar k)
  let d := √(1000 / bits G)
  have pos : 0 < bits G := by linarith
  have hd : d^2 * bits G = 1000 := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ pos.ne']
  have hd' : d^2 ≤ 1 := (mul_le_mul_iff_left₀ pos).mp (by linarith)
  let z (x y v : ℝ) : Layout Plane (G × G) := pair (pt x y) (pt x v)
  let zf x := z x d 0
  let bound := 25 + 3 * (bits G + bits G)
  have forward (l r : ℝ) (len : r - l = 3) :
      cost p (zf r) (zf l) (shear k G) ≤ bound :=
    sub_le_iff_le_add.mp (cheap ⟨p,hp,l,r,d,0,len,by simpa using hd',by simpa using hd⟩)
  have backward : cost p (zf 6) (zf 3) (back k G) ≤ bound := by
    rw [cost_back]
    exact sub_le_iff_le_add.mp (cheap ⟨p,hp,3,6,0,d,by norm_num,by simpa using hd',by simpa using hd⟩)
  have through : cost p (zf 9) (zf 0) (basisMap k Prod.swap) ≤ bound + bound + bound := by
    rw [← triplet k G h2]
    exact (cost_mul _ _ _ (zf 3) ..).trans (add_le_add
      ((cost_mul _ _ _ (zf 6) ..).trans (add_le_add (forward _ _ (by norm_num)) backward))
      (forward _ _ (by norm_num)))
  rw [cost_swap, hp, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq] at through
  simp [pt,Fin.sum_univ_two,Real.dist_eq,sq_abs,bound] at through
  have : 9 + d^2/20 ≤ √((9:ℝ)^2 + d^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hd' (sq_nonneg d), sq_nonneg d])
  have low := mul_le_mul_of_nonneg_right this pos.le
  have : (25:ℝ) ≤ 0 := by linear_combination through + 2*low - hd/10
  norm_num at this

end Rectangle
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
