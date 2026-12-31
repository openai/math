module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Merge.Board

/-!
# A signed inequality for adjacent rectangles

Merge occupancies of two hot tensors sharing two points. Sign on
one shared marker makes the two ways both shared markers can be
occupied cancel. This allows taking the face where there is exactly
one shared pebble. We get a new rectangle times the shared edge,
with a sign twist.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

namespace Merge

abbrev R := Bool × Bool
abbrev Mark := Option Bool × Bool

def mid (j : Bool) : Mark := (none, j)
def out (i : R) : Mark := (some i.1, i.2)

def lhs : R → Mark
  | (false,h) => out (false,h)
  | (true,h) => mid h

def rhs : R → Mark
  | (false,h) => mid h
  | (true,h) => out (true,h)

/-- Negative count of shared markers with occupancy exactly one. -/
def z (A : Board Mark) : ℝ :=
  (if A (mid false) = 1 then -1 else 0) +
  if A (mid true) = 1 then -1 else 0

lemma z_mat (q : Mark → Point) :
    (mat q).fmt.LocalSum z := by
  have v i : (mat q).fmt.LocalSum (fun A => if A i = 1 then -1 else 0) :=
    .site (q i).1 (fun A B h => by
      rw [mat_fmt, Format.legs_eqAt] at h; rw [h i rfl])
  exact (v ..).add (v _)

lemma z_mixed (i j) : z (put (out i) (mid j)) = -1 := by
  cases j <;> simp [z, put, out, mid]

lemma z_pair (i j) : z (put (out i) (out j)) = 0 := by
  simp [z, put, out, mid]

lemma z_double (i) : z (put (mid i) (mid i)) = 0 := by
  cases i <;> simp [z, put, mid]

variable (K : Type) [Field K]

def flip (i : R) : Kˣ :=
  if i = (true,true) then -1 else 1

/-- Negative when rectangle lands on right and shared pebble on top. -/
def twist (a : R × Bool) : Kˣ :=
  if a.1.1 ∧ a.2 then -1 else 1

lemma zero_outside (A : Board Mark) (hz : z A ≠ -1) :
    stamp out mid (twist K) A = 0 := by
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    ite_eq_right (fun h => hz (by rw [← h, z_mixed]))

lemma through (A : Board Mark) (hz : z A ≠ 0) :
    stamp lhs rhs (fun i => flip K i.1) A = stamp out mid (twist K) A := by
  have pair (i j) (c : K) : atom (out i) (out j) A c = 0 :=
    ite_eq_right (fun h => hz (by rw [← h, z_pair]))
  have dbl (i) (c : K) : atom (mid i) (mid i) A c = 0 :=
    ite_eq_right (fun h => hz (by rw [← h, z_double]))
  simp [stamp, R, Fintype.sum_prod_type, lhs, rhs, flip, twist,
    atom_swap (mid _) (out _), atom_swap (mid true) (mid false), pair, dbl, atom_neg]
  abel

variable {K}

lemma shear (q : Mark → Point) (p : Fare K) :
    p.toll (pair q out mid) (twist K) ≤ p.W (q ∘ lhs) + p.W (q ∘ rhs) := by
  let t := stamp lhs rhs (fun i => flip K i.1)
  have face : {A | z A = -1}.indicator t = stamp out mid (twist K) := by
    funext A
    by_cases e : z A = -1
    · rw [Set.indicator_of_mem (by exact e)]
      exact through K A (by rw [e]; norm_num)
    · rw [Set.indicator_of_notMem (by exact e)]
      exact (zero_outside K A e).symm
  have hp : p.toll (pair q lhs rhs) (fun i => flip K i.1) =
      p.W (q ∘ lhs) + p.W (q ∘ rhs) := by
    rw [Fare.W, ← p.toll_eq_cost _ (flip K) ((q ∘ lhs) (true,true)).1]
    · unfold pair
      simpa only [Fare.W, Fare.cost, mul_one] using
        p.toll_prod (.hot (q ∘ lhs)) (.hot (q ∘ rhs)) (flip K) (fun _ => 1)
    · intro i j h
      simp only [flip, h _ rfl]
  have ho : Function.Injective out := by rintro ⟨_,_⟩ ⟨_,_⟩; simp [out]
  have hm : Function.Injective mid := by intro i j; simp [mid]
  rw [← hp, ← WithBot.coe_le_coe, ← stamp_eq q out mid ho hm
    (by simp [out,mid]), ← face]
  refine le_trans (p.sc.face_le t (mat q).valid (z_mat q) _ ?_) (stamp_le ..)
  intro A h
  by_contra! e
  exact h ((through K A (by linarith)).trans (zero_outside K A e.ne))

lemma shear_square (p : Fare K) (H V : Point) :
    p.toll ((Tape.hot (square (H+H) V)).prod (.hot (fun j => H + edge V j)))
      (twist K) ≤
      2 * p.W (square H V) + H.2 := by
  let q : Mark → Point
    | (none,j) => H + edge V j
    | (some i,j) => square (H+H) V (i,j)
  have l : q ∘ lhs = square H V := by
    funext ⟨i,j⟩
    cases i <;> rfl
  have r : q ∘ rhs = fun i => H + square H V i := by
    funext ⟨i,j⟩
    cases i <;> simp [rhs, q, mid, out, square, edge, add_assoc]
  have h := shear q p
  rw [l, r, p.W_translate, ← add_assoc, ← two_mul] at h
  exact h

end Merge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
