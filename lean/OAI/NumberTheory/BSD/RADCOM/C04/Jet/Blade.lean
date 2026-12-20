module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Slot
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowCut

/-!
# Single-axis matrix action and prefix projections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

namespace Slot

variable {R : Type*} [CommRing R]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : Slot ι) (i : ι)

abbrev Op (R : Type*) := Matrix (Fin (s.deg i)) (Fin (s.deg i)) R

/-- Matrix action on a single axis. -/
def blade (A : s.Op i R) : Matrix s.idx s.idx R :=
  s.prod (Function.update (fun _ => 1) i A)

lemma prod_mul_blade (J : s.Ops R) (A : s.Op i R) :
    s.prod J * s.blade i A = s.prod (Function.update J i (J i * A)) := by
  rw [blade, ← prod_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

lemma blade_one : s.blade i (R := R) 1 = 1 := by
  rw [blade, Function.update_eq_self, prod_one]

lemma blade_mul (A B : s.Op i R) :
    s.blade i (A * B) = s.blade i A * s.blade i B := by
  rw [blade, blade, prod_mul_blade, Function.update_self, Function.update_idem]

lemma prod_update (J : s.Ops R) (A : s.Op i R) (x y : s.idx) :
    s.prod (Function.update J i A) x y =
      if x.1 = y.1 then A (x.2 i) (y.2 i) * ∏ j ∈ Finset.univ.erase i, J j (x.2 j) (y.2 j)
      else 0 := by
  rw [prod_apply]
  split
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rfl

lemma prod_expand (J : s.Ops R) (x y : s.idx) :
    s.prod J x y =
      if x.1 = y.1 then J i (x.2 i) (y.2 i) * ∏ j ∈ Finset.univ.erase i, J j (x.2 j) (y.2 j)
      else 0 := by
  simpa using s.prod_update i J (J i) x y

lemma blade_apply (A : s.Op i R) (x y : s.idx) :
    s.blade i A x y =
      if x.1 = y.1 ∧ ∀ j, j ≠ i → x.2 j = y.2 j then A (x.2 i) (y.2 i) else 0 := by
  simp [blade, prod_update, Matrix.one_apply, Finset.prod_ite_zero, ite_and]

lemma blade_zero : s.blade i (R := R) 0 = 0 := by ext; simp [blade_apply]

lemma blade_add (A B : s.Op i R) :
    s.blade i (A + B) = s.blade i A + s.blade i B := by
  ext; simp only [blade_apply, Matrix.add_apply]; split <;> simp

lemma blade_sub (A B : s.Op i R) :
    s.blade i (A - B) = s.blade i A - s.blade i B := by
  ext; simp only [blade_apply, Matrix.sub_apply]; split <;> simp

lemma blade_smul (a : R) (A : s.Op i R) :
    s.blade i (a • A) = a • s.blade i A := by
  ext; simp only [blade_apply, Matrix.smul_apply]; split <;> simp

lemma prod_blade_entry (J : s.Ops R) (A : s.Op i R) (x y : s.idx) (z : R)
    (h : (J i * A) (x.2 i) (y.2 i) = z * J i (x.2 i) (y.2 i)) :
    (s.prod J * s.blade i A) x y = z * s.prod J x y := by
  rw [prod_mul_blade, prod_update, h, prod_expand s i]
  split
  · exact mul_assoc ..
  · exact (mul_zero _).symm

end Slot

section Stack

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
variable {n : ℕ} (r : κ → ℕ) (J : κ → Matrix (Fin n) (Fin n) R)
variable (B : Matrix (Fin n) ((i : κ) × Fin (r i)) R)

/-- Convert a right inverse of the stacked prefixes to projection operators. -/
def stackProj (k : κ) : Matrix (Fin n) (Fin n) R :=
  B * Matrix.of (fun x y => (if x.1 = k then stackRows r J x y else 0))

lemma stackProj_entry (hb : stackRows r J * B = 1) (k i : κ) (x y : Fin n)
    (hx : x.val < r i) :
    (J i * stackProj r J B k) x y = (if i = k then 1 else 0) * J i x y := by
  have h : stackRows r (fun i => J i * stackProj r J B k) =
      Matrix.of (fun t y => (if t.1 = k then stackRows r J t y else 0)) := by
    rw [← stackRows_mul, stackProj, ← Matrix.mul_assoc, hb, Matrix.one_mul]
  have := congrFun (congrFun h ⟨i, ⟨x.val, hx⟩⟩) y
  simpa [stackRows_apply, cutRows_apply] using this

end Stack

end OAI.NumberTheory.BSD.RADCOM.Jet
