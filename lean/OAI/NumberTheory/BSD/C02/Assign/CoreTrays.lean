module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Defs
public import OAI.NumberTheory.BSD.C02.Fence.Slots
public import OAI.NumberTheory.BSD.C02.Win.Defs
import OAI.NumberTheory.BSD.C02.Win.Matrix

/-!
# Direct sums and copy action in the algebraic core

* `Change.mix`: action on rational copies.
* `Slot.Tree`: syntax for a finite nonempty slot via unit, binary sums and
  permutations.
* `WOps.stackTree` and `WOps.stack`: stack via this syntax.

We set up the operations of `RowWeb.TrayData` here.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Filter
universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K] (a : Atmos I K) [a.Air] {C : Catalog S}

open scoped Classical in
public theorem Atmos.weighM_rat (L M : Slot) (g : Matrix L M ℚ) :
    a.WeighM (fun _ => g.map (Rat.castHom K)) 0 := by
  intro d hd
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  exact Atmos.Air.rat (a := a) (g i j) d hd

@[expose] public section

namespace Mat

/-- Rational matrix on fixed rows. -/
def ofRat (L M : Slot) (g : Matrix L M ℚ) : Mat a L.row M.row :=
  ⟨fun _ => g.map (Rat.castHom K), 0, a.weighM_rat L M g⟩

theorem integral_ofRat (L M : Slot) (g : Matrix L M ℚ) : (ofRat a L M g).Integral :=
  a.weighM_rat L M g

theorem ofRat_apply (L M : Slot) (g : Matrix L M ℚ) (i : I) :
    ofRat a L M g i = g.map (Rat.castHom K) := rfl

theorem ofRat_mul (L M N : Slot) (g : Matrix L M ℚ) (h : Matrix M N ℚ) :
    ofRat a L N (g * h) = ofRat a L M g * ofRat a M N h :=
  Mat.ext fun _ => Matrix.map_mul (f := Rat.castHom K)

theorem ofRat_one (L : Slot) [DecidableEq L] : ofRat a L L 1 = 1 := by
  ext i m n
  simp only [ofRat_apply, Matrix.map_apply, Matrix.one_apply, Mat.one_apply]
  split_ifs <;> simp

end Mat

namespace Change

open scoped Classical

/-- Row change acting on a slot by a rational automorphism. -/
def ofGLQ (L : Slot) (g : L.GLQ) : Change a L.row L.row where
  hom := .ofRat a L L (Win.mat L.slots g)
  inv := .ofRat a L L (Win.mat L.slots g.symm)
  hom_inv := by rw [← Mat.ofRat_mul, Win.mat_mul_symm, Mat.ofRat_one]
  inv_hom := by rw [← Mat.ofRat_mul, Win.mat_symm_mul, Mat.ofRat_one]

theorem integral_ofGLQ (L : Slot) (g : L.GLQ) : (ofGLQ a L g).Integral :=
  ⟨Mat.integral_ofRat a L L _, Mat.integral_ofRat a L L _⟩

/-- Mix the outer slot, leaving the inner row unchanged. -/
def mix (L : Slot) (A : Row I) (g : L.GLQ) : Change a (L.row * A) (L.row * A) :=
  (ofGLQ a L g).prod (refl a A)

theorem integral_mix (L : Slot) (A : Row I) (g : L.GLQ) : (mix a L A g).Integral :=
  ⟨(integral_ofGLQ a L g).1.kron Mat.integral_one, (integral_ofGLQ a L g).2.kron Mat.integral_one⟩

end Change

namespace Slot

/-- An expression building a slot by binary sums and permutations. -/
inductive Tree : Slot → Type 1 where
  | one : Tree 1
  | add {L M : Slot} : Tree L → Tree M → Tree (L+M)
  | via {L M : Slot} (p : L ≃ M) : Tree L → Tree M

instance (L : Slot) : Nonempty (Tree L) := by
  have make (n : ℕ) : ∃ M : Slot, Fintype.card M = n+1 ∧ Nonempty (Tree M) := by
    induction n with
    | zero => exact ⟨1, Slot.card_one, .intro .one⟩
    | succ n ih =>
      obtain ⟨M,h,⟨T⟩⟩ := ih
      exact ⟨M+1, by simp [h], .intro (.add T .one)⟩
  have h := Fintype.card_pos (α := L)
  obtain ⟨M,hM,⟨T⟩⟩ := make (Fintype.card L - 1)
  exact .intro (.via (Fintype.equivOfCardEq (by omega)) T)

/-- Fixed construction of any slot. -/
def tree (L : Slot) : Tree L := Classical.ofNonempty

end Slot

namespace WOps

variable {a} (W : WOps a C) {R : Rack C} {A : Row I}

/-- Stack a menu of points using a given tree of the slot. -/
def stackTree : (L : Slot) → L.Tree → (L → W R A) → W R (L.row * A)
  | _, .one, x => W.perm (Row.unitProd A).symm (x ())
  | _, @Slot.Tree.add L M T U, x =>
    W.perm (Row.sumProd L.row M.row A).symm
      (W.sum ((Row.Match.const L M).mul_right A)
        (stackTree L T (fun i => x (Sum.inl i)))
        (stackTree M U (fun j => x (Sum.inr j))))
  | _, @Slot.Tree.via L M p T, x =>
    W.perm (.prod (show L.row.Iso M.row from fun _ => p) (.refl A))
      (stackTree L T (fun i => x (p i)))

/-- Stack using a fixed choice of tree. -/
def stack (L : Slot) (x : L → W R A) : W R (L.row * A) :=
  W.stackTree L L.tree x

end WOps
end
end OAI.NumberTheory.BSD.C02
