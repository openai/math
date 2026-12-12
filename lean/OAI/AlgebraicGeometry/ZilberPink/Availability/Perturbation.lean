module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.DeterminantCost

/-! Near-identity perturbations. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q : V → Prop} {i j : Type}
variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

structure Pert (p : V → Prop) (g : GL i K) : Prop where
  val : MaxEntry p (g.val - 1)
  back : MaxEntry p (g⁻¹.val - 1)

namespace Pert

variable {g h : GL i K} {k : GL j K}

lemma relax (a : Pert p g) (m : BoundLE p q) : Pert q g :=
  ⟨a.val.relax m,a.back.relax m⟩

lemma inv (a : Pert p g) : Pert p g⁻¹ := ⟨a.back,a.val⟩

lemma dual (a : Pert p g) : Pert p (glDual g) :=
  ⟨by simpa using a.back.transpose,by
    change MaxEntry p (g.valᵀ-1)
    simpa using a.val.transpose⟩

lemma one [AddCut p] : Pert p (1 : GL i K) := by
  constructor <;> simp <;> exact MaxEntry.zero

variable [Alcove q]

lemma both (a : Pert p g) (m : BoundLE p q) : Both q g :=
  ⟨by simpa using (a.val.relax m).add .one, by simpa using (a.back.relax m).add .one⟩

variable [AddCut p] [MulTo p q p]

omit [Alcove q] in
lemma of_both (a : MaxEntry p (g.val - 1)) (b : Both q g) : Pert p g :=
  ⟨a,by
    have t := (a.mul b.back).neg
    rwa [Matrix.sub_mul,g.mul_inv, Matrix.one_mul, neg_sub] at t⟩

lemma of_mist (a : MaxEntry p (g.val - 1)) (m : BoundLE p (Mist q)) : Pert p g :=
  of_both a (a.relax m).mist_both

lemma mul (a : Pert p g) (b : Pert p h) (m : BoundLE p q) : Pert p (g*h) :=
  of_both (by simpa [Matrix.sub_mul] using (a.val.mul (b.both m).val).add b.val)
    ((a.both m).mul (b.both m))

lemma tens (a : Pert p g) (b : Pert p k) (m : BoundLE p q) : Pert p (glTens (g,k)) := by
  apply of_both _ ((a.both m).tens (b.both m))
  change MaxEntry p (g.val ⊗ₖ k.val - 1)
  have c : MaxEntry p ((1 : Matrix i i K) ⊗ₖ (k.val - 1)) := fun _ _ =>
    (MaxEntry.one (p := q) _ _).mul' (b.val _ _)
  rw [← one_kronecker_one]
  convert (a.val.kron (b.both m).val).add c using 1
  ext
  simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, _root_.sub_mul, _root_.mul_sub, sub_add_sub_cancel]

lemma rel (d : MaxEntry p (g.val - h.val)) (a : Both q g) (b : Both q h) :
    Pert p (g * h⁻¹) :=
  of_both (by simpa only [Matrix.sub_mul,h.mul_inv,Units.val_mul] using d.mul b.back)
    (a.mul b.inv)

omit [Alcove q] in
lemma conj (a : Pert p g) (b : Both q h) :
    Pert p (h * g * h⁻¹) := by
  have t {g : GL i K} (a : Pert p g) : MaxEntry p ((h * g * h⁻¹).val - 1) := by
    simpa only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,h.mul_inv,Units.val_mul] using
      (b.val.mul' a.val).mul b.back
  exact ⟨t a,by rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← _root_.mul_assoc]; exact t a.inv⟩

end Pert
end OAI.AlgebraicGeometry.ZilberPink.Availability
