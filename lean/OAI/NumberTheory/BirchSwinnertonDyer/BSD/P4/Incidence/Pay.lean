module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# Cost of imposing a cut

Measured at a degree; can optionally make an exact change of category
before measuring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot
open scoped ENNReal

variable {T C A : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  [Category* A] [Abelian A] [LengthInf A]
variable (Q : C ⥤ A) (F : T ⥤ C)

def size (ps : List (Cut T)) (d : T) : ℝ≥0∞ :=
  elen (Q.obj ((QSlot F ps).obj d))

def fee (ps : List (Cut T)) (d : T) (a : Cut T) : ℝ≥0∞ :=
  erk (Q.map (inc (QSlot F ps) a d))

variable {ps qs : List (Cut T)} {a b g : Cut T}


lemma size_res (h : ∀ p ∈ ps, Killed (QSlot F qs) p)
    (h' : ∀ q ∈ qs, Killed (QSlot F ps) q) (d : T) :
    size Q F ps d = size Q F qs d :=
  elen_iso (Q.mapIso ((resIso F _ _ h h').app d))

variable [PreservesFiniteColimits Q]

omit [Abelian C] in
private lemma res_fee_eq {G H : T ⥤ C} (r : G ⟶ H) [∀ x, Epi (r.app x)]
    (d : T) (a : Cut T) :
    erk (Q.map (inc G a d) ≫ Q.map (r.app d)) = erk (Q.map (inc H a d)) := by
  rw [← Q.map_comp, inc, r.naturality, Q.map_comp, erk_epi_comp]

lemma fee_res (h : ∀ p ∈ ps, Killed (QSlot F qs) p)
    (d : T) (a : Cut T) :
    fee Q F qs d a ≤ fee Q F ps d a := by
  rw [fee, ← res_fee_eq Q (res F ps qs h)]
  exact erk_comp_le_left ..

variable [PreservesFiniteLimits Q]

lemma fee_add_size (ps : List (Cut T)) (d : T) (a : Cut T) :
    fee Q F ps d a + size Q F (a::ps) d = size Q F ps d := by
  rw [fee,size]
  erw [← erk_of_epi (Q.map ((π (QSlot F ps) [a]).app d))]
  exact erk_add_erk ((exact_π_app _ _ _).map Q).exact

private lemma elen_ker {S : ShortComplex A} (h : S.Exact) :
    elen (kernel S.g) = erk S.f := by
  rw [← esize_kernelSubobject, ← S.exact_iff_image_eq_kernel.mp h, esize_imageSubobject]

lemma fee_step (ps : List (Cut T)) (d : T) (a b : Cut T) :
    fee Q F ps d a ≤ fee Q F (b::ps) d a + fee Q F ps d b := by
  refine (erk_le_erk_comp_add_elen_kernel _ (Q.map ((π (QSlot F ps) [b]).app d))).trans ?_
  rw [res_fee_eq]
  exact (congrArg (_+·) (elen_ker ((exact_π_app _ _ _).map Q).exact)).le

lemma fee_le (h : Killed (QSlot F (a::b::ps)) g) (d : T) :
    fee Q F ps d g ≤ fee Q F ps d a + fee Q F ps d b := by
  refine (fee_step Q F _ d g b).trans (add_le_add ?_ le_rfl)
  refine (fee_step Q F _ d g a).trans ?_
  rw [fee, h d, Q.map_zero, erk_zero, zero_add]
  exact fee_res Q F (killed_of_subset _ (by simp)) d _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
