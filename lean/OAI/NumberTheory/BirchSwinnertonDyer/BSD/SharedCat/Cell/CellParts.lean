module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-!
# Parts for cellular terms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell

open CategoryTheory Category Limits Preadditive

variable {I : Type*} [Preorder I] (c : Cell I)
  {C : Type*} [Category* C] [Preadditive C]

section

variable [c.HasCochain C] (X : I ⥤ C)

@[simps]
def parts (n : ℤ) [Finite {i // c.deg i = n}] :
    Parts (fun i : {i // c.deg i = n} => X.obj i) ((c.cochain X).X n) where
  ι i := c.ι X n i
  π i := c.π X n i
  ι_π i := c.ι_π X i.prop
  ι_π_ne h := c.ι_π_ne X n (fun e => h (Subtype.ext e))
  sum_id :=
    letI := Fintype.ofFinite {i // c.deg i = n}
    ⟨Finset.univ, c.sum_π_ι' X n⟩

@[reassoc]
lemma ι_d_sum [Fintype I] {n i} (hi : c.deg i = n) :
    c.ι X n i ≫ (c.cochain X).d n (n+1) =
      ∑ j, c.edge X i j ≫ c.ι X (n+1) j := by
  rw [← comp_id (_ ≫ _), ← c.sum_π_ι X, comp_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [assoc, c.ι_d_π_assoc X hi]

end

@[ext]
structure Term (n : ℤ) where
  i : I
  q : ℤ
  ok : n - c.deg i = q

def termEquiv (n) : c.Term n ≃ I where
  toFun t := t.i
  invFun i := ⟨i,_,rfl⟩
  left_inv := by rintro ⟨i,_,rfl⟩; rfl
  right_inv _ := rfl

instance [Finite I] (n) : Finite (c.Term n) :=
  .of_equiv _ (c.termEquiv n).symm

variable [HasLimitsOfShape (Discrete I) C] (X : ChDiagram I C)

@[simps!]
def totalParts (n) [Finite I] :
    Parts (fun t : c.Term n => (X.obj t.i).X t.q) ((c.total X).X n) :=
  Parts.ofEpi (fun t => c.totalι X n t.q t.i) (fun t => c.totalπ X n t.q t.i)
    (fun t => c.totalι_totalπ X t.ok)
    (fun h => c.totalι_totalπ_ne' X n (fun e => h (Term.ext e.1 e.2)))
    .finite
    (fun _ _ k => c.totalι_ext X (fun q i hi => k ⟨i,q,hi⟩))

@[reassoc]
lemma totalι_d_sum [Fintype I] {n q i} (hi : n - c.deg i = q) :
    c.totalι X n q i ≫ (c.total X).d n (n+1) =
      ∑ j, (c.edge X i j).f q ≫ c.totalι X (n+1) q j +
      ((c.deg i).negOnePow : ℤ) • ((X.obj i).d q (q+1) ≫ c.totalι X (n+1) (q+1) i) := by
  refine c.totalπ_ext X (fun r j hj => ?_)
  rw [assoc, add_comp, zsmul_comp, sum_comp,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => by
      rw [assoc, totalι_totalπ_ne _ _ _ _ _ hk, comp_zero]), assoc, assoc]
  by_cases w : i = j
  · subst j; obtain rfl : r = q+1 := by omega
    rw [totalι_totalπ _ _ hj, totalι_totalπ_ne' _ _ _ (by omega), comp_zero,
      zero_add, comp_id, totalι_d_totalπ_vert _ _ hi]
  rw [totalι_totalπ_ne _ _ _ _ _ w, comp_zero, smul_zero, add_zero]
  by_cases h : q = r
  · cases h
    rw [totalι_totalπ _ _ hj, comp_id, totalι_d_totalπ_horiz _ _ hi]
  rw [totalι_totalπ_ne' _ _ _ (by omega), comp_zero,
    totalι_d_totalπ_other _ _ _ _ w h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell
