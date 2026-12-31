module

public import OAI.NumberTheory.Langlands.AF.Columns
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Via on products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

open bipro

variable {C D E : Ac} (F : AF C D) {I J : Type*} [Finite I] [Finite J]

theorem subVia_prodPi [Abel C] [Abel D] {X : I → C} {Y : I → D}
    (a : ∀ i, IsoA (F (X i)) (Y i)) (p : ∀ i, Sb (X i)) :
    F.subVia (F.biproFrame a) (Sb.prodPi p) =
      Sb.prodPi (fun i => F.subVia (a i) (p i)) := by
  rw [subVia, biproFrame, IsoA.trans_hom, Mor.seq_push, F.sub_prodPi]
  exact bipro.push_prodPi (fun i => (a i).hom) _

variable {F} {X Y : C} {X' Y' : D}

theorem carries_finset_sum {K : Type*} {a : IsoA (F X) X'} {b : IsoA (F Y) Y'}
    {f : K → Mor X Y} {g : K → Mor X' Y'} (s : Finset K) (h : ∀ i, F.Carries a b (f i) (g i)) :
    F.Carries a b (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact F.carries_zero _ _
  | @insert i _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

end OAI.NumberTheory.Langlands.AF
