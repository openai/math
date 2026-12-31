module

public import OAI.NumberTheory.Langlands.AG.ImIdeal
public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.ImClosed

/-! # Ideals on a partition -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k}
variable {ι : Type*} {U : ι → Space k} {g : Y ⟶ X} {s : ∀ i, U i ⟶ Y}

public lemma OpenPartition.product_imIdeal [Fintype ι] [Mono g] (h : OpenPartition s)
    (hc : ∀ i, ClosedImm (s i ≫ g)) : imIdeal g = ∏ i, imIdeal (s i ≫ g) := by
  let I i := imIdeal (s i ≫ g)
  have eq {A : CommAlgCat.{0} k} (x : X A) :
      (∏ i, I i).val x = ⨅ i, (I i).val x := by
    let v : QIdeal X →* Ideal A := ⟨⟨fun J => J.val x,QIdeal.val_one x⟩,fun _ _ => QIdeal.val_mul _ _ x⟩
    have ran {p : PrimeSpectrum A} {i} (hi : v (I i) ≤ p.asIdeal) :
        point x p ∈ Set.range (ptMap (s i ≫ g)) :=
      (imIdeal.defines (hc i)).pt_range.ge (((I i).mem_vanishing x p).mpr hi)
    change v _ = ⨅ i, v (I i)
    rw [map_prod,Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    · intro i _ j _ ne
      apply Ideal.isCoprime_iff_sup_eq.mpr
      by_contra he
      obtain ⟨P,hp,hij⟩ := Ideal.exists_le_maximal _ he
      obtain ⟨p,ep⟩ := ran (p := ⟨P,hp.isPrime⟩) (le_sup_left.trans hij)
      obtain ⟨q,eq⟩ := ran (p := ⟨P,hp.isPrime⟩) (le_sup_right.trans hij)
      apply ne
      rw [ptMap_comp] at ep eq
      exact h.uniq (injective_ptMap g (ep.trans eq.symm))
  apply le_antisymm
  · intro A x
    exact (le_iInf fun i =>
      ((le_imIdeal (s i ≫ g) _).mpr (by rw [QIdeal.pull_comp, pull_imIdeal]; rfl) x)).trans
        (eq x).ge
  · refine (le_imIdeal ..).mpr (h.joint.fpqc.ideal_ext fun i =>
      (le_imIdeal (s i ≫ g) _).mp (fun _ x => (eq x).le.trans (iInf_le _ i)))

end OAI.NumberTheory.Langlands.AG
