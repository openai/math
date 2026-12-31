module

public import OAI.NumberTheory.Langlands.AG.KoszETensor

/-!
# Changing representatives in the stamp and its Koszul class
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace WK
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {s t : EStamp G} {u : Set X.Pt}

lemma koszE_same (e : s.Same t) (hs : s.supp ⊆ u) (ht : t.supp ⊆ u) :
    koszE s hs = koszE t ht := by
  obtain ⟨i,e⟩ := e
  have z : ((WPerf.koszE s).tensor (WPerf.line (ELine.one G))).Iso (WPerf.koszE t) := by
    refine WPerf.tensor_pair (EQC.cross (EQC.tensorRid _ ≪≫ i))
      (EQC.cross (EQC.tensorRid _)) _ _ ?_
    intro A x m a
    change A at a
    change (i.hom ≫ t.e).hom.app x ((a : A) • m) = (a : A) • (s.e.hom.app x m)
    rw [e]
    exact s.e.hom.app_smul x a m
  rw [← WK.mul_one (koszE s hs), ← LE_one (G := G), LE, koszE, koszE, mul_of]
  exact of_iso z _ _

end WK
end OAI.NumberTheory.Langlands.AG
