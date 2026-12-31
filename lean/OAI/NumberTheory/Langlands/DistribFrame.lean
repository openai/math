module

public import OAI.NumberTheory.Langlands.MulFrame

/-!
# Frames: biproduct coherence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} {X Y Z : C} {X' Y' Z' : D}

namespace AF

variable (F : AF C D)
  (i : IsoA (F X) X') (j : IsoA (F Y) Y') (k : IsoA (F Z) Z')

theorem atMor_swap :
    F.atMor (F.bipFrame i j) (F.bipFrame j i) (bip.swap X Y).hom = (bip.swap X' Y').hom := by
  dsimp only [bip.swap]
  rw [atMor_lift, atMor_fst, atMor_snd]

theorem atMor_assoc :
    F.atMor (F.bipFrame (F.bipFrame i j) k) (F.bipFrame i (F.bipFrame j k))
      (bip.assoc X Y Z).hom = (bip.assoc X' Y' Z').hom := by
  dsimp only [bip.assoc]
  rw [atMor_lift, atMor_lift, atMor_seq _ _ (F.bipFrame i j), atMor_seq _ _ (F.bipFrame i j)]
  simp

theorem atMor_inv_of_hom (e : IsoA X Y) (d : IsoA X' Y')
    (h : F.atMor i j e.hom = d.hom) : F.atMor j i e.inv = d.inv := by
  calc
    _ = d.inv ≫ₐ d.hom ≫ₐ F.atMor j i e.inv := by simp
    _ = _ := by rw [← h, ← atMor_seq]; simp

end AF

theorem STFun.atMor_distrib [SemTensor C] [SemTensor D] (F : STFun C D)
    (i : IsoA (F X) X') (j : IsoA (F Y) Y') (k : IsoA (F Z) Z') :
    F.atMor (F.mulFrame (F.bipFrame i j) k) (F.bipFrame (F.mulFrame i k) (F.mulFrame j k))
      ((tRight Z).bipIso X Y).hom = ((tRight Z').bipIso X' Y').hom := by
  change F.atMor _ _ (bip.lift (bip.fst ⊗ₐ aid Z) (bip.snd ⊗ₐ aid Z)) = _
  rw [AF.atMor_lift, atMor_tMap, atMor_tMap, AF.atMor_fst, AF.atMor_snd, AF.atMor_aid]
  rfl

end OAI.NumberTheory.Langlands
