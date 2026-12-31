module

public import OAI.NumberTheory.Langlands.FRep.Geo
public import OAI.NumberTheory.Langlands.FrobAPI

/-!
# Weights and induction
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Extensions
open Filter

variable [IndFrobAPI]
  {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal L)} {ι : QpBar p ≃+* ℂ}
  {s : Set ℤ} {j : ℤ}

lemma weightsIn_galInd_iff (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).WeightsIn ι s ↔ X.WeightsIn ι s := by
  unfold WeightsIn
  rw [← eventually_over f.base]
  apply eventually_congr
  filter_upwards [hX.galInd f] with v hv
  rw [X.gFrobRoots_galInd hv]
  constructor
  · intro h w e z hz
    obtain ⟨z', rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (w.inertiaDegOf_pos f.base)
    simp only [weight_eq_over e]
    apply h
    rw [Multiset.mem_sum]
    exact ⟨w, (FinPlace.mem_over ..).mpr e,
      (Multiset.mem_expandRoots (w.inertiaDegOf_pos f.base)).mpr hz⟩
  · intro h z hz
    rw [Multiset.mem_sum] at hz
    obtain ⟨w, hw, hz⟩ := hz
    rw [FinPlace.mem_over] at hw
    rw [Multiset.mem_expandRoots (w.inertiaDegOf_pos f.base)] at hz
    simpa only [weight_eq_over hw] using h w hw _ hz

lemma WeightsIn.galInd (h : X.WeightsIn ι s) (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).WeightsIn ι s :=
  (weightsIn_galInd_iff hX f).mpr h

lemma hasWeight_galInd_iff (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).HasWeight ι j ↔ X.HasWeight ι j := by
  simp only [← weightsIn_singleton, weightsIn_galInd_iff hX f]

lemma HasWeight.galInd (h : X.HasWeight ι j) (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galInd f).HasWeight ι j :=
  (hasWeight_galInd_iff hX f).mpr h

end OAI.NumberTheory.Langlands.FRep
