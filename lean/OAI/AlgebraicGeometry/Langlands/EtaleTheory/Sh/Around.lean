module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PicTrivial
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.HasRoots.Roots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Continuity
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Localize.Localization

/-! # Vanishing upon localization -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory NumberTheory.Langlands.AG Space Localize StrictLocal

variable [AffineSpreadLaw]
  {S : Site} [S.Spreading]
  {R B : Type} [CommRing R] [CommRing B]
  (A : Sh S (spec B))

public lemma localize_vanish (M : Submonoid B)
    {C : Type} [CommRing C] [Algebra B C] [IsLocalization M C]
    (n : ℕ) (x : A.H n) (z : A.pullH (sp (algebraMap B C)) n x = 0) :
    ∃ i : Idx M, A.pullH (b i) n x = 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Idx M))
  obtain ⟨j,a,e⟩ := (A.colim_resH (lim M C) b _ comm (cone C) n).kill
    (A.pullH (b i) n x) ((A.resH_pullH _ (cone C i) n x).trans z)
  rw [resH_pullH] at e
  exact ⟨j,e⟩

universe v

public lemma around_vanish (f : R →+* B) (hf : f.IsIntegral)
    (I : Ideal R) (dim : ∀ P : Ideal R, P.IsPrime → I ≤ P → P.IsMaximal)
    (roots : HasRoots B) (n : ℕ) (x : A.H n)
    (van : ∀ (C : Type) [CommRing C] (g : B →+* C), HasRoots C →
      (∀ (L : Type v) [AddCommGroup L] [Module C L],
        Module.Invertible C L → Nonempty (L ≃ₗ[C] C)) →
        Subsingleton ((A.pull (sp g)).H n)) :
    ∃ s : R, 1 - s ∈ I ∧ ∃ (U : Spc) (u : U ⟶ spec B), OpenImm u ∧
      (∀ p, p ∈ Set.range (ptMap u) ↔ f s ∉ (ptSpec (aff B) p).asIdeal) ∧
      A.pullH u n x = 0 := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R B := algebraMap_isIntegral_iff.mp hf
  let M := (around I).map (algebraMap R B)
  let C := Localization M
  have v := van C (algebraMap B C) (roots.loc M)
    (fun L _ _ _ => CrownIdeal.free L
      (crownIdeal_localization (B := B) I dim C))
  obtain ⟨i,e⟩ := A.localize_vanish M n x (v.allEq _ _)
  obtain ⟨s,h,w⟩ := i.mem
  change f s = i.x at w
  exact ⟨s,h,_,_,openImm i,fun p => by rw [w,range],e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
