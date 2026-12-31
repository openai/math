module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProperConstructible.Arch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBasis
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerSpan
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Apex
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Elementary
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Excision
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EPower

/-! # Closure: rational étale laws -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG Space HTheory
open RAdic

private lemma two {R : Type} [Field R] (A : GAlg R) (c : A.Connected)
    {t : A 2} (cyc : Function.Bijective (fun a : R => a • t))
    (vanish : ∀ {i}, i ≠ 0 → i ≠ 2 → ∀ x : A i, x = 0) :
    GAlg.Tower 2 t where
  nonzero {i} h e := by
    apply one_ne_zero (α := R)
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact c.1 (by simpa using e)
    · exact cyc.1 (by simpa using e)
  span M m i x := by
    rcases eq_or_ne i 0 with rfl | h
    · obtain ⟨a,rfl⟩ := c.2 x
      exact (M _).smul_mem _ (m 0 (by decide))
    rcases eq_or_ne i 2 with rfl | h'
    · obtain ⟨a,rfl⟩ := cyc.2 x
      exact (M _).smul_mem _ (by simpa using m 1 (by decide))
    rw [vanish h h' x]
    exact (M _).zero_mem

theorem RAdic.wheelLaws [Concrete] [ProperBC] [ProperConstructible] [ProperAdic]
    [LynFacts] [LynBasis] : WheelLaws := by
  constructor
  intro K _ _ ℓ _ w
  refine {
    basic := basic w
    pull_c hx hy := proper_pull w hx hy
    support hx _ := support w hx
    mv hb _ _ hy := mv w.inv (chern w) hy.proper hb.proper
    leray _ hy _ hp := powerBasis w.inv hy.proper hp
    top hx hy := RAdic.top w.inv hx hy
    lyn := ?_ }
  apply GAlg.Tower.powerBasis _ (basic w).point
  have := (Lyn.facts (spec K)).irreducible inferInstance
    ((ptSpec _).irreducibleSpace_iff.mpr
      (inferInstanceAs (IrreducibleSpace (PrimeSpectrum K))))
  let v := w.pull (Lyn.π _)
  exact two (alg etale ℓ (Lyn _)) (connected ℓ)
    (lyn_cyclic w.inv v) (lyn_zero w.inv v)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
