import OAI.CategoryTheory.DG.BalancedTensorComparison
import OAI.CategoryTheory.DG.DGModule.Generators

/-!
Balanced tensor products admit a change of base comparison along Morita equivalences.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

variable {A B : DG.DGCat} {F : A ⟶ B}

theorem balancedTensor.weakEq_over
    {M : DGModule (opp.obj A)} {N : DGModule A}
    {P : DGModule (opp.obj B)} {Q : DGModule B}
    {f : M ⟶ restrict (opp.map F) P} {g : N ⟶ restrict F Q}
    (h : MoritaEquivalence F)
    (src : ProjectivelyCofibrant M ∨ ProjectivelyCofibrant N) (tgt : ProjectivelyCofibrant P ∨
        ProjectivelyCofibrant Q)
    (wf : WeakEq f) (wg : WeakEq g) :
    WeakEq (over f g) :=
  over_of_ff h.1 (fun _ _ k => (splitGenerates_weakEq_iff _).mp ((splitGenerates_opp F).mpr h.2) k)
    src tgt wf wg

theorem coend.weakEq_over {M : DGModule (A ⊗ opp.obj A)} {N : DGModule (B ⊗ opp.obj B)}
    {f : M ⟶ restrict (F ⊗ₘ opp.map F) N}
    (h : MoritaEquivalence F) (m : ProjectivelyCofibrant M) (n : ProjectivelyCofibrant N)
      (wf : WeakEq f) :
    WeakEq (over F f) := by
  have ho : MoritaEquivalence (opp.map F) := ⟨fun x y => h.1 y x, (splitGenerates_opp F).mpr h.2⟩
  have hh : MoritaEquivalence (F ⊗ₘ opp.map F) := ⟨h.1.tensor ho.1, h.2.tensor ho.2⟩
  have hr : WeakEq (revDiagOver F) := fun p => h.1 p.1 p.2
  exact (WeakEq.iso _).comp ((balancedTensor.weakEq_over hh (.inr m) (.inr n) hr wf).comp
      (WeakEq.iso _))

end

end OAI.CategoryTheory.DG
