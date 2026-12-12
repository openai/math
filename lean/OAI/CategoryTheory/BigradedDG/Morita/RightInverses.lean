import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.CategoryTheory.DG.DerivedHom.Interchange
import OAI.CategoryTheory.DG.MarkedTensor
import OAI.CategoryTheory.Monoidal.RightTensorEpi

/-!
A Morita equivalence has a right inverse. Isomorphic kernel classes give derived equivalent
bimodules.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open DG _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG
open Function (Bijective)

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J}

def QuasiFunctor.HasRightInverse (F : QuasiFunctor A B f) : Prop :=
  ∃ P : Morita.Bimodule B A, Nonempty (DerivedEquivalence (P ⊚ F.bimodule) B.diagonal)

lemma QuasiFunctor.HasRightInverse.epi {F : QuasiFunctor A B f} (h : F.HasRightInverse) :
    Epi F.unmarked where
  left_cancellation {Z} g h' e := by
    change B.unindexed ⟶ Z.as.dg.unindexed at g h'
    induction g using UnmarkedDG.induction with | unnamed _ G =>
    induction h' using UnmarkedDG.induction with | unnamed _ H =>
    rw [← UnmarkedDG.thenA, ← UnmarkedDG.thenA] at e
    obtain ⟨d⟩ := UnmarkedDG.eq_iff_bimoduleIso.mp e
    obtain ⟨P, ⟨l⟩⟩ := h
    let c (M : Morita.Bimodule B Z.as.dg) :=
      (barAssociator P F.bimodule M).trans ((l.append M).trans M.leftUnit)
    exact UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨((c G.bimodule).symm.trans (d.prepend P)).trans
        (c H.bimodule)⟩

lemma QuasiFunctor.hasRightInverse_identity (A : IndexedCategory I) : A.identity.HasRightInverse :=
  ⟨A.diagonal, ⟨A.diagonal.leftUnit⟩⟩

/-- Criterion by generation and bijectivity of entrance on the image. -/
lemma RightAdjoint.exists_retraction {F : QuasiFunctor A B f} (r : RightAdjoint F)
    (gen : B.bundled.Generates f)
    (ent : ∀ i j, Bijective (fun x : F.bimodule.cohomology i j => r.generator i ⋈ x)) :
    F.HasRightInverse := by
  refine ⟨r.bimodule, ⟨r.counit.upgrade fun j k => (gen.builtFrom j).testLeft r.counit k ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  apply (Bijective.of_comp_iff _ ((ent i k).comp (F.universal i k))).mp
  simp only [Function.comp_def, ← barPairing_rightAction, Zigzag.rightAction, r.generator_contract]
  exact B.identity.universal _ _

lemma QuasiFunctor.hasRightInverse_morita {F : QuasiFunctor A B f}
    (ff : F.FullyFaithful) (gen : B.bundled.Generates f) :
    F.HasRightInverse :=
  F.rightAdjointData.exists_retraction gen (F.rightAdjointData.enter_bij_left ff F.bimodule)

lemma IsLocalization.counitIso {B : IndexedCategory I} {S : Set (EndFamily A)}
    {F : QuasiFunctor A B id}
    (l : IsLocalization S F) (b : FractionCalculus) :
    F.HasRightInverse := by
  let r := F.rightAdjointData
  apply r.exists_retraction
  · exact fun _ h => h
  intro i j
  apply (((b.bimoduleFractions l).left F.bimodule r i j).bijective_iff_units
    (fun _ _ => map_sub _ _ _) (fun _ => map_zero _)
    (fun _ _ _ => by rw [barPairing_leftAction,r.generator_turn,barPairing_balance])).mpr
  intro s hs
  exact (F.inverts_iff_leftAction _ _).mp
    ((invertible_iff_bijective _ _).mpr fun k => (l.post k i).action_bijective s hs) j

private def derivedEquivalenceOfIso {P Q : Morita.Bimodule A B} (e : DerivedHom P Q) [IsIso e] :
    DerivedEquivalence P Q :=
  e.zigzag.upgrade fun i j => by
    change Bijective (fun x : P.cohomology i j => e.zigzag.cohomMap x)
    simp only [DerivedHom.zigzag_h]
    exact DerivedHom.fiberH_bijective e i j

lemma QuasiFunctor.HasRightInverse.tensor {C : IndexedCategory K} {D : IndexedCategory L}
    {g : K → L}
    {F : QuasiFunctor A B f} {G : QuasiFunctor C D g}
    (hf : F.HasRightInverse) (hg : G.HasRightInverse) : (F.tensor G).HasRightInverse := by
  obtain ⟨P, ⟨d⟩⟩ := hf
  obtain ⟨Q, ⟨e⟩⟩ := hg
  exact ⟨P.tensor Q, ⟨(derivedEquivalenceOfIso (DerivedHom.shuffle P Q F.bimodule G.bimodule)).trans
        (d.tensor e)⟩⟩

open MonoidalCategory in
lemma QuasiFunctor.HasRightInverse.thorough {F : QuasiFunctor A B f} (hf : F.HasRightInverse) :
    Monoidal.RightTensorEpi F.unmarked := by
  intro X
  have h := (hf.tensor (QuasiFunctor.hasRightInverse_identity X.as.dg)).epi
  rw [UnmarkedDG.box] at h
  rw [← tensorHom_id]
  exact h

end

end OAI.CategoryTheory.BigradedDG.Morita
