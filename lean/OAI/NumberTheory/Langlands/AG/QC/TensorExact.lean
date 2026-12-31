module

public import OAI.NumberTheory.Langlands.AG.QC.TensorLinear
public import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.PointEq

/-!
# Exactness properties of tensor

Tensor on either side preserves small colimits. On schemes, tensor with a
flat QC module preserves finite limits. Also tensor respects finiteness,
flatness, and takes small-support to intersection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k} {M N : QC X}

/-- Flat QC module. -/
def IsFlat (M : QC X) : Prop :=
  ∀ ⦃A⦄ (x : X A), Module.Flat A (M.obj x)

lemma IsBundle.isFlat (h : M.IsBundle) : M.IsFlat := by
  intro A x
  have := (h x).projective
  infer_instance

lemma IsFlat.pull (h : M.IsFlat) (f : Y ⟶ X) : ((QC.pull f).obj M).IsFlat :=
  fun _ x => h (f.app x)

lemma IsFlat.tensor (hm : M.IsFlat) (hn : N.IsFlat) : (M.tensor N).IsFlat := by
  intro A x
  have := hm x
  have := hn x
  change Module.Flat A (M.obj x ⊗[A] N.obj x)
  infer_instance

lemma IsFinite.tensor (hm : M.IsFinite) (hn : N.IsFinite) : (M.tensor N).IsFinite := by
  intro A x
  have := hm x
  have := hn x
  change Module.Finite A (M.obj x ⊗[A] N.obj x)
  infer_instance

lemma smallSupport_tensor (M N : QC X) :
    (M.tensor N).smallSupport = M.smallSupport ∩ N.smallSupport := by
  ext t
  induction t using Pt.inductionField with
  | point K x =>
    rw [smallSupport_field,Set.mem_inter_iff,smallSupport_field,smallSupport_field]
    change Nontrivial (M.obj x ⊗[K] N.obj x) ↔ _
    rcases subsingleton_or_nontrivial (M.obj x) with h|h
    · exact iff_of_false (not_nontrivial_iff_subsingleton.mpr inferInstance)
        (fun hm => not_nontrivial_iff_subsingleton.mpr h hm.1)
    · simp [h]

instance (M : QC X) : PreservesColimitsOfSize.{0, 0} (tensorLeft M) :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun h =>
    ⟨colimitOfEv fun _ x =>
      isColimitOfPreserves (MonoidalCategory.tensorLeft ((ev x).obj M))
        (isColimitOfPreserves (ev x) h)⟩⟩⟩⟩

instance (N : QC X) : PreservesColimitsOfSize.{0, 0} (tensorRight N) :=
  preservesColimits_of_natIso (tensorLeftIsoRight N)

instance (M : QC X) : PreservesFiniteColimits (tensorLeft M) :=
  ⟨fun _ _ _ => inferInstance⟩

instance (N : QC X) : PreservesFiniteColimits (tensorRight N) :=
  ⟨fun _ _ _ => inferInstance⟩

lemma IsFlat.tensorLeft_leftExact [IsScheme X] (h : M.IsFlat) :
    PreservesFiniteLimits (tensorLeft M) := by
  let e := (tensorLeft M).exact_tfae.out 2 4
  refine (e.mp fun s hs => (exact_iff_chart _).mpr ?_).1
  intro A x hx
  have := h x
  exact Module.Flat.lTensor_exact (M.obj x) (f := s.f.appL x) (g := s.g.appL x)
    ((exact_iff_chart s).mp hs x hx)

lemma IsFlat.tensorRight_leftExact [IsScheme X] (h : N.IsFlat) :
    PreservesFiniteLimits (tensorRight N) :=
  let _ := h.tensorLeft_leftExact
  preservesFiniteLimits_of_natIso (tensorLeftIsoRight N)

end QC
end OAI.NumberTheory.Langlands.AG
