module

public import OAI.NumberTheory.Langlands.AG.Generic
public import OAI.NumberTheory.Langlands.AG.FiniteType
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-!
# Smooth chart at a generic point over a perfect field
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k} {A : CommAlgCat.{0} k}

lemma Reduced.formallySmooth_stalk [PerfectField k] (h : Reduced X)
    (hf : LocallyFiniteType (toPt X)) {x : X.Pt} (hx : IsMin x) :
    Algebra.FormallySmooth k (AG.stalk x) := by
  have := hf.locallyFiniteExpansion.scheme
  have := h.isIso_special hx
  have := hf.residue_essFiniteType x
  exact .of_equiv (CommAlgCat.algEquivOfIso (asIso (special x))).symm

lemma Reduced.smooth_chart [PerfectField k] (h : Reduced X)
    (hf : LocallyFiniteType (toPt X)) {x : X.Pt} (hx : IsMin x) :
    ∃ (B : CommAlgCat.{0} k) (t : X B),
      IsChart t ∧ x ∈ Set.range (point t) ∧ Algebra.Smooth k B := by
  have := hf.locallyFiniteExpansion.scheme
  obtain ⟨A, s, hs, p, rfl⟩ := IsScheme.exists_chart x
  have := h.formallySmooth_stalk hf hx
  have : Algebra.IsSmoothAt k p.asIdeal :=
    Algebra.FormallySmooth.of_equiv (CommAlgCat.algEquivOfIso (hs.stalkIso p))
  have := Algebra.FinitePresentation.of_finiteType.mp (hf.finiteType_chart hs)
  obtain ⟨a, ha, hsmooth⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k p.asIdeal
  obtain ⟨q, rfl⟩ := exists_primeMap_toAway ha
  refine ⟨_, X.map (toAway a) s, ?_, ⟨q, point_map ..⟩, hsmooth⟩
  have e : ofPoint (X.map (toAway a) s) = Spec.map (toAway a) ≫ ofPoint s := by
    ext C φ
    exact (X.map_comp ..).symm
  unfold IsChart
  rw [e]
  exact (openImm_toAway a).comp hs

end OAI.NumberTheory.Langlands.AG
