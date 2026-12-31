module

public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import OAI.NumberTheory.Langlands.AG.Locally
public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs
public import OAI.NumberTheory.Langlands.AG.QuasiCompact

import Mathlib.RingTheory.Localization.Finiteness

/-!
# Basic permanence of Noetherian schemes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

set_option autoImplicit false

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}
variable {A B : CommAlgCat.{0} k}

lemma OpenImm.locNoetherian {f : X ⟶ Y} (h : OpenImm f) [LocNoetherianScheme Y] :
    LocNoetherianScheme X where
  toIsScheme := h.scheme
  isNoetherianRing _ hx := IsChart.isNoetherianRing (h.isChart_iff.mpr hx)

lemma LocNoetherianScheme.of_local [IsScheme X]
    (h : ∀ p : X.Pt, ∃ (W : Space k) (a : W ⟶ X), OpenImm a ∧
      p ∈ Set.range (ptMap a) ∧ LocNoetherianScheme W) :
    LocNoetherianScheme X := by
  constructor
  intro A x hx
  let S := {s : A | IsNoetherianRing (AwayAlg s)}
  have span : Ideal.span S = ⊤ := by
    refine span_top_iff.mpr fun q => ?_
    obtain ⟨W,a,ha,t,g⟩ := h (point x q)
    obtain ⟨s,hs,w,e⟩ := (ha.near t).exists_away
    have hw : IsChart w := ha.isChart_iff.mp (e.symm ▸ hx.away s)
    exact ⟨s, hw.isNoetherianRing, hs⟩
  refine ⟨fun I => Ideal.fg_of_localizationSpan S span (fun s => ?_)⟩
  have : IsNoetherianRing (Localization.Away s.val) := s.property
  exact IsNoetherian.noetherian _

private lemma over_spec [IsNoetherianRing A] {f : X ⟶ Spec A} (h : LocallyFiniteType f) :
    LocNoetherianScheme X where
  toIsScheme := h.representable.scheme
  isNoetherianRing {B} x hx := by
    let φ : A ⟶ B := f.app x
    let := φ.hom.toRingHom.toAlgebra
    have : Algebra.FiniteType A B := h.onCharts _ hx
    exact Algebra.FiniteType.isNoetherianRing A B

lemma Locally.locNoetherian [LocNoetherianScheme Y] {f : X ⟶ Y} (h : LocallyFiniteType f) :
    LocNoetherianScheme X := by
  have := h.representable.scheme
  refine LocNoetherianScheme.of_local (fun p => ?_)
  obtain ⟨c,hc⟩ := Chart.cover (ptMap f p)
  have := c.isChart.isNoetherianRing
  refine ⟨_,_,c.openImm.pb_fst f,?_, over_spec (h.pb_snd c.ι)⟩
  rw [(pb.isPullback ..).range_ptMap, c.range_ptMap]
  exact hc

instance [IsNoetherianRing A] : NoetherianScheme (Spec A) where
  toLocNoetherianScheme := over_spec (CompStable.id (P := LocallyFiniteType) (Spec A))
  compact := (IsAffine.spec A).isQuasiCompact.compact

lemma FiniteType.noetherian [NoetherianScheme Y] {f : X ⟶ Y} (h : FiniteType f) :
    NoetherianScheme X where
  toLocNoetherianScheme := h.locallyFiniteType.locNoetherian
  compact := (h.quasiCompact.isQuasiCompact (isQuasiCompact Y)).compact

open TopologicalSpace

instance [NoetherianScheme X] : NoetherianSpace X.Pt := by
  obtain ⟨t,ht⟩ := isCompact_univ (X := X.Pt) |>.elim_finite_subcover Chart.range Chart.isOpen_range
    (fun p _ => Set.mem_iUnion.mpr (Chart.cover p))
  have hi (i : ↥t) : NoetherianSpace i.val.range := by
    have := i.val.isChart.isNoetherianRing
    exact NoetherianSpace.range _ (continuous_point _)
  have h : Set.univ = ⋃ i : ↥t, i.val.range :=
    Set.Subset.antisymm (ht.trans (Set.iUnion₂_subset fun i hi =>
      Set.subset_iUnion (fun i : ↥t => i.val.range) ⟨i,hi⟩)) (Set.subset_univ _)
  rw [← noetherian_univ_iff,h]
  exact NoetherianSpace.iUnion _

lemma OpenImm.noetherian [NoetherianScheme Y] {f : X ⟶ Y} (h : OpenImm f) :
    NoetherianScheme X where
  toLocNoetherianScheme := h.locNoetherian
  compact := by have := h.pt.isInducing.noetherianSpace; infer_instance

lemma quasiCompact_of_noetherian [IsScheme X] [NoetherianSpace X.Pt] [IsScheme Y] (f : X ⟶ Y) :
    QuasiCompact f := by
  refine TargetLocal.of_chart QuasiCompact (relZariski f) (fun _ _ hy => ?_)
  have := (hy.pb_fst f).pt.isInducing.noetherianSpace
  exact (quasiCompact_affine _ (IsAffine.spec _)).mpr (isQuasiCompact _)

instance [NoetherianScheme X] : QcqsScheme X where
  compact := inferInstance
  quasiSeparated := ⟨quasiCompact_of_noetherian _⟩

end OAI.NumberTheory.Langlands.AG
