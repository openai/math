module

import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.AlgebraicGeometry.ZilberPink.AG.Boundary
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleExist

/-!
# From scheme SNC to étale boundary charts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter Scheme.Hom

variable {ι : Type}

private lemma raw {X S : Scheme.{0}} {f : X ⟶ S} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (x : X) :
    ∃ (I : Type) (_ : Fintype I) (z : I → X.Raw) (b : Finset I),
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) ∧
      (∀ i ∈ b, ¬ IsUnit (z i x)) ∧
      ∀ᶠ y in 𝓝 x, (∀ i, y ∉ (D i).support) ↔ ∀ i ∈ b, IsUnit (z i y) := by
  classical
  have := h.finite
  let := Fintype.ofFinite (active x D)
  obtain ⟨a,ha⟩ := (h.sncAt x).exists_raw
  obtain ⟨t,ht,hc⟩ := ha.self_of_nhds.1.exists_chart_raw
  have unit (i : active x D) (y : X) (he : (D i).stalk y = Ideal.span {a i y}) :
      y ∈ (D i).support ↔ ¬ IsUnit (a i y) := by
    rw [(D i).mem_support_iff_stalk_ne_top, he, Ne, Ideal.span_singleton_eq_top]
  refine ⟨_,inferInstance,Sum.elim a t,Finset.univ.image Sum.inl,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact (ha.self_of_nhds.2.1 i).1
    · exact ht i
  · convert hc using 1
    ext (i|i) <;> rfl
  · intro i hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact (unit i x (ha.self_of_nhds.2.1 i).2).mp i.property
  · filter_upwards [ha] with y hy
    constructor
    · intro k i hi
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      exact not_not.mp ((unit i y (hy.2.1 i).2).not.mp (k i))
    · intro k i hi
      let j : active x D := ⟨i,hy.2.2 i hi⟩
      exact (unit j y (hy.2.1 j).2).mp hi (k (Sum.inl j) (by simp))

variable {X : Type} [Var X] {U : Set X}

lemma snBoundary_of_snc {D : ι → (model X).X.IdealSheafData}
    (h : (model X).π.SNC D) (hu : ∀ x, x ∈ U ↔ ∀ i, supp x ∉ (D i).support) :
    SNBoundary U := by
  intro x
  obtain ⟨_,_,z,b,hz,hc,hb,k⟩ := raw h (supp x)
  refine ⟨_,inferInstance,_,b,etaleCoord_rawVal z hz hc,?_,?_⟩
  · exact fun i hi => not_ne_iff.mp ((rawVal_ne_zero ..).not.mpr (hb i hi))
  · simp only [hu,rawVal_ne_zero]
    exact tendsto_supp.eventually k

lemma qsnBoundary_of_snc [QForm X] {D : ι → (qmodel X).X.IdealSheafData}
    (h : (qmodel X).π.SNC D) (hu : ∀ x, x ∈ U ↔ ∀ i, qsupp x ∉ (D i).support) :
    QSNBoundary U := by
  intro x
  obtain ⟨_,_,z,b,hz,hc,hb,k⟩ := raw h (qsupp x)
  obtain ⟨e,qe⟩ := etaleCoord_qrawVal z hz hc
  refine ⟨_,inferInstance,_,b,e,qe,?_,?_⟩
  · exact fun i hi => not_ne_iff.mp ((qrawVal_ne_zero ..).not.mpr (hb i hi))
  · simp only [hu,qrawVal_ne_zero]
    exact tendsto_qsupp.eventually k

end OAI.AlgebraicGeometry.ZilberPink.AG
