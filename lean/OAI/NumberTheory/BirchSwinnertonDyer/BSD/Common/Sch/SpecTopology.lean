module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

/-!
# Topology for affine schemes: pointwise convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Topology

namespace BSD.Common.Sch

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T]
  {a : R →+* S} {f : R →+* T}

lemma continuous_spec (s : S) :
    Continuous (fun x : (spec a).pt f => x.val s) := by
  rw [continuous_iff_plotEval]
  intro Z _ x
  exact (x.val s).continuous

lemma isEmbedding_spec :
    IsEmbedding (fun x : (spec a).pt f => (x.val : S → T)) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun x y h => Subtype.ext (DFunLike.coe_injective h)⟩
  · exact continuous_iff_le_induced.mp (continuous_pi continuous_spec)
  · rw [← continuous_id_iff_le]
    let := TopologicalSpace.induced (fun x : (spec a).pt f => (x.val : S → T)) inferInstance
    exact continuous_family (specId a) (fun x : (spec a).pt f => x.val) (fun x => x.property)
      (fun s => (continuous_apply s).comp continuous_induced_dom)

variable {Z : Type*}

lemma tendsto_spec_iff {x : Z → (spec a).pt f} {l : Filter Z} {y : (spec a).pt f} :
    Tendsto x l (𝓝 y) ↔ ∀ s, Tendsto (fun z => (x z).val s) l (𝓝 (y.val s)) :=
  isEmbedding_spec.tendsto_nhds_iff.trans tendsto_pi_nhds

lemma continuous_spec_iff [TopologicalSpace Z] {x : Z → (spec a).pt f} :
    Continuous x ↔ ∀ s, Continuous (fun z => (x z).val s) :=
  isEmbedding_spec.continuous_iff.trans continuous_pi_iff

variable {X : Sch R}

lemma tendsto_family {l : Filter Z} (x : X.pt a)
    (i : Z → S →+* T) (hi : ∀ z, (i z).comp a = f)
    (j : S →+* T) (hj : j.comp a = f)
    (h : ∀ s, Tendsto (fun z => i z s) l (𝓝 (j s))) :
    Tendsto (fun z => X.map (i z) (hi z) x) l (𝓝 (X.map j hj x)) :=
  (((X.ofPt x).continuous_app f).tendsto ⟨j,hj⟩).comp
    ((tendsto_spec_iff (x := fun z => ⟨i z,hi z⟩)).mpr h)

lemma continuousAt_family [TopologicalSpace Z] {z : Z} (x : X.pt a)
    (i : Z → S →+* T) (hi : ∀ z, (i z).comp a = f)
    (h : ∀ s, ContinuousAt (fun z => i z s) z) :
    ContinuousAt (fun z => X.map (i z) (hi z) x) z :=
  tendsto_family x i hi (i z) (hi z) h

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
