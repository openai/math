module

import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleCoord
public import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
public import OAI.AlgebraicGeometry.ZilberPink.AG.StructureProp
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Smooth locus
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X Y : Type} [Var X] [Var Y] {x : X} {f : X → Y}

lemma smoothPt_iff : SmoothPt x ↔ (model X).π.SmoothAt (supp x) := Iff.rfl

lemma isOpen_smoothAt : IsOpen {x | (model X).π.SmoothAt x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => Scheme.Hom.SmoothAt.eventually hx

lemma sch_smoothPt : sch {x : X | SmoothPt x} = {x | (model X).π.SmoothAt x} :=
  sch_preimage_supp (constr_open isOpen_smoothAt)

section
attribute [local instance high] zar

lemma zo_smoothPt : ZO {x : X | SmoothPt x} :=
  isOpen_smoothAt.preimage supp_isEmbedding.continuous

lemma SmoothPt.eventually (h : SmoothPt x) : ∀ᶠ y in znhds x, SmoothPt y :=
  IsOpen.mem_nhds zo_smoothPt h

end

lemma zcl_smoothPt : zcl {x : X | SmoothPt x} = univ := by
  have h : Dense {x | (model X).π.SmoothAt x} :=
    (dense_iff_closure_eq.mpr genericPoints.closure).mono fun _ hx =>
      (model X).π.smoothAt_of_isMax (Scheme.isMax_iff_generic.mpr hx)
  rw [← preimage_schClosure, ← closure_sch zo_smoothPt.zk, sch_smoothPt, h.closure_eq,
    preimage_univ]

lemma dense_smoothPt : Dense {x : X | SmoothPt x} := by
  rw [dense_iff_closure_eq, zo_smoothPt.zk.closure_eq, zcl_smoothPt]

lemma smooth_iff : Smooth (model X).π ↔ ∀ x : X, SmoothPt x := by
  refine ⟨fun _ => smoothPt, fun h => ?_⟩
  have e : {x : X | SmoothPt x} = univ := eq_univ_of_forall h
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  change ∀ x, x ∈ {x | (model X).π.SmoothAt x}
  rw [← sch_smoothPt, e, sch_univ]
  exact fun _ => trivial

lemma OpenImm.smoothPt_iff (hf : OpenImm f) : SmoothPt x ↔ SmoothPt (f x) := by
  have := hf.prop
  rw [AG.smoothPt_iff, AG.smoothPt_iff, ← hf.morph.hom_supp, ← hf.morph.arrow.over]
  exact ⟨fun h => h.of_open, fun h => (hf.morph.arrow.hom.smoothAt _).comp h⟩

lemma OpenImm.smooth (hf : OpenImm f) (h : Smooth (model Y).π) :
    Smooth (model X).π :=
  smooth_iff.mpr fun _ => hf.smoothPt_iff.mpr (smoothPt _)

lemma ZO.smooth_iff {s : Set X} [Fact (ZLC s)] (hs : ZO s) :
    Smooth (model s).π ↔ ∀ x ∈ s, SmoothPt x := by
  rw [AG.smooth_iff]
  simp only [hs.openImm_val.smoothPt_iff, Subtype.forall]

lemma smooth_prod (h : Smooth (model X).π) (k : Smooth (model Y).π) :
    Smooth (model (X × Y)).π :=
  prop_prod @Smooth h k

lemma smooth_pi {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Var (A i)]
    (h : ∀ i, Smooth (model (A i)).π) : Smooth (model (∀ i, A i)).π := by
  have : MorphismProperty.IsMultiplicative @Smooth :=
    { id_mem := fun _ => inferInstanceAs (Smooth (𝟙 _)) }
  exact prop_pi @Smooth h

lemma smooth_complex : Smooth (model ℂ).π := by
  exact inferInstanceAs (Smooth (𝔸(Unit; Sp ℂ) ↘ Sp ℂ))

lemma zi_univ_iff : ZI (univ : Set X) ↔ IrreducibleSpace (model X).X := by
  rw [← isIrreducible_sch zk_univ, sch_univ, irreducibleSpace_def]
  rfl

lemma zi_univ_of_domain [ConnectedSpace X] (h : ∀ x, IsDomain ((model X).X.Os x)) :
    ZI (univ : Set X) := by
  have := connectedSpace_iff.mp (inferInstance : ConnectedSpace X)
  have := Scheme.isIntegral_of_domain h
  exact zi_univ_iff.mpr inferInstance

lemma zi_univ_of_smooth [ConnectedSpace X] (h : Smooth (model X).π) :
    ZI (univ : Set X) :=
  zi_univ_of_domain (model X).π.isDomain_os

lemma OpenImm.isDomain_os (hf : OpenImm f) (h : ∀ y, IsDomain ((model Y).X.Os y)) (x) :
    IsDomain ((model X).X.Os x) := by
  have := hf.prop
  let e := RingEquiv.ofBijective _ (hf.morph.arrow.hom.bijective_mapOs x)
  exact e.symm.injective.isDomain _

lemma zi_connectedComponent_of_domain (h : ∀ x, IsDomain ((model X).X.Os x)) (x : X) :
    ZI (connectedComponent x) := by
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hf := (zo_connectedComponent x).openImm_val
  have hi := zi_univ_of_domain (hf.isDomain_os h)
  rwa [← hf.imm.zi_image_iff, image_univ, Subtype.range_val] at hi

lemma zi_connectedComponent_of_smooth (h : Smooth (model X).π) (x : X) :
    ZI (connectedComponent x) :=
  zi_connectedComponent_of_domain (model X).π.isDomain_os x

end OAI.AlgebraicGeometry.ZilberPink.AG
