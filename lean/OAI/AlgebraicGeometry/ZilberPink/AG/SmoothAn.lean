module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Analytification dimension at smooth points
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {x : X} {f : X → Y}

lemma holIsoAt_points (x : X) : HolIsoAt (points X) x :=
  ⟨regAt_points _,_,regAt_points_symm _, .of_forall (points X).symm_apply_apply,
    .of_forall (points X).apply_symm_apply⟩

lemma holIsoAt_points_symm (x : (model X).ratPt) :
    HolIsoAt (points X).symm x :=
  ⟨regAt_points_symm _,_,regAt_points _, .of_forall (points X).apply_symm_apply,
    .of_forall (points X).symm_apply_apply⟩

lemma SmoothPt.hasDim_rdim (h : SmoothPt x) : HasDim x ((model X).π.rdim (supp x)) :=
  (holIsoAt_points x).hasDim_iff.mpr ((smoothPt_iff.mp h).hasDim_an)

lemma SmoothPt.rdim_eq (h : SmoothPt x) (hi : ZI (univ : Set X)) :
    (model X).π.rdim (supp x) = dimZ (univ : Set X) := by
  have := zi_univ_iff.mp hi
  rw [dimZ, ← zc_univ.sch_eq, sch_univ,
    (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,
    ← (smoothPt_iff.mp h).rdim_eq_of_irreducible]
  simp

lemma SmoothPt.hasDim (h : SmoothPt x) (hi : ZI (univ : Set X)) :
    HasDim x (dimZ (univ : Set X)) :=
  h.rdim_eq hi ▸ h.hasDim_rdim

lemma cManifold (h : Smooth (model X).π) : CManifold X :=
  ⟨fun x => ⟨_,(smoothPt x).hasDim_rdim⟩⟩

lemma Imm.holEmbedding (hf : Imm f) (h : Smooth (model X).π) : HolEmbedding f := by
  have := hf.prop
  have e : HolEmbedding (hf.morph.arrow.pt : _ → (model Y).ratPt) :=
    hf.morph.arrow.hom.holEmbedding_an hf.morph.arrow.over
  rw [← hf.morph.onPts_arrow]
  exact (HolEmbedding.ofHomeomorph (pointsHomeo Y).symm regAt_points_symm regAt_points).comp
    (e.comp (HolEmbedding.ofHomeomorph (pointsHomeo X) regAt_points regAt_points_symm))

lemma Morph.holIsoAt_of_etaleAt (hf : Morph f) (he : hf.arrow.hom.EtaleAt (supp x)) :
    HolIsoAt f x := by
  have h : HolIsoAt hf.arrow.pt (points X x) := he.holIsoAt_an hf.arrow.over
  rw [← hf.onPts_arrow]
  exact (holIsoAt_points_symm _).comp (h.comp (holIsoAt_points _))

lemma OpenImm.holIsoAt (hf : OpenImm f) (x : X) : HolIsoAt f x := by
  have := hf.prop
  exact hf.morph.holIsoAt_of_etaleAt (hf.morph.arrow.hom.etaleAt _)

lemma Morph.etaleAt_of_holIsoAt (hf : Morph f) (hx : SmoothPt x)
    (hy : SmoothPt (f x)) (h : HolIsoAt f x) : hf.arrow.hom.EtaleAt (supp x) := by
  have ky : (model Y).π.SmoothAt (hf.arrow.pt (points X x)).val.support := by
    rw [hf.arrow_points]
    exact hy
  apply (hf.arrow.hom.etaleAt_iff_holIsoAt hf.arrow.over (x := points X x) hx ky).mpr
  change HolIsoAt hf.arrow.pt _
  have k : HolIsoAt f ((points X).symm (points X x)) := by simpa using h
  exact ((holIsoAt_points _).comp (k.comp (holIsoAt_points_symm _))).congr
    (.of_forall (fun _ => by simp [← hf.arrow_points]))

end OAI.AlgebraicGeometry.ZilberPink.AG
