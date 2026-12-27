module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Light

/-!
# Étale restriction for maps of curves
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

open Sch QP

theorem exists_finite_open (f : Y ⟶ B) (fin : IsFinite f.hom.scheme.left)
    (hy : Y.Dim 1) (hb : B.Dim 1) (h : ConnectedSpace (B.space.pt v)) :
    ∃ (V W : QP k) (j : V ⟶ B) (i : W ⟶ Y) (g : W ⟶ V),
      PB i g f j ∧ IsOpenImmersion j.hom.scheme.left ∧
      IsDominant j.hom.scheme.left ∧ ConnectedSpace (V.space.pt v) ∧
      Etale g.hom.scheme.left ∧ IsFinite g.hom.scheme.left ∧
      ∀ b, b ∈ Set.range (j.hom.app v) ↔ Light f b := by
  have ev := eventually_light f hy hb h
  obtain ⟨A,ha,le⟩ := Cell.clean_open f ev
  let V := B.onOpen A inferInstance
  let W := Y.onOpen (A.pull f.hom) inferInstance
  let j := B.incl A inferInstance
  let i := Y.incl (A.pull f.hom) inferInstance
  let g : W ⟶ V := ⟨A.restrict f.hom⟩
  have pb : PB i g f j := PtPullback.of ((realizes_incl A inferInstance).pb
    (p := g) (u := f) (realizes_incl _ inferInstance) rfl).pb.flip
  have range (b : B.space.pt v) : b ∈ Set.range (j.hom.app v) ↔ Light f b :=
    (A.range_ι_app b).trans (ha b)
  have := Cell.infinite_pt (v := v) hb inferInstance
  obtain ⟨b,hb'⟩ := ev.exists
  obtain ⟨p,-⟩ := (range b).mpr hb'
  refine ⟨V,W,j,i,g,pb,inferInstance,?_,Cell.connected_open j h ⟨p⟩,
    Cell.etale_restrict f A le, MorphismProperty.of_isPullback pb.scheme fin, range⟩
  have : AlgebraicGeometry.IsIntegral (B.space.bc v).scheme.left := Cell.integral (B.bc v) h
  obtain ⟨⟨_,_⟩,_⟩ := B.space.fpqc_bcProj (ff_field v)
  have := (B.space.bcProj v).surjective.irreducibleSpace (B.space.bcProj v).continuous
  exact ⟨j.hom.scheme.left.isOpenEmbedding.isOpen_range.dense
    ⟨_,Set.mem_range_self (V.space.support p)⟩⟩

end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
