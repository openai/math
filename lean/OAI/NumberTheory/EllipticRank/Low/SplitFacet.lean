module
public import OAI.NumberTheory.EllipticRank.Low.Polish

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj

section
variable {G : Scale} {K : Sig G} {C : HX G K} {X Y : C.Obj}

def subIso (F : X ≃ₕ Y) (U : X.Sub) : U.obj ≃ₕ (F.image U).obj where
  hom := F.hom.subMap _ _ le_rfl
  bijective := by
    constructor
    · intro s x y h
      apply U.inc_injective
      apply F.injective
      simpa using congrArg (fun z => (F.image U).inc z) h
    · intro s y
      obtain ⟨x,hx,e⟩ := Hom.mem_image.mp ((F.image U).inc_mem y)
      obtain ⟨x,rfl⟩ := Sub.exists_inc hx
      exact ⟨x,(F.image U).inc_injective (by simpa)⟩

@[legal] theorem legal_subIso : Legal (@subIso G K C) := by unfold subIso; legal

def quotientIso (F : X ⟶ₕ Y) (k : F.Surjective) : F.ker.quo ≃ₕ Y where
  hom := F.desc _ le_rfl
  bijective := by
    constructor
    · intro s x y h
      obtain ⟨x,rfl⟩ := F.ker.proj_surjective x
      obtain ⟨y,rfl⟩ := F.ker.proj_surjective y
      simpa [Sub.proj_eq,sub_eq_zero]
        using h
    · intro s y
      obtain ⟨x,rfl⟩ := k y
      exact ⟨_,Hom.desc_proj ..⟩

@[legal] theorem legal_quotientIso : Legal (@quotientIso G K C) := by unfold quotientIso; legal

end

namespace Booth.Facet

variable {b : Booth} {p : b.P} {a : b.W} {X Y : b.Q.H.Obj}
  (h : b.Facet p a X) (U : X.Sub)

theorem lit_into :
    h.lit.gate.Matches (h.plate.image U) (h.into U) :=
  h.test.mp (h.match_into U)

abbrev sub : b.Facet p a U.obj :=
  ⟨_,_,h.lit.sub (h.lit_into U),subIso h.plate U⟩

@[legal] theorem legal_sub : Legal (@sub b) := by
  legal_intro I p hp a ha X hX h hh U hU
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (show Plot (fun i => (h i).high.sub ((h i).plate.image (U i))) from by legal)
  · exact (show Plot (fun i => (h i).low.sub ((h i).into (U i))) from by legal)
  · exact (show Plot (fun i => subIso (h i).plate (U i)) from by legal)

theorem gate_sub : (h.sub U).gate = (h.match_into U).obj := by
  have triangle : (h.plate.image U).inc.comp (h.sub U).plate.hom = h.plate.hom.comp U.inc := by
    ext
    rw [Hom.comp_apply,Hom.comp_apply]
    exact Hom.inc_subMap _ _ _ le_rfl _
  have inc : (h.sub U).lit.gate.Maps h.lit.gate
      (h.plate.image U).inc (h.into U).inc := by
    change (h.lit.sub (h.lit_into U)).gate.Maps _ _ _
    rw [h.lit.gate_sub]
    exact (h.lit_into U).inc
  have m : (h.sub U).gate.Maps h.gate U.inc (h.into U).inc := by
    apply Portal.Maps.cancel_mono _ h.maps_plate h.plate.injective
    rw [← triangle,Hom.id_comp, ← Hom.comp_id (h.into U).inc]
    exact inc.comp (h.sub U).maps_plate
  apply Portal.ext; apply AddEquiv.ext; intro z
  exact (h.into U).inc_injective ((m z).symm.trans ((h.match_into U).inc z))

/-- Inherit a chart via a surjection. -/
def via (F : X ⟶ₕ Y) (k : F.Surjective) : b.Facet p a Y :=
  let f := F.comp h.plate.symm.hom
  let m := h.lit.match_unpack f.ker _ (b.hit_melt (h.lit.has f.ker))
  ⟨_,_,h.lit.quo m,(quotientIso f (k.comp h.plate.symm.surjective)).symm⟩

@[legal] theorem legal_via : Legal (@via b) := by
  legal_intro I p hp a ha X hX Y hY h hh F hF k hk
  let f i := (F i).comp (h i).plate.symm.hom
  refine ⟨⟨?_,?_⟩,?_⟩
  · change Plot (fun i => (h i).high.quo (f i).ker)
    legal
  · refine ⟨?_,?_⟩
    · exact (show Plot (fun i => (h i).low.n) from by legal)
    · exact (show Plot (fun i => b.melt (a := a i) (p i) (f i).ker.zone) from by legal)
  · exact (show Plot (fun i => (quotientIso (f i) ((k i).comp (h i).plate.symm.surjective)).symm)
      from by legal)

end Booth.Facet
