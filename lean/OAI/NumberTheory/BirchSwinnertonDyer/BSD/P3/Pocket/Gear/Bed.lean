module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsSystems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.PanelTags.Intersection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.ProLimits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Complete

/-!
# Full depth before extending to all stars

The formal sector has a representative without the ind-wrapper.
Take the limit of actual principal parts modulo depth, in Book.
This is an epi quotient of actual by exact limits. We compute its
kernel in IP (`test`), identifying it with the tag quotient on
any slot (`there`). Thus maps and coherent projections from actual
are automatic.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

noncomputable section

namespace BSD.P3.Pocket.Gear
open Raw SharedCat FM
variable (g : Gear)

public abbrev formal := g.station.systemYC .f g.D

public structure Bed where
  sys : g.slot ⥤ Book g.C
  shadow : sys ⋙ Ind.yoneda ≅ g.formal
  pull : g.actual ⋙ Pro.const ⟶ sys
  epi (a) : Epi (pull.app a)
  ker (a) (x : PEl (g.principal a)) :
    ap (pull.app a) x = 0 ↔ ∀ d, x ∈ asP (g.stage a d)

namespace Bed
open Formal Category

section

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

private theorem sameKernel (f : X ⟶ Y) (p : X ⟶ Z) [Epi f] [Epi p]
    (h : ∀ {U} (x : U ⟶ X), x ≫ f = 0 ↔ x ≫ p = 0) :
    ∃ e : Y ≅ Z, f ≫ e.hom = p := by
  obtain ⟨a,t⟩ : ∃ a, f ≫ a = p :=
    ⟨_,(IsSES.kernel f).g_desc p ((h _).mp (kernel.condition f))⟩
  obtain ⟨b,s⟩ : ∃ b, p ≫ b = f :=
    ⟨_,(IsSES.kernel p).g_desc f ((h _).mpr (kernel.condition p))⟩
  exact ⟨⟨a,b,by rw [← cancel_epi f,← assoc,t,s,comp_id],
    by rw [← cancel_epi p,← assoc,s,t,comp_id]⟩,t⟩

/-- Compare an epi with a flag quotient (bounded=actual). -/
private theorem flag (p : X ⟶ Y) [Epi p] (t : FTag X)
    (m : IsIso t.ba)
    (h : ∀ {U} (x : U ⟶ X), Feeds t.ka x ↔ x ≫ p = 0) :
    ∃ e : Y ≅ t.f, t.ba ≫ p ≫ e.hom = t.bf := by
  simp_rw [← assoc]
  apply sameKernel
  intro U x
  rw [← assoc,← h]
  constructor
  · rintro ⟨y,hy⟩
    have e : y ≫ t.kb = x := by rw [← cancel_mono t.ba,assoc,t.kb_ba,hy]
    rw [← e,assoc,t.ses.zero,comp_zero]
  · intro z
    refine ⟨t.ses.lift x z, ?_⟩
    rw [← t.kb_ba,← assoc,t.ses.lift_f]

variable {I : Type} [SmallCategory I] [IsCofiltered I] [HasLimitsOfShape I C]
    [HasExactLimitsOfShape I C] {F : I ⥤ C}

private theorem epiLift (c : Cone F) (h : Epi c.π) : Epi (limit.lift F c) := by
  have : Epi (limMap c.π) := inferInstanceAs (Epi (lim.map c.π))
  have := IsCofiltered.isConnected I
  let a : limit ((Functor.const I).obj c.pt) ⟶ c.pt :=
    (isLimitConstCone I c.pt).lift (limit.cone _)
  have e : a ≫ limit.lift F c = limMap c.π := by
    apply limit.hom_ext
    intro j
    have t : a ≫ 𝟙 _ = limit.π _ j := (isLimitConstCone I c.pt).fac (limit.cone _) j
    rw [comp_id] at t
    rw [assoc,limit.lift_π,t,limMap_π]
  exact epi_of_epi_fac e

end

section

variable (a : g.slot)
open Opposite

private abbrev space := g.D.wide a.val g.M.ab
private abbrev jet (d : ℝ) := (space g a).tailsY g.places (fun _ => d)
private abbrev light (d : ℝ) := cokernel.π (jet g a d)

private def lower {d e : ℝ} (h : d ≤ e) :
    cokernel (jet g a e) ⟶ cokernel (jet g a d) :=
  cokernel.desc (jet g a e) (light g a d) (by
    unfold light jet
    rw [← (space g a).tailsInc_Y (fun _ => h),assoc,cokernel.condition,comp_zero])

@[reassoc]
private theorem light_lower {d e : ℝ} (h : d ≤ e) :
    light g a e ≫ lower g a h = light g a d := cokernel.π_desc ..

/-- Principal parts modulo successively deeper tails. -/
private abbrev rests : ℝᵒᵖ ⥤ Curr g.C where
  obj d := cokernel (jet g a d.unop)
  map u := lower g a (leOfHom u.unop)
  map_id d := by rw [← cancel_epi (light g a d.unop),light_lower,comp_id]
  map_comp {d _ _} _ _ := by rw [← cancel_epi (light g a d.unop),light_lower,light_lower_assoc,light_lower]

private abbrev loom := rests g a ⋙ Pro.const

private def canopy : Cone (loom g a) where
  pt := Pro.const.obj (g.principal a)
  π :=
   { app := fun d => Pro.const.map (light g a d.unop)
     naturality := by
       intro i j h
       change 𝟙 _ ≫ _ = Pro.const.map _ ≫ Pro.const.map (lower g a (leOfHom h.unop))
       rw [← Pro.const.map_comp,light_lower,id_comp] }

private abbrev roll := limit (loom g a)

/-- Projection from actual to formal principal parts on a single star. -/
private def out : Pro.const.obj (g.principal a) ⟶ roll g a :=
  limit.lift _ (canopy g a)

private instance : Epi (out g a) := by
  apply epiLift
  rw [NatTrans.epi_iff_epi_app]
  intro d
  change Epi (Pro.const.map (light g a d.unop))
  infer_instance

private theorem out_π (d : ℝᵒᵖ) :
    out g a ≫ limit.π (loom g a) d = Pro.const.map (light g a d.unop) :=
  limit.lift_π _ d

private theorem out_zero (x : PEl (g.principal a)) :
    ap (out g a) x = 0 ↔ ∀ d, x ∈ asP (g.stage a d) := by
  have step (d : ℝᵒᵖ) :
      ap (limit.π (loom g a) d) (ap (out g a) x) = 0 ↔ x ∈ asP (g.stage a d.unop) := by
    rw [← ap_comp,out_π]
    exact ((ExactPair.cokernel (jet g a d.unop)).pel x).trans (asP_image _ _).symm
  constructor
  · exact fun h d => (step (op d)).mp (by rw [h,map_zero])
  · intro h
    have := pro_limits (Curr g.C)
    apply FM.limit_ext (limit.isLimit _)
    intro d
    erw [map_zero]
    exact (step d).mpr (h _)

private theorem test {U : IP g.C} (x : U ⟶ (incl g.C).obj (g.principal a)) :
    x ≫ Ind.yoneda.map (out g a) = 0 ↔
    ∀ d, x ≫ (incl g.C).map (light g a d) = 0 := by
  have step (d : ℝᵒᵖ) :
      (x ≫ Ind.yoneda.map (out g a)) ≫ Ind.yoneda.map (limit.π (loom g a) d) =
        x ≫ (incl g.C).map (light g a d.unop) := by
    erw [assoc,← Functor.map_comp,out_π]; rfl
  constructor
  · intro h d
    exact (step (op d)).symm.trans (by rw [h, zero_comp])
  · intro h
    apply (isLimitOfPreserves Ind.yoneda (limit.isLimit (loom g a))).hom_ext
    intro d
    erw [zero_comp]
    exact (step d).trans (h _)

private abbrev tag := g.D.tagY a g.M.ab

private theorem there :
    ∃ e : Ind.yoneda.obj (roll g a) ≅ (tag g a).f,
      (tag g a).ba ≫ Ind.yoneda.map (out g a) ≫ e.hom = (tag g a).bf := by
  refine flag (Ind.yoneda.map (out g a)) (tag g a) (g.D.ba_Y ..) ?_
  intro U x
  exact (((desk _).per (space g a)).intersection _ _ x).trans (test g a x).symm

private def mist : Ind.yoneda.obj (roll g a) ≅ g.formal.obj a :=
  (there g a).choose

@[reassoc]
private theorem out_mist :
    (tag g a).ba ≫ Ind.yoneda.map (out g a) ≫ (mist g a).hom = (tag g a).bf :=
  (there g a).choose_spec

end

end Bed

variable {g} {a b : g.slot}

section
variable {C : Type*} [Category* C] [Abelian C]

public theorem bare (P : Venue g.C.model.axes C g.node) (u : a ⟶ b) :
    (g.station.transport.system P).map u = g.station.transport.arrow P (leOfHom u) := by
  have t := g.station.transport.sandwich P u
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _ at t
  rwa [Category.id_comp,Category.comp_id] at t
end

namespace Bed
open Formal Category

private abbrev hues (g : Gear) (c : Child) := g.station.systemYC c g.D

private theorem relates (u : a ⟶ b) :
    (tag g a).Relates (tag g b) ((incl g.C).map (g.actual.map u))
      (fun c => (hues g c).map u) := by
  apply ((g.D.venueYTag g.S).arrow_relates g.station.transport (leOfHom u)).congr
  · exact congrArg _ (bare _ u).symm
  · exact fun _ => (bare _ u).symm

private def rollMap (u : a ⟶ b) : roll g a ⟶ roll g b :=
  Ind.yoneda.preimage ((mist g a).hom ≫ g.formal.map u ≫ (mist g b).inv)

private theorem mist_natural (u : a ⟶ b) :
    Ind.yoneda.map (rollMap u) ≫ (mist g b).hom =
      (mist g a).hom ≫ g.formal.map u := by
  rw [rollMap,Functor.map_preimage,assoc,assoc,Iso.inv_hom_id,comp_id]

@[reassoc]
private theorem crossing (u : a ⟶ b) :
    Pro.const.map (g.actual.map u) ≫ out g b = out g a ≫ rollMap u := by
  have : IsIso (tag g a).ba := g.D.ba_Y ..
  apply Ind.yoneda.map_injective
  rw [← cancel_mono (mist g b).hom,Functor.map_comp,Functor.map_comp,
      assoc,assoc,mist_natural]
  exact (cancel_epi (tag g a).ba).mp <|
    ((relates u).ba_assoc _).symm.trans <|
    (congrArg ((hues g .b).map u ≫ ·) (out_mist g b)).trans <|
    (relates u).bf.symm.trans (out_mist_assoc g a _).symm

variable (g)

private abbrev new : g.slot ⥤ Book g.C where
  obj := roll g
  map := rollMap
  map_id i := by
    rw [← cancel_epi (out g i),← crossing,g.actual.map_id,Pro.const.map_id,id_comp,comp_id]
  map_comp {i _ _} u v := by
    rw [← cancel_epi (out g i),← crossing,← crossing_assoc,← crossing,
        g.actual.map_comp,Pro.const.map_comp,assoc]

public theorem found : Nonempty g.Bed :=
  ⟨{ sys := new g
     shadow := NatIso.ofComponents (mist g) (fun u => mist_natural u)
     pull := ⟨out g,fun _ _ => crossing⟩
     epi := fun a => inferInstanceAs (Epi (out g a))
     ker := out_zero g }⟩

end Bed
end BSD.P3.Pocket.Gear

end
end OAI.NumberTheory.BirchSwinnertonDyer
