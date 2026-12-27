module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Drop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Gluing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

noncomputable section

namespace BSD.P3.Pocket.Gear
open Stars Raw SharedCat

variable (g : Gear)

public abbrev base := g.node.base g.C.model.axes

variable {g}

namespace Bed

section
variable {ι G : Type} [Group G] {p : Aster ι G → Prop} {b : Base ι G}
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {X : Subtype p ⥤ C}
    (E : C ⥤ D) [E.Full] [E.Faithful]
    [PreservesFiniteLimits E]

omit [Abelian D] in
private theorem di (s : Subdivision (X ⋙ E)) : Subdivision X where
  empty a t := by
    rw [IsZero.iff_id_eq_zero]
    apply E.map_injective
    exact (s.empty a t).eq_of_src ..
  pullback c h := .of_map E (by unfold Stars.arrow; rw [← X.map_comp,← X.map_comp]; rfl)
    (s.pullback c h)

private theorem reflect (h : Regular (X ⋙ E) b) : Regular X b := by
  obtain ⟨Y⟩ := (di E h.subdiv).exists_extension h.domain
  obtain ⟨Z,z⟩ := h.exists_epic
  refine ⟨h.domain,Y,?_⟩
  have a : EpicShrink (Y.wide ⋙ E) :=
    z.transport (Z.mapIso h.domain (Y.post E) (Iso.refl _))
  intro A B u f r
  exact E.epi_of_epi_map (a u f r)

variable [LinearOrder ι] [E.Additive] {r : ℝ} {bw : ι → ℝ}

private theorem back (h : Stable (X ⋙ E) b r bw) : Stable X b r bw where
  stage := h.stage
  regular := reflect E h.regular
  insert := by
    intro J c t n hn
    have e := (h.insert c t n hn).of_iso ((cubeFr J).cochainIso E (c.stars ⋙ X)).symm
    rw [HomologicalComplex.exactAt_iff] at *
    exact E.reflects_exact_of_faithful _ e
end

variable (w : g.Bed)

public theorem regular : Regular w.sys g.base :=
  reflect Ind.yoneda ((g.station.regularYC .f g.D).transport w.shadow.symm)

attribute [local instance] Abelian.hasFiniteBiproducts

public theorem viewpoint : ∃ F : FaceLimit w.sys, MatchesFace g.station g.D F.diagram := by
  let G := (Fold.choose (w.regular.subdiv.post Pro.const)).limit
  have : PreservesLimitsOfSize.{0,0} (collapse g.C) :=
    preservesLimits_of_finite_and_cofiltered _
  let k := (G.post (collapse g.C)).complete.transport (Functor.isoWhiskerLeft w.sys
    (Pro.constCompExtensionIso (𝟭 _)))
  have t : (w.sys ⋙ Pro.const) ⋙ lodge g.C ≅ g.formal ⋙ Pro.const :=
    Functor.isoWhiskerLeft w.sys (Pro.constCompMapIso Ind.yoneda) ≪≫
      Functor.isoWhiskerRight w.shadow Pro.const
  have u : G.diagram ⋙ lodge g.C ≅ g.station.facesYC .f g.D :=
    (G.post (lodge g.C)).mapIso (g.station.limitYC .f g.D) t
  refine ⟨k.toFaceLimit, G.diagram, ⟨u⟩, rfl, fun J sub i hi => ?_⟩
  have h := back Ind.yoneda ((g.station.stableYC .f g.D).transport w.shadow.symm)
  exact G.constant (h.post Pro.const) sub (-1) i (by omega)

end Bed
end BSD.P3.Pocket.Gear

end
end OAI.NumberTheory.BirchSwinnertonDyer
