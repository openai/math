module

public import OAI.AlgebraicGeometry.ZilberPink.Interpretation
import OAI.AlgebraicGeometry.ZilberPink.Assembly.AnalyticQuotient
import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeProjective
import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.AlgebraicGeometry.ZilberPink.Assembly.Ambient
import OAI.AlgebraicGeometry.ZilberPink.Listing.Projective
import OAI.AlgebraicGeometry.ZilberPink.Assembly.DecodeFlag

/-!
# Supplementary checks on reading the statements
-/

namespace OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Analytic Effective
open AG _root_.AlgebraicGeometry PSpace Filter Topology

namespace Pink
open OAI.NumberTheory.Transcendence.Groups DirectSum
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Via the weight toolkit in Domains (especially
WeightReality, HueAdj and Shadow). -/
private theorem hodgeReading : HodgeReading where
  splitting G h := by
    dsimp
    simp only [Hodge.adjEig_eq, Prod.mk.eta]
    refine ⟨?_, ?_, ?_⟩
    · refine h.adj.internal.iSupIndep_map ?_
      rw [show LinearMap.ker G.inLie = ⊥ from LinearMap.ker_eq_bot.mpr Subtype.val_injective]
      exact GradedSub.bot _
    · refine h.adj.finite.subset fun i hi he => ?_
      exact hi (by rw [he, Submodule.map_bot])
    · rw [← Submodule.map_iSup, h.adj.exhaust, ← LinearMap.range_eq_map]
      exact Submodule.range_subtype _
  mirror G h U hc cl rat norm le real types weights := by
    let u : G.QSub := { sub := U, closed := cl, rational := rat, le := le.trans G.unipRad.le }
    have v : h.WeightReality u :=
      ⟨hc, ⟨norm, (QGrp.QSub.le_iff _ _).mpr le⟩,
        (h.shape_iff_weights u.le).mpr ⟨types,weights⟩, real⟩
    refine ⟨v.mhs, ?_⟩
    intro p q
    simp only [Hodge.adjEig_eq, Prod.mk.eta, ← Submodule.map_iSup, ← Submodule.map_sup]
    rintro X ⟨x,hx,rfl⟩
    exact ⟨G.lieCc x,v.mirror_adj.map_le (p,q) ⟨x,hx,rfl⟩,rfl⟩

end Pink

public theorem interpretation : Interpretation where
  dimension S _ Z h := by
    have top : topologicalKrullDim (schClosure Z) < ⊤ :=
      (topologicalKrullDim_subspace_le _ _).trans_lt
        ((model S).π.topologicalKrullDim_lt_top)
    have bot : topologicalKrullDim (schClosure Z) ≠ ⊥ := by
      intro e
      obtain ⟨x,hx⟩ := h
      exact WithBot.coe_ne_bot (le_bot_iff.mp (
        (dim_subset_le_iff isClosed_schClosure.isLocallyClosed _).mp e.le
          (supp x) (subset_closure ⟨_,hx,rfl⟩)))
    unfold dimZ
    obtain ⟨d,e⟩ := WithBot.ne_bot_iff_exists.mp bot
    rw [← e] at top ⊢
    have hd : d < ⊤ := WithBot.coe_lt_coe.mp top
    rw [WithBot.unbotD_coe, ← WithBot.coe_natCast, ENat.natCast_toNat hd.ne]
  diff _ _ special _ := defect_cast special
  hilbert _ Z _ :=
    ⟨by rintro rfl; exact Degree.projHilbertPoly_spec Z, Degree.projHilbertPoly_unique⟩
  degree _ := Degree.projDegree_cast
  irreducible _ _ h := ⟨Degree.projDegree_pos h, Degree.projHilbertPoly_dim h⟩
  decoder := decodeAlg_graph
  polys n := surjective_decodePoly _ n surjective_decodeComplex
  repr _ := Listing.unique_norm
  formulas _ p := (Listing.exists_projective_iff _).mp ⟨p,rfl⟩
  ambient _ _ _ p i _ j _ := Pink.AmbientAgreement.sheaf p _ j
  analytic D K _ _ p q r law := ⟨law.hol p q, law.stalk p q K D.hol_act r⟩
  manifold D := ⟨D.manifold, D.t2⟩
  faithful D x := (D.local_inj x).mono fun _ h k => h (D.h_inj _ _ k)
  flag D x U hU := by
    let m := Pink.PointedDomain.mk D x
    obtain ⟨f,r,hol,b⟩ := Pink.PointedDomain.flag_open m.pt
    have incl : Subtype.val (f 1) = x := congrArg Subtype.val r
    rw [← incl] at hU
    filter_upwards [((continuous_subtype_val.tendsto _).comp hol.self_of_nhds.1) hU, b]
      with g h e using ⟨(f g).val, h, e⟩
  components _ _ := by apply MvPolynomial.homogeneousSubmodule_fg
  charts _ x := ⟨exists_inChart x, fun _ h _ => h.rep_iff⟩
  plots := Pink.plots
  hodge := Pink.hodgeReading
  analyticTopology _ _ _ _ _ := Scheme.pt.tendsto_iff
  analyticPlots X _ u t k := by
    rw [← regAt_cn, Scheme.pt.regAt_iff]
    simp only [regAt_cn, plotAt_model]

end OAI.AlgebraicGeometry.ZilberPink
