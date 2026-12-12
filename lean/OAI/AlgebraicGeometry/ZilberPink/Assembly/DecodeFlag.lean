module

public import OAI.AlgebraicGeometry.ZilberPink.Pink
import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
import OAI.AlgebraicGeometry.ZilberPink.Pink.RepresentationSum

/-!
# Plots using the ambient flag

Supplementary reading check: can test plots even using just variation in
the ambient flag manifold. Via the ambient negative Lie cell.

Based on the flag-chart theory in `Domains` (`Face`, `Window`), including
adaptations of code e.g. from `FaceMap`, `Emboss`.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic QGrp Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Satin Plot

section
open scoped Matrix.Norms.Operator
open PointedDomain

private lemma recovery (D : Datum) (x : D.X) {G : QGrp} (f : D.P.Hom G)
    (inj : Function.Injective f) :
    ∃ u : G → D.X, HolAt u 1 ∧ ∀ᶠ z in 𝓝 ((1 : G), x),
      Align z.1 ((D.h x).map f) ((D.h z.2).map f) → u z.1 = z.2 := by
  let m := PointedDomain.mk D x
  obtain ⟨v⟩ := face_exists m.pt
  let h := (D.h x).map f
  obtain ⟨w⟩ := h.window
  -- Negative cell of the smaller group maps into that of the larger.
  have im := (D.h x).map_adj_part f h (fun _ => rfl) (fun i => i.1 < 0)
  let R : black m.pt →ₗ[ℂ] h.night :=
    f.d.toLinearMap.restrict fun _ hp => (im.le ⟨_,hp,rfl⟩).2
  have injR : Function.Injective R := fun _ _ e =>
    Subtype.ext (f.inj_d inj (congrArg Subtype.val e))
  obtain ⟨S,L⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injR)
  let F := Subtype.val ∘ v.chart
  refine ⟨F ∘ S ∘ w.eye, ?_, ?_⟩
  · have hf : HolAt F 0 := regAt_subtype_val.comp v.hol
    have ez : S (w.eye 1) = 0 := by rw [w.eye_one,map_zero]
    have pre : HolAt (S ∘ w.eye) 1 := (regAt_clm S.toContinuousLinearMap).comp w.hol
    exact RegAt.comp (by rw [Function.comp_apply, ez]; exact hf) pre
  have maps : Filter.map F (𝓝 0) = 𝓝 x := by
    rw [← Filter.map_map,v.nhds,map_nhds_subtype_val]
    exact nhdsWithin_eq_nhds.mpr ((D.component_open x).mem_nhds mem_connectedComponent)
  -- If g near 1 aligns x with chart(p), the ambient cell-coordinate
  -- of g must therefore be R p; use a linear left inverse to read p.
  rw [nhds_prod_eq, ← maps, prod_map_right, ← nhds_prod_eq, eventually_map]
  have t := continuous_fst.tendsto ((1 : G), (0 : black m.pt))
  have s := continuous_snd.tendsto ((1 : G), (0 : black m.pt))
  have r : Tendsto R (𝓝 0) (𝓝 0) := by simpa using R.continuous_of_finiteDimensional.tendsto 0
  have a : Tendsto Subtype.val (𝓝 (0 : h.night)) (𝓝 0) := continuous_subtype_val.tendsto _
  filter_upwards [s.eventually v.align,
    (r.comp s).eventually w.left,
    (t.prodMk_nhds (G.tendsto_ex.comp (a.comp (r.comp s)))).eventually w.unique]
  rintro ⟨g,p⟩ e left unique (A : Align g h ((D.h (F p)).map f))
  have B : Align (G.ex (R p).val) h ((D.h (F p)).map f) := by
    change Align (G.ex (f.d p.val)) _ _
    rw [← f.map_ex]
    exact e.map f
  have eye : w.eye g = R p := (unique (A.inv.mul B)).trans left
  change F (S (w.eye g)) = F p
  have lp : S (R p) = p := DFunLike.congr_fun L p
  rw [eye, lp]

end

public theorem plots (D : Pink.Datum) (k : Reg) (n : ℕ) (p : Cn n → D.X) (z : Cn n) :
    PlotAt k p z ↔ ContinuousAt p z ∧ ∃ g : Cn n → GL D.P.n ℂ, g z = 1 ∧
      (∀ i j, ModelRegAt k (fun t => (g t).val i j) z) ∧
      ∀ᶠ t in 𝓝 z, ∀ j v, v ∈ (D.h (p z)).F j ↔ (g t).val *ᵥ v ∈ (D.h (p t)).F j := by
  constructor
  · intro hp
    obtain ⟨g,hg,gz,e⟩ := D.reg_balanced hp (align_one_iff.mpr rfl)
    exact ⟨hp.continuousAt, fun t => (g t).val, congrArg Subtype.val gz, fun i j =>
      regAt_cn.mp (QGrp.regAt_iff.mp hg i j), e⟩
  rintro ⟨c,g,gz,hg,e⟩
  let G := gl D.P.n
  let f : Cn n → G := fun t => ⟨g t, trivial⟩
  have hf : RegAt k f z := QGrp.regAt_iff.mpr fun i j => regAt_cn.mpr (hg i j)
  have fz : f z = 1 := Subtype.ext gz
  obtain ⟨u,hu,b⟩ := recovery D (p z) D.P.taut D.P.taut_inj
  rw [← fz] at hu b
  have h : RegAt k (u ∘ f) z := (hu.mono k.le_hol).comp hf
  apply regAt_cn.mp
  refine h.congr ?_
  filter_upwards [(hf.continuousAt.prodMk_nhds c).eventually b,e]
  exact fun _ a k => a k
