module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.BasisRatio.Ratio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Coordinate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
Marked chart with section ratio a pure power.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology

open scoped BSD.Common.Analytic PowerSeries
namespace BasisRatio


lemma inverse {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) :
    ∃ g : ℂ → ℂ, g (f x) = x ∧ AnalyticAt ℂ g (f x) ∧
      map g (𝓝 (f x)) = 𝓝 x ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  have hf := h.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hf.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  exact ⟨e.symm, e.left_inv hx,
    e.analyticAt_symm' hx h hf.hasFDerivAt.fderiv, e.symm_map_nhds_eq hx,
    (e.open_target.eventually_mem (e.map_source hx)).mono (fun _ hz => e.right_inv hz)⟩

lemma normalize {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) {n : ℕ} (hn : 0 < n)
    (ho : analyticOrderAt f 0 = n) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧
      map g (𝓝 0) = 𝓝 0 ∧ ∀ᶠ z in 𝓝 0, f (g z) = z^n := by
  obtain ⟨v,hv,hv0,e⟩ := h.analyticOrderAt_eq_natCast.mp ho
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (v 0) hn
  have hne : x ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hx; exact hv0 hx.symm
  obtain ⟨u,hu,ha,_,he⟩ := inverse (f:=fun z => z^n) (x:=x) (by fun_prop) (by simp [hne,hn.ne'])
  rw [hx] at hu ha he
  let p : ℂ → ℂ := id * (u ∘ v)
  have hd : deriv p 0 ≠ 0 := by
    unfold p
    rw [((hasDerivAt_id (0:ℂ)).mul (ha.comp hv).differentiableAt.hasDerivAt).deriv]
    simp [hu,hne]
  obtain ⟨g,hg,hga,hgm,hge⟩ := inverse (f:=p) (analyticAt_id.mul (ha.comp hv)) hd
  rw [show p 0 = 0 by simp [p]] at hg hga hgm hge
  refine ⟨g,hg,hga,hgm,?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := hgm.le
  filter_upwards [ht.eventually e,ht.eventually (hv.continuousAt.eventually he),hge]
    with z hz hzz hgz
  change _ = (g z - 0)^n * _ at hz
  rw [hz,sub_zero,← hzz,← mul_pow]
  exact congrArg (· ^ n) hgz

open AlgebraicGeometry Sch

variable {X Y : Sch ℂ}


lemma affine_coord (q : X ⟶ (GS.Ga ℂ).space) [Etale q.scheme.left] (x : X.pts ℂ) :
    ∃ d : ℂ → X.pts ℂ, d 0 = x ∧ map d (𝓝 0) = 𝓝 x ∧ X.AnalyticPtAt d 0 ∧
      ∃ a : ℂ, ∀ᶠ z in 𝓝 0, (q.onPts ℂ (d z) : ℂ) = z + a := by
  obtain ⟨e,hx,he⟩ := q.isLocalHomeomorph_app (.id ℂ) x
  let a : ℂ := e x
  let u : ℂ → (GS.Ga ℂ).space.pt (.id ℂ) := fun z => (z+a : ℂ)
  have hu : map u (𝓝 0) = 𝓝 (e x) := by
    exact (map_add_right_nhds_zero a).trans
      (congrArg (fun t : TopologicalSpace ℂ => @nhds _ t a) (GS.Ga.pointTopology_eq (.id ℂ)).symm)
  let d := e.symm ∘ u
  have hd : d 0 = x := by
    unfold d; rw [Function.comp_apply,show u 0 = e x from zero_add a,e.left_inv hx]
  have hm : map d (𝓝 0) = 𝓝 x := by
    rw [← e.symm_map_nhds_eq hx,← hu,Filter.map_map]
  have heq : u =ᶠ[𝓝 0] (fun t => q.onPts ℂ (d t)) := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, u t ∈ e.target from
      hu.le (e.open_target.mem_nhds (e.map_source hx))] with t ht
    change _ = q.app (.id ℂ) _
    rw [he]
    exact (e.right_inv ht).symm
  refine ⟨d,hd,hm, q.analyticPtAt_of_etale ?_ ?_, a, heq.symm⟩
  · rw [ContinuousAt,hd]; exact hm.le
  · have ha : (GS.Ga ℂ).space.AnalyticPtAt u 0 :=
      (GS.Ga.analyticPtAt_iff (.id ℂ) (x:=fun z : ℂ => z+a)).mpr (by fun_prop)
    exact ha.congr heq

lemma affine_regular (q : X ⟶ (GS.Ga ℂ).space) [Etale q.scheme.left]
    (p : X.pt (familyBase 0)) (a : ℂ)
    (h : ∀ᶠ z in 𝓝 0, (q.onPts ℂ (X.analyticFamily (.id ℂ) 0 p z) : ℂ) = z+a) :
    X.RegularArc (arc p) := by
  rw [← q.regularArc_iff,regularArc_ga]
  let v : analyticRing ℂ (0:ℂ) := q.app _ p
  have e : v.val =ᶠ[𝓝 0] (id + fun _ : ℂ => a) := by
    filter_upwards [h] with z hz
    exact (analyticFamily_app q p z).trans hz
  have e' : q.onPts _ (arc p) = (taylor 0 v.val : ℂ⟦X⟧) := q.naturality _ (polyHom_comp 0) p
  rw [e',taylor_congr e,taylor_add analyticAt_id analyticAt_const,taylor_const,taylor_id]
  simp [PowerSeries.coeff_X]

variable [X.IsCurve] [SmoothOfRelativeDimension 1 X.scheme.hom] {L : LineBundle X} {s t : L.Section}

lemma coord_ratio {x : X.pts ℂ} (hx : On s x) (t : L.Section) :
    ∃ d : ℂ → X.pts ℂ, d 0 = x ∧ map d (𝓝 0) = 𝓝 x ∧ X.AnalyticPtAt d 0 ∧
      analyticOrderAt (ratio s t ∘ d) 0 = t.order x := by
  obtain ⟨c,q,hx',_⟩ := X.exists_ga_chart x
  obtain ⟨y,rfl⟩ := (c.contains_iff_range x).mp hx'
  obtain ⟨b,hb,hm,ha,v,hv⟩ := affine_coord q y
  subst y
  let u := c.hom
  let d := u.onPts ℂ ∘ b
  have hd := ha.app u
  refine ⟨d,rfl,?_,hd,?_⟩
  · unfold d
    rw [← Filter.map_map,hm]
    exact (u.isOpenEmbedding_app _).map_nhds_eq _
  obtain ⟨p,hp,hpe⟩ := witness ha (s:=s.pull u) hx
  let p' := u.app _ p
  have hp' : On s p' := hp
  have e : X.analyticFamily (.id ℂ) 0 p' =ᶠ[𝓝 0] d := by
    filter_upwards [hpe] with z hz
    exact (analyticFamily_app u p z).trans (congrArg _ hz)
  have hreg : X.RegularArc (arc p') := by
    rw [show arc p' = u.onPts _ (arc p) from (u.naturality _ (polyHom_comp 0) p).symm,
      u.regularArc_iff]
    refine affine_regular q p v ?_
    filter_upwards [hpe,hv] with z hz hv
    exact (congrArg (q.onPts ℂ) hz).trans hv
  let par := hreg.param (arc_center e)
  change analyticOrderAt _ _ = t.order (d 0)
  rw [t.order_param par (framed s (arc p') (arc_on hp')).frame]
  rw [← order_taylor (ratio_analytic (d:=d) t hd hx), ← ratio_arc hp' e, ratio_ok _ (arc_on hp')]
  rfl

public lemma radial {x : X.pts ℂ} (hx : On s x) {n : ℕ} (hn : 0 < n) (ho : t.order x = n) :
    ∃ d : ℂ → X.pts ℂ, d 0 = x ∧ map d (𝓝 0) = 𝓝 x ∧ X.AnalyticPtAt d 0 ∧
      ∀ᶠ z in 𝓝 0, ratio s t (d z) = z^n := by
  obtain ⟨c,rfl,hm,ha,h⟩ := coord_ratio hx t
  obtain ⟨g,hg,hga,hgm,he⟩ := normalize (ratio_analytic t ha hx) hn (h.trans ho)
  exact ⟨c ∘ g, by rw [Function.comp_apply,hg], by rw [← Filter.map_map,hgm,hm],
    (show X.AnalyticPtAt c (g 0) from hg.symm ▸ ha).comp hga, he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.BasisRatio
