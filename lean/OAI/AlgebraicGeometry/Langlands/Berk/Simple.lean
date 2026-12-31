module

public import OAI.AlgebraicGeometry.Langlands.Berk.Dimmed
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve
public import OAI.NumberTheory.Langlands.Study.StudyLine
import OAI.AlgebraicGeometry.Langlands.Berk.Relative

/-! # Obtaining charts in the simple case -/

@[expose] public section

noncomputable section
open Set Filter Topology OAI.AlgebraicGeometry.Langlands.Affinoid

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]

theorem bright_disk (hl : Study.LineFacts K) {x : Berk (TateAlg Unit K)}
    (hx : x ∈ inner K _) : Bright K x := by
  let c := (tate_model K).chart
  have hc {z} (hz : BLine.pt z ∈ c.e.source) :
      c.point z (TateAlg.X ()) = z := (tate_model K).point_apply (interior_subset hz)
  refine ⟨c,(tate_model K).inner_iff.mp hx,fun y hy => hl.spot_of_le _ _ hy ?_ ?_,
    fun y hy _ => PuncturedCurves.disk (tate_model K) y hy⟩
  · exact c.study.germ_congr hy (c.regOn_eval (TateAlg.X ()) y hy)
      ((c.source_cn hy).mono (fun _ hz => hc hz))
  intro u hu
  apply Study.mem_line_germ.mpr
  have hu' : Study.ApproxAt c.alg y.cn u := hu hy
  refine hu'.transport tendsto_id (c.source_cn hy) ?_ ?_
  · rintro _ ⟨a,rfl⟩ ε hε
    obtain ⟨p,hp⟩ := TateAlg.denseRange_ofPolynomial.exists_dist_lt a hε
    refine ⟨_,Study.perfOn_mem (Study.mem_poly.mpr ⟨p,rfl⟩),fun z hz => ?_⟩
    have e : (c.point z).comp TateAlg.ofPolynomial = Polynomial.aeval z := by
      ext
      simp [hc hz]
    rw [dist_eq_norm] at hp ⊢
    have := (pt (c.point z)).le_norm _ |>.trans hp.le
    change ‖c.point z _‖ ≤ _ at this
    rw [map_sub,← AlgHom.comp_apply, e] at this
    exact this
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,fun z _ => (pt (c.point z)).le_norm a⟩

open IntermediateField

theorem Dimmed.not_simple [IsUltrametricDist L] (D : Dimmed K L) (he : Emergence K)
    (hl : Study.LineFacts K) {x : L} (hx : Dense (K⟮x⟯ : Set L)) : False := by
  obtain ⟨ε,hε,h⟩ := simple_stable hx
  obtain ⟨E,a,ha,_,hr⟩ := D.prepare
    ((continuous_apply ()).tendsto (fun _ => x) (Metric.ball_mem_nhds x hε)) univ_mem
  have hu : {c : K | ‖c • a ()‖ < 1} ∈ 𝓝 (0 : K) :=
    (continuous_id'.smul continuous_const).norm.tendsto _ (gt_mem_nhds (by simp))
  have hn : ∀ᶠ c in 𝓝[≠] (0 : K), c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c,hc,hc'⟩ := (hn.and (mem_nhdsWithin_of_mem_nhds hu)).exists
  let f := TateAlg.eval K (fun _ : Unit => c • a ())
    (fun _ => PowerBounded.of_norm_le_one hc'.le)
  let t := c⁻¹ • TateAlg.X (A := K) ()
  have ht : f t = a () := by simp [f,t,hc]
  refine he E f (IsCurve.disk K) ⟨t,ht ▸ hr ()⟩
    (fun J hc hj => h J hc _ ?_ ha)
    (bright_disk hl (map_mem_inner f E.inner))
  change E.val (a ()) ∈ J
  exact ht ▸ hj t

end OAI.AlgebraicGeometry.Langlands.Berk
