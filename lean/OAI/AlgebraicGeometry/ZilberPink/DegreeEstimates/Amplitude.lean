module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.AreaGroup
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Motion

/-!
# AreaGroup amplitude
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Filter _root_.Topology Set AG

variable {ι : Type} [Fintype ι] {T : Tile} {d : ℕ} {X : AffineSystem (T.ipow d)}
    {π : T.ipow d → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ}

theorem rank_sym (s : T.Spec) (g : X.Good) (t : Tuned T X) (h : InArea X π j r x) :
    orbitRank (tangent (sym X π j r x)) (piece X π j x).F =
      T.a ((fun y => y ∘ π) '' r.hull x) := by
  let p : (ι → ℂ) → T.Pow d := fun y => y ∘ π
  have mp : Morph p := Morph.pi fun _ => Morph.id.apply _
  apply le_antisymm
  · have := isConnected_iff_connectedSpace.mp h.connected
    obtain ⟨y,hy,e⟩ := attains_sym g h
    have k := g.orbitRank_const
      ((g.continuousOn j).comp mp.continuous.continuousOn
        (show MapsTo p (area X π j r x) _ from fun _ => area_sector)).domRestrict
      (fun z => le_sym z.prop) (rational_sym g h) ⟨x,h.self⟩ ⟨y,hy⟩
    refine k.trans_le ?_
    rw [← e]
    change mtRank _ ≤ _
    rw [t.rank, g.section_lift j _ (area_sector hy)]
    exact amplitude_mono _ (singleton_subset_iff.mpr ⟨_,area_hull hy,rfl⟩)
  · obtain ⟨q,hq⟩ := r.exists_stem h.mem
    obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp ((hq.tendsto.eventually (h.germ g)).and
      hq.analytic.eventually_analyticAt)
    let U := Metric.ball (r.param x) ε
    have hu : r.param x ∈ U := Metric.mem_ball_self hε
    have a : AnalyticOnNhd ℂ (p ∘ q) U :=
      fun _ hw => analyticAt_pi_iff.mpr (fun k => analyticAt_pi_iff.mp (b hw).2 (π k))
    have mem w (hw : w ∈ U) : q w ∈ area X π j r x := (b hw).1
    have m := motion s g t Metric.isOpen_ball ((convex_ball ..).isConnected ⟨_,hu⟩) a
      (fun _ hw => area_sector (π := π) (mem _ hw)) (rational_sym g h)
      (fun _ hw => le_sym (π := π) (mem _ hw)) hu
    have e : AG.zcl (q '' U) = r.hull x := by
      refine r.zcl_eq h.mem ?_ (image_subset_iff.mpr fun _ hw => area_hull (mem _ hw))
      exact hq.eventually_iff.mpr ((Metric.isOpen_ball.eventually_mem hu).mono fun _ => mem_image_of_mem _)
    rw [← e]
    refine ((amplitude_stable _).congr (zcl_image_zcl mp)).trans_le ?_
    rw [image_image]
    rwa [Function.comp_apply, hq.center] at m

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
