module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.LeafDimension
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Retract
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.OrbitInterior
import OAI.AlgebraicGeometry.ZilberPink.AG.HolImage
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank

/-!
# The leaf

Produce a motion on the level whose projected image
has Zariski dimension at least the bandwidth.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology Module

lemma deriv_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x} (h : AnalyticAt ℂ f x)
    {U : Set E} (hu : U ∈ 𝓝 x) :
    finrank ℂ (fderiv ℂ f x).range ≤ dimZ (f '' U) := by
  obtain ⟨p,y,hy⟩ := interior_proj_near h.hasStrictFDerivAt hu
  have e := zcl_pi_of_germ (mem_interior_iff_mem_nhds.mp hy)
  have d := dimZ_image_le (show Morph (fun z : ι → ℂ => z ∘ p) from
    Morph.pi fun _ => Morph.id.apply _) (f '' U)
  rwa [image_image, ← dimZ_zcl, e, dimZ_univ_pi_complex, Nat.card_fin] at d

namespace OptimizationInput.PairedAreas

variable {q : OptimizationInput} {bnd : ℕ} {σ : Root q.a} {τ θ : Root q.b} {p : q.Joint} {v : q.Col}
    {C}
    (a : q.PairedAreas bnd σ τ θ p v) (k : q.TransferData τ p v C) (s : q.Steady θ p C)
include a k s

lemma leaf :
    ∃ l : q.Joint → q.Joint, AnalyticAt ℂ l p ∧ l p = p ∧
      (∀ᶠ y in 𝓝 p, l y ∈ area q.X q.ρ q.j θ p ∧ act C (q.t (l y)) = act C (q.t p)) ∧
      (∀ᶠ y in 𝓝[σ.base] (q.left p), l (q.graph v y) = q.graph v y) ∧
      ∀ d ∈ q.level θ p C, fderiv ℂ l p d = d := by
  obtain ⟨l,h,e,t,c,i,f⟩ := root_retract (f := act C ∘ q.t) (d := q.levelDerivative C) a.tiny (by
    filter_upwards [a.wide.germ a.good] with y hy
    intro u hu
    obtain ⟨an,dr⟩ := follows_periodCoordinates Sum.inr (π := q.ρ) (X := q.vm) (j := q.j)
      (a.good.tensorSystem q.e) hu.analytic
      ((hu.tendsto.eventually (a.wide.germ_of_mem a.good hy)).mono
        fun _ => area_sector (X := q.X))
    rw [hu.center] at dr
    exact ⟨((act C).analyticAt _).comp an, (act C).hasFDerivAt.comp _ dr⟩) (by
    simp only [k.rank_dot]
    rw [← θ.nhdsWithin_hull a.tiny]
    exact s)
  refine ⟨l,h,e,(t.eventually (a.wide.germ a.good)).and c, ?_,
    fun d hd => f d (k.mem_level.mp hd).1 (k.mem_level.mp hd).2⟩
  exact (a.visit.eventually i).mono (fun _ j => j (by simp only [Function.comp_apply,graph_t,a.periodValue]))

lemma rival :
    ∃ W, ZI W ∧ q.Z ⊆ W ∧ W ⊆ q.Y ∧ q.T.amp W ≤ q.T.amp (q.basin τ p) ∧
      q.bandwidth θ p C ≤ dimZ W := by
  obtain ⟨l,h,e,r,i,f⟩ := a.leaf k s
  obtain ⟨ε,hε,b⟩ := Metric.mem_nhds_iff.mp (h.eventually_analyticAt.and r)
  let U := Metric.ball p ε
  have hu : p ∈ U := Metric.mem_ball_self hε
  have c : IsConnected U := (convex_ball ..).isConnected ⟨_,hu⟩
  have n : U ∈ 𝓝 p := Metric.isOpen_ball.mem_nhds hu
  have an : AnalyticOnNhd ℂ (q.left ∘ l) U :=
    fun _ hx => (q.left.analyticAt _).comp (b hx).1
  refine ⟨AG.zcl ((q.left ∘ l) '' U),
    (zi_hol_image Metric.isOpen_ball c (fun _ hx => Analytic.holAt_iff.mpr (an _ hx))).zcl,
    ?_, ?_, ?_, ?_⟩
  · rw [← a.solo.models]
    apply subset_zcl_of_germ (σ.zi_hull a.solo.area.mem)
      (σ.zc_hull a.solo.area.mem).zk (σ.mem_hull a.solo.area.mem)
    rw [σ.nhdsWithin_hull a.solo.area.mem]
    filter_upwards [i,(a.visit.mono_right nhdsWithin_le_nhds).eventually n] with y hy hy'
    exact ⟨_,hy',congrArg q.left hy⟩
  · exact zcl_minimal (image_subset_iff.mpr (fun _ hx =>
      a.contained ⟨_,area_hull (b hx).2.1,rfl⟩)) (a.input.zc a.spec)
  · rw [Tile.amp_zcl, Tile.amp, image_image, ← a.rank]
    have m := motion a.spec a.good a.tuned Metric.isOpen_ball c
      (p := fun y => l y ∘ q.ρ) (j := q.j)
      (fun _ hx => ((select q.ρ).analyticAt _).comp (b hx).1)
      (fun _ hx => area_sector (b hx).2.1) (rational_sym a.good a.seat)
      (fun _ hx => a.hears k (area_hull (b hx).2.1) (b hx).2.2) hu
    rwa [e] at m
  · rw [dimZ_zcl]
    refine (Submodule.finrank_mono ?_).trans (deriv_rank (an p hu) n)
    rw [(q.left.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv]
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨d,congrArg q.left (f d hd)⟩

theorem basin_eq (m : q.Moves θ p) (w : q.OrbitRank τ θ p v C) :
    AG.zcl (q.basin τ p) = q.Z := by
  obtain ⟨W,hW,sub,wy,e,d⟩ := a.rival k s
  have l := a.gain k m w
  have eq : q.Z = W := by
    by_contra ne
    have lt := a.opt.ltZ hW wy (sub.ssubset_of_ne ne)
    unfold Tile.defectZ at lt
    omega
  subst W
  by_contra ne
  have lt := a.opt.lt_amp a.basin_zi.zcl
    (zcl_minimal ((image_mono a.towers).trans a.contained) (a.input.zc a.spec))
    (a.contains.ssubset_of_ne (Ne.symm ne))
  rw [Tile.amp_zcl] at lt
  omega

end OptimizationInput.PairedAreas
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
