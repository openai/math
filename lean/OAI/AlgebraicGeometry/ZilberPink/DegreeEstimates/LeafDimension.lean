module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.LevelMotion
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank

/-!
# Gain from the period leaf

Compare tangent ranks in filtered quotients.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open ReturnEstimates Set AG MumfordTate Filter _root_.Topology Module

lemma root_deriv {ι : Type} [Fintype ι] {r : Root ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ι → ℂ} {x y} (a : AnalyticAt ℂ f x) (e : f x = y)
    (h : Tendsto f (𝓝 x) (𝓝[r.base] y)) (v) :
    fderiv ℂ f x v ∈ r.tan y := by
  subst y
  obtain ⟨s,hs⟩ := r.exists_stem (h.eventually self_mem_nhdsWithin |>.self_of_nhds)
  have d := r.paramL.hasFDerivAt.comp x a.differentiableAt.hasFDerivAt
  have an : AnalyticAt ℂ s ((r.paramL ∘ f) x) := hs.analytic
  have d' := (an.differentiableAt.hasFDerivAt.comp x d).congr_of_eventuallyEq
    (f₁ := f) (EventuallyEq.symm (h.eventually hs.left))
  rw [d'.fderiv]
  exact hs.fderiv_mem _

namespace OptimizationInput

abbrev quot (q : OptimizationInput) (p : q.Joint) :=
  (q.F p).mkQ.comp (q.dt p).toLinearMap

abbrev bandwidth (q : OptimizationInput) (θ) (p) (C) :=
  finrank ℂ ((q.level θ p C).map q.left.toLinearMap)

namespace PairedAreas

variable {q : OptimizationInput} {bnd : ℕ} {σ : Root q.a} {τ θ : Root q.b} {p : q.Joint} {v : q.Col}
    {C}
    (a : q.PairedAreas bnd σ τ θ p v) (k : q.TransferData τ p v C)
    (m : q.Moves θ p) (w : q.OrbitRank τ θ p v C)

include a
include m in
lemma launched {d} (hd : d ∈ θ.tan p) : ∃ L, q.dt p d = lieAction q.e L *ᵥ column v := by
  obtain ⟨A,h⟩ := m d hd
  let B := A + q.X.ω.atVec (p ∘ q.ρ) (d ∘ q.ρ)
  let g := q.X.P q.j (p ∘ q.ρ)
  have hp : column v = (q.e.eval g).val *ᵥ q.right p := by
    rw [← a.periodValue]
    exact congrArg (fun u => u.val *ᵥ q.right p) (q.P_eq p)
  refine ⟨g.val * B * g⁻¹.val, ?_⟩
  rw [q.dt_eq, q.K_eq, h, ← add_mulVec, ← lieAction_add,
    q.P_eq, hp, lieAction_conj, mulVec_mulVec, mulVec_mulVec, Units.inv_mul_cancel_right]

include k
include m w in
lemma range :
    (q.level θ p C).map (q.dt p).toLinearMap = q.field τ p v := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [q.rank_dt]; exact w)
  rintro _ ⟨d,hd,rfl⟩
  obtain ⟨ht,ha⟩ := k.mem_level.mp hd
  obtain ⟨L,h⟩ := a.launched m ht
  refine ⟨L, (stabilizer_tangent (closed_sym a.good a.seat) k.cuts.mem_iff L).mpr ?_,h.symm⟩
  rwa [h,act_pulse k.intertwines,act_cast] at ha

lemma residual :
    dimZ q.Z ≤ finrank ℂ (((q.level θ p C) ⊓ (q.quot p).ker).map q.left.toLinearMap) := by
  obtain ⟨s,hs⟩ := σ.exists_stem a.solo.area.mem
  have l := a.an hs
  have t := a.visit.comp hs.tendsto
  let z := σ.param (q.left p)
  have e : (q.graph v ∘ s) z = p := (congrArg _ hs.center).trans a.graph_left
  have f := (follows_periodCoordinates Sum.inr (π := q.ρ) (X := q.vm) (j := q.j) (a.good.tensorSystem q.e) l
    ((t.eventually (a.wide.germ a.good)).mono (fun _ hy => area_sector (X := q.X) hy))).2
  rw [e] at f
  have zero := f.unique ((hasFDerivAt_const (column v) z).congr_of_eventuallyEq
    (.of_forall fun _ => q.graph_t _ _))
  have eq := (q.left.hasFDerivAt.comp z l.differentiableAt.hasFDerivAt).fderiv
  have rank : dimZ q.Z = finrank ℂ (fderiv ℂ s z).range := by
    rw [LinearMap.finrank_range_of_inj hs.injective_fderiv, ← a.solo.models,
      σ.dimZ_hull a.solo.area.mem]
    simp
  refine rank.trans_le (Submodule.finrank_mono ?_)
  rintro _ ⟨x,rfl⟩
  let d := fderiv ℂ (q.graph v ∘ s) z x
  have n : q.dt p d = 0 := DFunLike.congr_fun zero x
  refine ⟨d, ⟨k.mem_level.mpr ⟨root_deriv l e t x, by rw [n,map_zero]⟩, ?_⟩,
    DFunLike.congr_fun eq.symm x⟩
  change (q.F p).mkQ (q.dt p d) = 0
  rw [n,map_zero]

include m w
theorem gain :
    dimZ q.Z + q.T.amp (q.basin τ p) ≤ q.bandwidth θ p C + q.T.amp q.Z := by
  have h : finrank ℂ ((q.level θ p C).map (q.quot p)) + q.T.amp q.Z = q.T.amp (q.basin τ p) := by
    rw [quot, Submodule.map_comp, a.range k m w,
      ← a.toRequest.attack_rank a.solo, ← a.rank]
    exact rank_release a.bridge (closed_sym a.good a.solo.area) a.solo.tensorDetector.mem_iff a.solo.le
  have f := ranks_subtract q.left.toLinearMap (q.quot p) (q.level θ p C) (by
    rintro d ⟨⟨hd,_⟩,e⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (a.muted hd e))
  rw [bandwidth, ← h, ← f]
  have := a.residual k
  omega

end PairedAreas
end OptimizationInput
end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
