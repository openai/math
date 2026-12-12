module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.ThinImage
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Cost
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Counter

/-!
# Convergence, field of definition and arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

open Port Puiseux PuiseuxBounds CompositeHeights Arith

variable {v : Pool} {σ : qbar →+* ℂ} {ι : E →+* qbar} {r : F →+* PuiseuxField} {p : Port P}

-- cf. Adapter.Pool.PuiseuxDomain
lemma wet_nbhd {x} (h : v.Wet σ x) : ∀ᶠ y in 𝓝 x, v.Wet σ y := by
  have a := continuous_apply (A := fun _ => ℂ) true
  have b := continuous_apply (A := fun _ => ℂ) false
  filter_upwards [a.norm.continuousAt.eventually (gt_mem_nhds h.sx),
    b.continuousAt.eventually_ne h.nz,
    (b.norm.pow v.e.val).continuousAt.eventually (gt_mem_nhds h.uz)] with y hs hn hz
  exact ⟨hs,hn,hz⟩

lemma hear_lit (wf : p.TaylorLift ι v.e r) (m : Port.LocalHeightBound v.w v.e r) {x} (h : v.Wet σ x) :
    Plane.Lit (σ.comp ι) (x true) ((m.voiced h).hear (w F)) (m.voiced h).hear := by
  constructor
  · intro a
    change Puiseux.eval _ _ (r _) = _
    rw [wf.1,RingHom.comp_apply,eval_C]; rfl
  · change Puiseux.eval _ _ (r _) = _
    rw [wf.2, sX,eval_single]
    simp [mon,PuiseuxBounds.pair]
  · rfl

lemma wick_track (wf : p.TaylorLift ι v.e r) (m : Port.LocalHeightBound v.w v.e r)
    {γ : ℂ → Place} (an : AnalyticAt ℂ γ 0) (wet : v.Wet σ (γ 0)) :
    ∃ x, Track (σ.comp ι) (fun z => γ z true) x ∧
      ∀ z (h : v.Wet σ (γ z)), x z = (m.voiced h).hear := by
  classical
  refine ⟨fun z => if h : v.Wet σ (γ z) then (m.voiced h).hear else (m.voiced wet).hear,
    ⟨fun y => ?_,?_⟩,fun _ h => dite_eq_left h⟩
  · obtain ⟨q,o,t⟩ := m.raw y
    specialize t (arch σ)
    unfold arch at t
    rw [Emb.cHom_ofCompleted] at t
    have a : AnalyticAt ℂ (fun z => Puiseux.eval σ (γ z) (r y)) 0 := by
      have : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (fun z => Puiseux.eval σ (γ z) (r y)) z := by
        filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp an,an.continuousAt.eventually (wet_nbhd wet)] with z az hx
        have h := (glow t hx.sx hx.nz hx.uz).2.1 () ()
        rw [show fuse (γ z true) (γ z false) = γ z from funext (by rintro (_|_) <;> rfl)] at h
        exact h.comp z az
      exact Complex.analyticAt_iff_eventually_differentiableAt.mpr this
    refine a.congr ?_
    filter_upwards [an.continuousAt.eventually (wet_nbhd wet)] with z h
    rw [dite_eq_left h]
    exact congrArg (fun x => Puiseux.eval σ x (r y)) (funext (by rintro (_|_) <;> rfl))
  · filter_upwards [an.continuousAt.eventually (wet_nbhd wet)] with z h
    rw [dite_eq_left h]
    exact hear_lit wf m h

variable [Fintype G]
variable {I : Type} [Fintype I] [DecidableEq I] {s : F →+* PuiseuxField}

lemma PlaneStep.eval (o : PlaneStep F) (ρ : G →* Perm I) (d m)
    {x : Place} (h : Port.Voiced r σ (x true) (x false))
    (k : Port.Voiced s σ (x true) (x false)) :
    Puiseux.evalM σ x (o.toe ρ d m r s) = o.toe ρ d m h.hear k.hear := by
  let y := fuse (x true) (x false)
  let A := absoluteRing σ y
  let r' := r.codRestrict A h
  let s' := s.codRestrict A k
  calc
    _ = Puiseux.evalM σ y ((o.toe ρ d m r' s').map A.subtype) := by
      rw [o.toe_map,show y = x from funext (by rintro (_|_) <;> rfl)]
      rfl
    _ = _ := o.toe_map ρ d m r' s' (evalRingHom σ y)

-- cf CompositeHeights.Shape reed_field
open Classical in
lemma held [FiniteDimensional ℚ E] {e} (h : p.TaylorLift ι e r) :
    ∀ᶠ S : Finset qbar in atTop, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ↑S ⊆ Set.range φ → ∀ x, r x ∈ (up φ).range := by
  obtain ⟨M,fin,m⟩ := h.nf
  obtain ⟨T,t⟩ : M.toSubalgebra.toSubmodule.FG := Module.Finite.iff_fg.mp fin
  filter_upwards [eventually_ge_atTop T] with S st K _ _ φ cov x
  have : M.toSubalgebra.toSubmodule ≤ φ.toRatAlgHom.fieldRange.toSubalgebra.toSubmodule := by
    rw [← t,Submodule.span_le]
    exact fun _ hz => cov (st hz)
  exact (mem_range_up_iff ..).mpr fun i => this (m x i)

lemma PlaneStep.arithmetic [FiniteDimensional ℚ E] (h : Anchor P) (o : PlaneStep F) {c : ℕ}
    (lo : 0 < c) {L : TensorBand} (ρ : G →* Token L) (tax : v.tax = 100*c) {q : Port P}
    (wr : p.TaylorLift ι v.e r) (ws : q.TaylorLift ι v.e s)
    (mr : Port.LocalHeightBound v.w v.e r) (ms : Port.LocalHeightBound v.w v.e s) :
    ∃ (e : Extras) (t : Tape L), (∀ l i d, Fresh v e d (t l i d)) ∧
      ∀ σ x (w : v.Wet σ x),
        read σ x t = o.pair c ρ (mr.voiced w).hear (ms.voiced w).hear := by
  classical
  obtain ⟨f,price⟩ := o.tag mr ms lo
  obtain ⟨S,hr,hs⟩ := ((held wr).and (held ws)).exists
  obtain ⟨B,cut⟩ := o.cut h
  refine ⟨(f,S,B),fun l i d => o.toe (page ρ l i) d (c*d) r s,?_,fun _ _ _ =>
    funext fun _ => funext fun _ => funext fun _ => o.eval ..⟩
  intro l i d
  constructor
  · rw [tax]
    exact price (page ρ l i) d
  · intro K _ _ φ cov
    rw [onM_iff]
    let A := (up (J := Bool) φ).range
    let r' := r.codRestrict A (hr φ cov)
    let s' := s.codRestrict A (hs φ cov)
    change ∀ u v, o.toe _ _ _ (A.subtype.comp r') (A.subtype.comp s') u v ∈ A
    rw [← o.toe_map]
    intro u v
    exact (o.toe _ _ _ r' s' u v).property
  · intro σ γ an wet gen t z
    obtain ⟨x,hx,fx⟩ := wick_track wr mr an wet
    obtain ⟨y,hy,fy⟩ := wick_track ws ms an wet
    have a : AnalyticAt ℂ (fun z => γ z true) 0 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).comp an
    refine cut _ _ a gen hx hy (page ρ l i) d (c*d) t ?_ z
    filter_upwards [an.continuousAt.eventually (wet_nbhd wet)] with z w
    rw [fx z w,fy z w]
    exact o.eval ..

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
