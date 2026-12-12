module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.DeckAction
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Palette
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

/-!
# Archimedean step comparison (cf. Tray buoy and Tracklist leg)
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

open Jet SurfaceMetric

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    {δ : SurfaceMetric.deck p →* G} {β : ℍ → Frame F}

lemma lifeboat [Finite G] (d : Split P ℂ) (m : Marked d.k d.s δ β) :
    ∃ (r : Roof p) (e : Buoy d.cage (d.up F) (.id _) r),
      (∀ x, (e.eval (r.q x)).comp (d.inc F) = β x) ∧ (∀ γ, e.ι (r.ψ γ) = δ γ) := by
  choose f l r c using fun x => d.over (m.lit x)
  let : IsSurface ℍ := inferInstanceAs (IsSurface Kind.hyp.Plane)
  have reg : SurfaceMetric.Reg p := Hull.model_reg m.fleet.toModel
  refine (
    buoy_of_equivariance reg (show Hol p from m.fleet.hol) m.fleet.cap δ f ?_ l c ?_ ?_).imp
    (fun r' => Exists.imp fun e hk => ⟨fun x => by rw [hk.1,r],hk.2⟩)
  · intro γ x
    exact d.ext _ _ (by rw [d.push_light,l,l]) (by rw [d.push_inc,r,r,m.turn])
  · intro w
    simpa [m.source,sub_ne_zero] using d.holes (.id ℂ) w
  · intro t
    refine d.stable (continuousSubring ℍ ℂ) (RingHom.pi f) ?_ ?_ t
    · intro a
      change Continuous (fun x => f x (d.light F a))
      simp only [← RingHom.comp_apply,l]
      exact continuous_const
    · intro t
      change Continuous (fun x => f x (d.inc F t))
      simp only [← RingHom.comp_apply,r]
      exact m.cont t

lemma Dash.edge {x y} (h : Dash p x y) (r : Roof p) :
    Edge r (r.q x) (r.q y) 4 := by
  obtain ⟨di,f,c,b,u,v⟩ := h
  refine ⟨?_,8,by norm_num,r.q ∘ f,?_,?_,?_,?_⟩
  · rw [r.comm,r.comm]; linarith
  · rw [r.comm]; exact r.q_hol.continuous.comp_continuousOn c
  · simp [r.comm]; exact b
  · rw [Function.comp_apply,r.comm,u]
  · rw [Function.comp_apply,r.comm,v]

lemma Dash.safe {x y} (h : Dash p x y) :
    Metric.closedBall (p y).val 4 ⊆ (U : Set ℂ) := by
  obtain ⟨-,f,-,b,-⟩ := h
  intro z hz
  rw [← b z (Metric.closedBall_subset_ball (by norm_num) hz)]
  exact (p (f z)).property

lemma race : ∀ᶠ (c₁ : ℕ) in atTop,
    ∀ {E : IntermediateField ℚ ℂ} {P : Plane E} (_ : Anchor P)
      {G : Type} [Group G] [Fintype G] {F : MarkedSystems.Torsor P.A G}
      (o : PlaneStep F) {L : TensorBand} (ρ : G →* Token L)
      {σ s} {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {δ : SurfaceMetric.deck p →* G} {β},
    Marked σ s δ β → ∀ x y : ℍ,
      (∀ {k : ℝ} (a : ThermalData k) (η D : ℝ), c₁ ≤ D →
        ShearCalibration.Leg a.c.fuel η p (ρ.comp δ) x y D (cue a η (o.pair c₁ ρ (β x) (β y)))) ∧
      (Dash p x y → Quick (o.pair c₁ ρ (β x) (β y)) 1) := by
  filter_upwards [OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeShort.holds 1 one_pos, eventually_ge_atTop 1] with c₁ short lo
  intro E P h G _ _ F o L ρ σ s U p δ β m x y
  obtain ⟨d,rfl,rfl⟩ := arch_split h σ s
  obtain ⟨r,e,f,t⟩ := lifeboat d m
  obtain ⟨b,read⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Anchorage.holds.reads e (fun _ => d.live o qbar.subtype _)
  have eq l i n :
      o.pair c₁ ρ (β x) (β y) l i n =
      Lift.step r n (c₁*n) true (r.q x) (r.q y)
        (e.row (d.kit o) qbar.subtype (PlaneStep.page ρ l i)) (e.col (d.kit o) qbar.subtype (PlaneStep.page ρ l i)) := by
    rw [← read.step,d.step,f,f]; rfl
  constructor
  · intro k a η D hi
    exact ⟨r,ρ.comp e.ι,fun γ => congrArg ρ (t γ),fun n =>
      ⟨_,lo,hi,b,true,_,_,tendsto_const_nhds,tendsto_const_nhds,.of_forall fun i =>
        ⟨_,_,_,_,_,read.covers (PlaneStep.page ρ (TensorBand.span n) i),eq ..⟩⟩⟩
  · intro dash
    let K : Set (ℂ × ℝ) := {((p y).val,4)}
    obtain ⟨C,-,fast⟩ := short b (show IsCompact K from isCompact_singleton)
      (by rintro _ rfl; exact dash.safe)
    refine ⟨C,fun l i n => ?_⟩
    rw [eq]
    exact fast (by rw [r.comm]; rfl) (dash.edge r) true (by simp)
      (read.covers (PlaneStep.page ρ l i)) n

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
