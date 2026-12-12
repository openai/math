module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.TranscendentalPoints
public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.JetData
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Thin
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarExtension
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.OrdinaryPatches
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.VerticalDerivative

/-!
# Thin-image estimate, adapted to the Plane setting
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

open Jet Metric

structure Track (k : E →+* ℂ) (s : ℂ → ℂ) (x : ℂ → Frame F) : Prop where
  an (t) : AnalyticAt ℂ (fun z => x z t) 0
  lit : ∀ᶠ z in 𝓝 0, Plane.Lit k (s z) (x z (w F)) (x z)

variable {A : Type} [CommRing A]

lemma lift_track (d : Split P A) {k s} {x : ℂ → Frame F} (h : Track k s x)
    {a : ℂ → A →+* ℂ}
    (ha : ∀ᶠ z in 𝓝 0, (a z).comp d.k = k ∧ a z d.s = s z ∧
      ∀ i, AnalyticAt ℂ (fun u => a u i) z) :
    ∃ p : ℂ → d.up F →+* ℂ,
      (∀ t, AnalyticAt ℂ (fun z => p z t) 0) ∧
      ∀ᶠ z in 𝓝 0, (p z).comp (d.light F) = a z ∧ (p z).comp (d.inc F) = x z := by
  have r : ∀ᶠ z in 𝓝 0, d.Ready (a z) (x z) := by
    filter_upwards [ha,h.lit] with z hz l
    unfold Split.Ready
    rwa [hz.1,hz.2.1]
  have : Nonempty (d.up F →+* ℂ) :=
    ⟨(d.exists_lift _ _ r.self_of_nhds).choose⟩
  choose! p hp using fun z (hz : d.Ready (a z) (x z)) => d.exists_lift _ _ hz
  refine ⟨p,d.stable (analyticAtSubalgebra 0).toSubring (RingHom.pi p) ?_ ?_,r.mono hp⟩
  · exact fun i => (ha.self_of_nhds.2.2 i).congr <| r.mono fun z hz =>
      RingHom.congr_fun (hp z hz).1.symm i
  · exact fun t => (h.an t).congr <| r.mono fun z hz =>
      RingHom.congr_fun (hp z hz).2.symm t

-- cf. StageLines.of_prerequisites
lemma point [Algebra ℚ A] [Algebra.FiniteType ℚ A] {a : ℂ → A →+* ℂ}
    (h : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℂ (fun x => a x i) z) :
    ∃ b : A →+* qbar, ∀ᶠ z in 𝓝 0, ∀ t, IsAlgebraic ℚ t → a z t = b t := by
  obtain ⟨b,hb⟩ := Charter.spot (a 0).toRatAlgHom
  obtain ⟨r,rp,c⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨b,?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) rp] with z hz
  intro t ht
  have cont : ContinuousOn (fun x => a x t) (ball 0 r) :=
    fun _ hx => (c hx t).continuousAt.continuousWithinAt
  refine Eq.trans ?_ (hb t ht)
  refine ((convex_ball _ _).isPreconnected.image _ cont).isDiscrete_iff_subsingleton.mp
    ?_ ⟨z,hz,rfl⟩ ⟨0,mem_ball_self rp,rfl⟩
  exact ((finite_eval ht).subset (by rintro _ ⟨_,_,rfl⟩; exact ⟨_,rfl⟩)).isDiscrete

lemma PlaneStep.cut [FiniteDimensional ℚ E] [Fintype G]
    (h : Anchor P) (o : PlaneStep F) :
    ∃ L : ℕ, ∀ (k : E →+* ℂ) (s : ℂ → ℂ), AnalyticAt ℂ s 0 → Transcendental ℚ (s 0) →
      ∀ {x y}, Track k s x → Track k s y →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Perm I) (n m t : ℕ)
        {g : ℂ → Matrix (I × Fin n) (I × Fin n) ℂ},
      (∀ᶠ z in 𝓝 0, g z = o.toe ρ n m (x z) (y z)) →
      ∀ z : ℂ, n * (∑ i ∈ Finset.Icc 1 t, z^i • tcoeff g 0 i).rank ≤
        L * (1+t) * Fintype.card (I × Fin n) := by
  obtain ⟨A,_,_,_,d,f⟩ := Split.flight h
  obtain ⟨L,thin⟩ := Thin.of_prerequisites d.cage (d.up F) (d.kit o)
  refine ⟨L,?_⟩
  intro k s an tr x y hx hy I _ _ ρ n m t g eg z
  obtain ⟨a,ha⟩ := f k s an tr
  obtain ⟨p,ap,hp⟩ := lift_track d hx ha
  obtain ⟨q,aq,hq⟩ := lift_track d hy ha
  obtain ⟨b,hb⟩ := point (ha.mono fun _ H => H.2.2)
  obtain ⟨_,-,soft⟩ := thin b (d.ready o b) qbar.subtype ρ n m t (p 0) (q 0)
  have e : g =ᶠ[𝓝 0] fun t =>
      Jet.step d.cage (d.up F) (d.kit o) qbar.subtype ρ (p t) (q t) true n m := by
    filter_upwards [eg,hp,hq] with t eq m n
    rw [d.step,m.2,n.2,eq]
  simp_rw [tcoeff_congr e]
  rw [Fintype.card_prod,Fintype.card_fin,← mul_assoc,mul_comm _ n]
  apply Nat.mul_le_mul_left
  refine (soft p q ap aq rfl rfl ?_).2.2 z
  filter_upwards [hb,hp,hq] with t b' p' q'
  exact ⟨fun i hi => (RingHom.congr_fun p'.1 i).trans (b' i (hi rfl)),
    fun i => RingHom.congr_fun (p'.1.trans q'.1.symm) i⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
