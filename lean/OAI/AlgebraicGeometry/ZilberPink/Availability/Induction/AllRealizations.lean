module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Samples
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Specialization
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Relabeling

/-! LinkedMeasurements resonating on powered seeds measures all realizations. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

section
variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open scoped LaurentSeries

namespace LinkedMeasurements
variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} (r : LinkedMeasurements S v N)
variable {X : ComparisonFamily S.diagram i} {D : S.Pick → GL i (★ℝ)} {F : ModuleFlag S.K⸨X⸩ i}

open Scale
variable [FrameIx i]

abbrev silk (x : S.PhaseSection (ixOf i)) (D : S.Pick → GL i (★ℝ)) (t : r.P.Tick) :=
  OrientationData.sample (x t.visitor) (D t.seat.p)

abbrev run (x : S.PhaseSection (ixOf i)) (t : r.P.Tick) : GL i (★ℚ_[2]) := sailMove (x t.visitor)

def AllRealized [Tangent.Current] : Prop :=
  ∀ {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    (x : S.PhaseSection (ixOf i)) (D : S.Pick → GL i (★ℝ)),
    S.Powered x → S.Admissible D →
    (∃ n : ℕ, ∀ z, pairHeight (x z) ≤ n) →
    (∀ z, S.PolarizedFrame (x z) 0 (D z.p)) →
    Steady S.k (r.silk x D) (r.run x) →
    r.mixer.toMeasurementSystem.Heard (r.silk x D) (r.run x)

lemma spun {x : S.PhaseSection (ixOf i)} (d : 8*v ≤ S.C)
    (a : S.Symbol X F D 0 x) (t : r.P.Tick) :
    (r.mixer.mix X D (r.see F) t).NearCases S.k t.seat.β v (r.silk x D t) := by
  have := r.good.giant
  have := r.good.breeze_giant

  have g := r.gap t
  have := (r.meter t.seat).swell_giant
  let p := vague S.k t.seat.β 1
  have : MulTo p S.Soft p := g.lift.mul_right
  have ps : BoundLE p S.Soft :=
    (g.drop (by norm_num : (-1:ℝ) < 0)).trans Mist.cheaper
  have b := a.blur t.visitor (r.pool t.seat.p) (t.visitor.wet r.good)
  refine ⟨b.relax (r.good.sharpens d), ⟨1, zero_lt_one,?_⟩, .refl _⟩
  have c := (r.pool t.seat.p).view_near (a.reel ..) a.good (t.visitor.wet r.good)
    (r.good.vagueOne t.visitor.window t.phase)
  rw [SmallDisc.view_origin] at c
  have c := ((c.act (a.sound.P t.seat.p)).act
    ((r.mixer.pipe_both a.toSolid t).relax r.good.soft))
  erw [(a.painted t.seat.p).eq] at c
  exact c.symm.trans (b.relax (r.good.pales t.visitor.window)) ps

lemma heat [Tangent.Current] (d : 8*v ≤ S.C) (h : r.AllRealized)
    {x : S.PhaseSection (ixOf i)} (a : S.Symbol X F D 0 x) (y : S.Powered x)
    (l : ∀ z, Both Limited (sailMove (i := i) (x z))) :
    r.Sampled X F D := by
  have := r.good.giant
  obtain ⟨n,g⟩ := (r.mixer.steady a.toSolid (r.width a.toHorizontalData)).bound
  have s := h x D y a.admissible a.bound a.gloss
    ⟨⟨_,fun t => (g t).of_haze (r.spun d a t)⟩,fun t => l t.visitor⟩
  have b := s.move (l r.home).inv
  have w : (fun t => r.run (i := i) x t * (sailMove (x r.home))⁻¹) = r.mixer.path X := by
    funext t
    rw [run,← a.move,← a.move,r.zero]
    rfl
  rw [w] at b
  apply MeasurementSystem.Heard.audible
  refine b.haze fun t => ?_
  obtain ⟨c,⟨ε,p,f⟩,j⟩ := r.spun d a t
  exact ⟨c.symm,⟨ε,p,f.symm⟩,j.symm⟩

end LinkedMeasurements
end

lemma live_rig [Tangent.Current] : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S v N} (r : LinkedMeasurements S v N),
    8*v ≤ S.C → r.SpecializationsAgree → r.AllRealized → r.broadcast.Whole := by
  eventually M =>
  intro _ _ S v N r d m h
  refine r.broadcast.whole ?_
  intro i _ _ X F D a s
  refine r.shore d m (r.good.coat a) s (r.liftSamples ?_ a)
  rintro i _ _ X F D ⟨_,x,a,y⟩
  apply r.heat d h a y
  exact fun z =>
    (‡Scale.sailMove_regular _ _ (‡Scale.regular_powered y z)).2

end OAI.AlgebraicGeometry.ZilberPink.Availability
