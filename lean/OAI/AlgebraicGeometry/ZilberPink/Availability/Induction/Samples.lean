module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.SynchronizedMeasures
import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.StrictMaps

/-! Sample induction. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open scoped LaurentSeries

namespace LinkedMeasurements
variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} (r : LinkedMeasurements S v N)
variable {X : ComparisonFamily S.diagram i} {D : S.Pick → GL i (★ℝ)} {F : ModuleFlag S.K⸨X⸩ i}

lemma width (a : S.HorizontalData X F D) : ∃ n, ∀ t, Fits n (r.see F t) :=
  (fits_of_good a.good).imp fun _ h _ => SmallDisc.view_fits _ (a.reel ..) h _

lemma gap (t : r.P.Tick) : Gap S.breeze (S.puff t.seat.β) :=
  r.good.puff_gap t.seat.d.window

lemma thick (t : r.P.Tick) : Holds (r.mixer.topCost t) t.phase.s⁻¹ := by
  change Poly (S.puff _) (cnorm _)
  rw [ComplexAPI.cnorm_inv,t.phase.radius, Scale.rs,RealAPI.exp_neg,inv_inv]
  exact (r.gap t).upper.cost.poly

variable {Y : ComparisonFamily S.diagram j} {E : S.Pick → GL j (★ℝ)} {G : ModuleFlag S.K⸨X⸩ j}

lemma add (a : S.HorizontalData X F D) (b : S.HorizontalData Y G E)
    (x : r.Sampled X F D) (y : r.Sampled Y G E) :
    r.Sampled (X.sum Y) (F.plus G) (fun p => glSum (D p,E p)) := by
  unfold Sampled
  have : r.see (F.plus G) = fun t => (r.see F t).plus (r.see G t) := by
    funext t
    simp only [see,SmallDisc.view_ne _ _ _ t.visitor.phase.nonzero]
    exact Loop.Probe.view_plus _ (a.reel ..) (b.reel ..)
  rw [this]
  intro _
  exact r.mixer.add a.toSolid b.toSolid x y

lemma liftSamples [Tangent.Current]
    (fuel : ∀ {i : Type} [Fintype i] [DecidableEq i] {X : ComparisonFamily S.diagram i} {F D},
       (mill S).ThermalInput X F D → r.Sampled X F D)
    (h : (mill S).LReal X F D) : r.Sampled X F D := by
  induction h with
  | fuel h => exact fuel h
  | plus h h' x y => exact r.add (r.good.coat h) (r.good.coat h') x y
  | map h hf hs dg x =>
    have a := r.good.coat h
    have b := a.map r.good hf hs dg
    intro _
    refine r.mixer.onto a.toSolid b.toSolid (r.width b) hf hs dg ?_ x
    intro t
    have : Giant (S.puff t.seat.β) := ⟨(r.gap t).upper⟩
    exact SmallDisc.view_splitEpi _ (t.visitor.wet r.good) t.phase.nonzero
      (r.gap t).poly (r.thick t) (a.reel ..) a.good b.good rfl
  | comap h hf hi dg y =>
    have b := r.good.coat h
    have a := b.comap r.good hf hi dg
    intro _
    refine r.mixer.into a.toSolid b.toSolid (r.width a) hf hi dg ?_ y
    intro t
    have : Giant (S.puff t.seat.β) := ⟨(r.gap t).upper⟩
    exact SmallDisc.view_splitMono _ (t.visitor.wet r.good) t.phase.nonzero
      (r.gap t).poly (r.thick t) (b.reel ..) a.good b.good rfl

end LinkedMeasurements
end OAI.AlgebraicGeometry.ZilberPink.Availability
