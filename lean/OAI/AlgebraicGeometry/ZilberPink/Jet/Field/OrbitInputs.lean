module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.InitialPoint
import OAI.AlgebraicGeometry.ZilberPink.Availability.GradedFlags
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange

/-!
# OrbitInputs supplied
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField
open MumfordTate HodgeBounds

open FlagInterpolation

lemma rise {K K' T : Type} [Field K] [Field K'] [Fintype T]
    (f : K →+* K') {S : ModuleFlag K T} (anti : Antitone S)
    {L : ℕ} (full : S L = ⊤) {d : T → ℤ} (scale : InScale L d) :
    std d ≤ S.vecScale f := by
  intro p
  by_cases e : ↑L < p
  · rw [scale.fits.bot e]
    exact bot_le
  have eq : S p = ⊤ := top_unique (full ▸ anti (le_of_not_gt e))
  rw [ModuleFlag.vecScale,eq,vecSpan_top]
  exact le_top

lemma peak [M : World] [Arith M] {F : CField} {X : InternalSystem} {y e}
    [Finite (IxOf X e)] {S : ModuleFlag F (IxOf X e)} {c L n}
    (s : Jet.OrbitData X y e S c L n) (P : PRoot X) : OrderBound.Peak L n (flash P S) := by
  have unit := (center P e).isUnit
  refine ⟨((fits_scale _).mpr s.fits).push unit, ?_⟩
  rw [flash,push,ModuleFlag.vecScale,s.full,vecSpan_top,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr unit)

theorem mail : ∀ᵂ M, ∀ [BandRules M] [AutWorld M], Mail M := by
  eventually M =>
  intro _ _ X H F f u k y P i x η ε cc R s
  obtain ⟨pos,-,lt⟩ := fee_ok s.fraction.1 s.fraction.2.1
  obtain ⟨α,b₀,b₁,ok,lt'⟩ := MumfordTate.window s.huge lt
  refine ⟨η/2,b₁,pos,ok.b₁_lim,ok.upper,?_⟩
  intro I _ o small e _ S c L n score
  obtain ⟨b,tour⟩ : ∃ b, ReturnPath k η cc R o b := by
    have g := s.fine
    transfer [g]
    exact g ..
  obtain ⟨j,-⟩ : ∃ j : I.E, ☆(j = o.home) := by transfer; exact ⟨_,rfl⟩
  have : Nonempty I.E := ⟨j⟩
  have h0 : ☆(⬡(stop b) ∈ R) := by transfer [tour]; exact tour.home_mem
  obtain ⟨σ,h⟩ := s.twin _ h0
  have pair : Paired σ X y (tplace X (depart X f b)) := by
    rw [show depart X f b = lift f (stop b) by transfer; rfl]
    exact ‡paired s _ h0 h
  obtain ⟨K,a,comm,call⟩ := ‡arrive s small tour ok lt' h pair
  obtain ⟨cost,hc⟩ := ‡cost_std score.stock
  obtain ⟨d,w,grades⟩ := ‡MarkGrades.exists s.good s.limited score.stock
  have scale : InScale L d := by
    apply (‡scale_iff _ _ _ _ grades.grade).mpr
    have g := s.good
    have l := score.bud
    transfer [g,l]
    simp at l ⊢
    rw [mul_comm] at l
    exact (fits_std (R := ℂ)).mp (((g.tensorSystem e).grade.fits).mono l)
  have bound : c*cost ≤ L := by
    rw [← Nat.cast_le (α := ★ ℕ),Nat.cast_mul,hc]
    exact score.cost
  have good := good_of_fits score.fits
  have high : High X e K.subtype (tplace X (depart X f b)) d (S.vecScale a) :=
    ⟨(S.scale_good a).mpr good, rise a good.anti score.full scale,
      ‡glide_voice s.limited s.good s.form s.place score.stock good.anti score.griff
        pair a comm⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,
    ⟨call,score.stock,hc,grades,high⟩,bound, scale.fits, peak score P,
    ‡haze_ride s tour h comm score.stock good,
    ‡ride_routes tour s.good f e⟩

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
