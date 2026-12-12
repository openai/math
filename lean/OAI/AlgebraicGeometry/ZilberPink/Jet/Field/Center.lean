module

import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Seeds
import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.ProjectedFlag
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem
import OAI.AlgebraicGeometry.ZilberPink.Period.Place

/-!
# Soft center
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

lemma cost_std : ∀ᵂ M, ∀ {e}, FinStock e → Standard ☆(Period.cost e) := by
  eventually M =>
  intro e h
  refine h.of_le ?_
  transfer; exact cost_le_stock _

lemma SeedControl.polish : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ e, FinStock e → OrderBound.Soft k ☆(biSize (e.eval P)) := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s e se
  have hm := PowerFrame.mist_huge (s.scale.of_le s.large)
  have c (j : ★X.i) : cnorm ☆(y j) ≤ OrderBound.ScaleError k := by
    obtain ⟨z,e⟩ := s.place j
    rw [← e]
    exact s.dew z
  have py : OrderBound.Soft k ☆‖y‖ := by
    refine Poly.self.of_le ?_
    have a := hm.nonneg
    transfer [a,c]
    exact (pi_norm_le_iff_of_nonneg a).mpr c
  obtain ⟨d,hd⟩ := (‡cost_std se).mul (‡LimitedSize.bud s.limited)
  refine (((Poly.ofNat hm 2).add py hm).pow (by transfer; positivity) d hm).of_le ?_
  have g := s.good
  have z := s.center
  transfer [g,z,hd]
  obtain ⟨j,h,rfl⟩ := z
  simp at hd
  rw [hd]; norm_num
  simpa only [pan_P,AffineSystem.P] using! g.pan_growth e j y h

lemma SeedControl.soft_center : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ e [Finite (IxOf X e)], FinStock e →
      Both (OrderBound.Soft k) (Jet.center P e) := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s e _ st
  constructor
  · intro a b
    refine (‡SeedControl.polish s e st).of_le ?_
    change cnorm _ ≤ _
    unfold Jet.center
    lin_transfer
    exact (norm_entry_le_entrywise_sup_norm _).trans (norm_le_biSize _)
  · intro a b
    refine (‡SeedControl.polish s e st).of_le ?_
    change cnorm _ ≤ _
    unfold Jet.center
    lin_transfer
    exact (norm_entry_le_entrywise_sup_norm _).trans (norm_inv_le_biSize _)

lemma SeedControl.sun : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    Mail M → FiniteDimensional F (Derivation ℚ F F) →
    ∀ {G}, Compensates u G f → FieldPoint F f k G y P := by
  eventually M =>
  intro _ _ X H F f u k y P i x η ε cc R s mail fin G pay
  have hk := s.scale.of_le s.large
  refine ⟨s.good,s.limited,hk,?_,s.place,s.form,fin,
    fun z => Poly.self.of_le (s.dew z), ‡SeedControl.soft_center s,?_,mail s⟩
  · have g := s.good
    have z := s.center
    transfer [g,z]
    obtain ⟨j,h,-⟩ := z
    exact g.subset_base _ h
  · intro e se
    obtain ⟨h,p,r⟩ := pay e se
    exact ⟨h,p.trans (Poly.self.of_le s.large) s.scale.nonneg hk,r⟩

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
