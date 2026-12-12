module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.CellCodes
public import OAI.AlgebraicGeometry.ZilberPink.Availability.SmoothTensor
public import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeAssignment
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.AlgebraicGeometry.ZilberPink.Transport.HodgeSums
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main
import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-!
# Raw smooth assignment

Matching the measured state to the raw assignment, with size
equal to the neutral size.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

open Scale

section Native
variable {I : Type} [DecidableEq I] [Fintype I] {x : Smooth I}
  {d : I → ℤ} {g : Matrix I I ℂ}

private lemma shines (h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F d g) : Shows x.F d g :=
  ⟨h.isUnit,h.framed_eq⟩

-- cf. also G/Coefficients/BitFlags.framed_conj
private lemma shines' (h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F d g) (a : x.B.Antipodal 0 x.F) :
    Shows x.F (-d) (g.map (starRingEnd ℂ)) := by
  have y : Shows (fun p => conjSub (x.F p)) (-d) g :=
    ⟨h.isUnit, by have v := h.antipodal_iff.mp a; simp only [zero_sub] at v; exact v⟩
  have z := shows_scale (starRingEnd ℂ) y
  convert z using 1
  funext p
  dsimp only [ModuleFlag.vecScale]
  change _ = vecSpan Complex.conjAe.toRingEquiv.toRingHom _
  rw [vecSpan_eq_twistSub,← conjSub_eq_twistSub]
  simp

open OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing in
private lemma det_identity (h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F d g) :
    ‖g.det‖ * ‖x.B.Q.det‖ * ‖g.det‖ = 1 := by
  have t := congrArg (fun A => ‖A.det‖) h.diag
  simpa [OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix,norm_prod] using t

end Native

section
variable [M : World]

abbrev ComesFromEngine (a : ★ Arena) : Prop := ☆(∃ l : Engine, l.arena = a)

def rawRoll {a : ★ Arena} {n : Ix}
    (W : Sheet a) (x : Sm n) : Roll a rig n :=
  ☆(x.roll (fun i => W (i,-i)))

variable [Arith M] [BandRules M]
variable {S : Scale}
variable {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]

def sample (x : Sm (ixOf I)) (D : GL I (★ℝ)) : Case I :=
  ⟨sailFlag x,sailFlag x,D⟩

end

private lemma notes : ∀ᵂ M, ∀ [BandRules M] {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
    (x : Sm (ixOf I)) (g : iGL ℂ I) (p : iVec ℤ I) {d}, Codes I d p →
    ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F p g.val) → ☆(x.B.Antipodal 0 x.F) →
    Shows (sailFlag x) d (asGL ℂ I g).val ∧
    Shows (sailFlag x) (-d) (mirror (asGL ℂ I g)).val ∧
    cnorm (asGL ℂ I g).val.det * cnorm (sailPair (i := I) x).val.det *
      cnorm (asGL ℂ I g).val.det = 1 := by
  eventually M =>
  intro _ I _ _ _ x g p d b h t

  refine ⟨?_,?_,?_⟩
  · rw [‡(asGL_val ℂ)]
    refine ((‡(asFlt_shows ℂ) I _ _ _ _ b).mpr ?_).1
    transfer [h]; exact shines h
  · have e : (mirror (asGL ℂ I g)).val = asMat ℂ I I ✧(g.val.map star) := by
      ext i j
      change star ((asGL ℂ I g).val i j) = _
      lin_transfer
      rfl
    rw [e]
    refine ((‡(asFlt_shows ℂ) I _ _ _ _ (‡Codes.negative b)).mpr ?_).1
    transfer [h,t]; exact shines' h t
  · unfold sailPair
    lin_transfer [h]
    exact fun h => det_identity h

private lemma quote : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    (x : Sm (ixOf I)) {d : ℕ}, ComesFromEngine a → pairHeight x ≤ d →
    ∀ (g : iGL ℂ I) (p : iVec ℤ I), ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F p g.val) →
    rawRoll e.W x = (notate I e.W p ✧(-p)).stack.play ✧g.val := by
  eventually M =>
  intro _ k β a c e I _ _ _ x d warm w g p h
  have n : ∀ i : ★ℤ, |i| ≤ ((d : ★ℕ) : ★ℤ) → (cell e.W i (-i)).Viable := by
    intro i t
    rw [coeNZ,map_natCast] at t
    obtain ⟨z,rfl⟩ := standard_int_of_abs_le t
    rw [← Int.cast_neg]
    exact (e.sound (z,-z)).viable
  unfold rawRoll notate
  transfer [warm,n,h,w]
  obtain ⟨l,rfl⟩ := warm
  exact Smooth.roll_frame h (fun i b => (n i (b.trans (by exact_mod_cast w))).2)

lemma cast_sample : ∀ᵂ M, ∀ [BandRules M] {S : Scale} {β a c} (e : OrientationData S.k β a c)
    {I : Type} [FrameIx I] [DecidableEq I] [Fintype I] {x} {D : GL I (★ℝ)} {P : ℕ},
    ComesFromEngine a → S.PolarizedFrame x 0 D → pairHeight x ≤ P → Both (Cost S.k P) D →
    (sample x D).Costs S.k P ∧
    e.Sound (rawRoll e.W x) (e.weigh (sample x D)) ∧
    tally (e.weigh (sample x D)) = 0 := by
  eventually M =>
  intro _ S β a c e I _ _ _ x D P warm h w b
  have := e.giant
  have f := (‡PolarizedFrame.fits h w).1
  have m : (sample x D).Costs S.k P := ⟨f,f,b⟩
  refine ⟨m,?_⟩
  obtain ⟨g,y,l⟩ := h.frame
  obtain ⟨p,t,u⟩ : ∃ p : iVec ℤ I, ☆(OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame x.B x.F p g.val) ∧ ☆(InScale ⬡((P:★ℕ)) p) := by
    transfer [y,w]
    obtain ⟨p,t⟩ := y
    exact ⟨p,t,fun i => abs_le.mp ((abs_le.mpr (t.step_bounds i)).trans (by exact_mod_cast w))⟩
  obtain ⟨d,r⟩ := ‡exists_dots I p (standard_natCast P) u
  obtain ⟨s,j,z⟩ := ‡notes x g p r t (by have v := h.anti; transfer [v]; exact v)

  rw [‡quote e x warm w g p t,e.weigh_cast m.good rfl s j l]
  constructor
  · exact ‡sound_act e (‡sound_notate e r (‡Codes.negative r)) g
  rw [ht_act,ht_stack]
  have r₁ := (cnorm_pos (asGL ℂ I g).det_ne_zero).ne'
  have r₂ := (cnorm_pos (sailPair (i := I) x).det_ne_zero).ne'
  have r := congrArg (stamp S.k) z
  rw [stamp_one, stamp_mul (mul_ne_zero r₁ r₂) r₁, stamp_mul r₁ r₂,stamp,stamp] at r
  have h := e.ht_tame (h.polar.relax .subpower) (padSections I (e.lo 0))
  rw [ht_act] at h
  simp
  linarith only [r,h]

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
