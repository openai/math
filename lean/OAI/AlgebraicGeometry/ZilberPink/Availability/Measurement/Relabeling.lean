module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.SmoothAssignment
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FractionalIsomorphism
public import OAI.AlgebraicGeometry.ZilberPink.Availability.DyadicSample
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DigitPair
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-! Relabeling and the back-transported assignment. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

open Scale

private lemma transposeP {I : Type} [DecidableEq I] [Fintype I] (K : Region)
    (g : GL I ℤ_[2]) :
    (DigitWindows.PairedData.stereo I K).tr (DigitWindows.PairedData.stereo I K) (DigitWindows.copP K g.val) =
    (renameP K g).symm.toAddMonoidHom := by
  rw [DigitWindows.PairedData.tr_copP,DigitWindows.copP_eq]
  apply AddMonoidHom.ext
  intro x
  change DigitWindows.cop (reduceP K g).valᵀ x =
    ((DigitWindows.ccontra (Word K)) (reduceP K g))⁻¹ x
  rw [← map_inv,DigitWindows.ccontra_cop,inv_inv]

def chime [M : World] {a : ★ Arena} {n : Ix} (W : Sheet a)
    (K : Band) (x : Sm n) : (K.wire n).Register a :=
  ☆(x.rawSong (fun i => W (i,-i)) K)

lemma rep_chime : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {x} {X : e.Orb I},
    e.Sound (rawRoll e.W x) X → ☆x.Regular → ∀ K,
    e.Rep (chime e.W K x) (untwist (sailMove x) (band K X)) := by
  eventually M =>
  intro _ k β a c e I _ _ _ x X h t K
  obtain ⟨m,l⟩ := ‡sailMove_regular I x t
  obtain ⟨r,b,g⟩ : ∃ r : Relabel (K.line I) (K.line I),
      r.Mirrors (K.pMap (sailZ (i := I) x)⁻¹.val) ∧
      chime e.W K x = r.play ((rawRoll e.W x).band K) := by
    unfold sailZ chime rawRoll
    rw [‡(asGL_inv ℤ_[2]),‡(asGL_val ℤ_[2]),Band.pMap_asMat]
    transfer
    exact ⟨_,transposeP ..,rfl⟩
  rw [g,untwist_push l,m, ← map_inv,
    show (dyGL (sailZ (i := I) x)⁻¹).val = (sailZ x)⁻¹.val.map dyMap from rfl, (numer_dy _).push]
  exact (h.band K).play b

lemma smooth : ∀ᵂ M, ∀ [BandRules M] {S : Scale} {β a c} (e : OrientationData S.k β a c)
    {I : Type} [FrameIx I] [DecidableEq I] [Fintype I] {x : Sm (ixOf I)} {D : GL I (★ℝ)} {P : ℕ},
    ComesFromEngine a → ☆x.Regular →
    S.PolarizedFrame x 0 D → pairHeight x ≤ P → Both (Cost S.k P) D →
    ∀ K : Band, K.Holds (sLog S.k) (margin P) →
    let y := untwist (sailMove x) (e.meter.run K (sample x D))
    e.Rep (chime e.W K x) y ∧
    ValuedLattice.size y = ((K.high 0).line I).mass (sLog S.k) := by
  eventually M =>
  intro _ S β a c e I _ _ _ x D P warm t h w b K k
  obtain ⟨m,r,v⟩ := ‡cast_sample e warm h w b
  refine ⟨‡rep_chime e r t K, ?_⟩
  rw [untwist_size (‡sailMove_regular I x t).2, meter_run,
    show _ = _ from e.focused m k,v,zero_add,Band.mass_line]
  have p := level_mono e.huge_k.log.nonneg
  obtain ⟨l,g⟩ := k.mono (x := 0) (by positivity)
  rw [neg_zero,Band.left] at l
  rw [Band.right] at g
  rw [Band.left,Band.lo_high,p.map_max,p.map_min,map_zero,min_eq_right g,max_eq_right l,sub_zero]
  simp [Band.right]

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
