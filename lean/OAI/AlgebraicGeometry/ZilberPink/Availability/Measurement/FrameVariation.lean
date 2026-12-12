module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.LowEstimates

/-!
# Disk rule from slowly varying frame on unit disk

Wide-band measurement on half disk.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

open ComplexAPI

lemma disk : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P K}, ComesFromEngine a → 1 ≤ c → X.Costs k P → Wide k (margin P) K →
    ∀ {d p}, InScale P d → Codes I d p →
    ∀ {g : CellPath (ixOf I)}, Enough k g p →
    ∀ {F : ★ℂ → ModuleFlag (★ℂ) I},
    (∀ z, cnorm z ≤ 1 → ∃ v : GL I (★ℂ), v.val = asMat ℂ I I (eval g z) ∧
      Shows (F z) d v.val ∧ GaugeClose (Subpower k) X.rack v) →
    e.DiskRep (1/2) (fun z => e.meter.run K {X with F := F z}) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P K warm cl h w d p t l g b F y
  have fit z (hz : cnorm z ≤ 1) : Fits P (F z) := by
    obtain ⟨_,_,r,_⟩ := y z hz
    exact r.fits_iff.mpr t
  have hgt z (hz : cnorm z ≤ 1) : FlagInterpolation.ht (F z) = ∑ i, d i := by
    obtain ⟨_,_,r,_⟩ := y z hz
    exact r.ht

  have j : (1:★ℝ) / 2 ≤ 1 := by norm_num
  refine e.flex h w (fun z r => fit z (r.trans j)) (fun z r => hgt z (r.trans j)) ?_

  obtain ⟨q,n⟩ := ‡lowQ I P
  have s := ‡stock e t l n
  have r := ‡sound_notate e l n
  have := ixOf_finite I
  obtain ⟨u,o,cost,f⟩ := ‡shows_fill warm e.huge_k cl s b r.viable
  refine ‡half_filled e w.1 (e.resolves h w) _ (fun z =>
    (notate I e.W p q).stack.play (eval g z)) ?_ u o cost f
  intro z hz
  refine ⟨?_, e.shelve _ (e.row_box (X.fits_bare (fit z hz)))⟩
  obtain ⟨v,m,k,a⟩ := y z hz
  rw [e.row_cast X (fit z hz) k a,act_apply,m]
  exact r.play _ (by rw [← m]; exact v.det_ne_zero)

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
