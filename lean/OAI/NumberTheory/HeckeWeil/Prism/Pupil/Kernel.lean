module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Spin
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Spectrum

/-!
# Supply KernelAPI
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Pupil

instance : KernelAPI where
  scaled_nonneg := scaled_nonneg
  scaled_le_starBeta := scaled_le_starBeta
  scaled_anti := scaled_anti
  scaled_cont := scaled_cont
  scaled_cont_full := scaled_cont_full
  scaled_limit := scaled_limit
  beta_nonneg := beta_nonneg
  measurable_scaled := measurable_scaled
  measurable_kernel := measurable_kernel
  measurable_slice := measurable_slice
  measurable_betaSite := measurable_betaSite
  volume_site := volume_site
  flux_scale := flux_scale
  bose_split := bose_split
  flux_split := flux_split
  bose_integrableOn := bose_integrableOn
  bose_integrable := bose_integrable
  bose_PL0 := bose_PL0
  bose_PL := bose_PL
  lens_finite := lens_finite
  spectrum_finite := spectrum_finite
  spectrum_integrable := spectrum_integrable
  spectrum_star := spectrum_star
  spectrum_shift _ := spectrum_shift _ _ _
  bose_hinge u _ h := bose_hinge u h
  partition_full := partition_full
  partition_zero := partition_zero
  lens_mass := lens_mass
  bose_hom := bose_hom

end OAI.NumberTheory.HeckeWeil.Prism.Pupil
