module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Operations
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim
import OAI.NumberTheory.Transcendence.ACF.QE
import OAI.NumberTheory.Transcendence.ACF.Compactness
import OAI.NumberTheory.Transcendence.Groups.Affine.IrredCert
import all OAI.NumberTheory.Transcendence.MumfordTate.J.CoverAlgorithm

/-!
# Affine irreducibility-dimension certificates

Here we use positive certificates by the previous algorithms
(`Groups.Affine.IrredCert` and `OAI.NumberTheory.Transcendence.MumfordTate.J.Cover.Algorithm`); we apply
them following/adapting `OAI.NumberTheory.Transcendence.PeriodRelations.Main.Recover`, cf.
`OAI.NumberTheory.Transcendence.PeriodRelations.Playback.Station.Judge`. The construction of
`ACF` follows the earlier proof.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Groups
open AG Set

variable {ι : Type} [Fintype ι] [ERep ι] [Easy ι]

open ACF in
lemma cert : Eff (fun (l : Form ι) d b => IrredCert (variety l) d b) := by
  have := EnumQbar.assemblyStep
  have := Logic.assemblyStep
  have := Transfer.assemblyStep
  eff_intro l d b
  eff_apply Transfer.decide
  unfold variety
  acf_eff [OAI.NumberTheory.Transcendence.MumfordTate.J.Cover.sd_irredCert]

public lemma semi_cert :
    Can (INPUT (s : Set (ι → ℂ)) (d : ℕ), semi (ZI s ∧ dimZ s = d)) := by
  eff_intro (s,h) d
  eff_obtain l hl : FIND l, variety l = s
  · eff_search
    · exact (coded h).exists_form
    · eff
    · eff
  rw [zi_iff_zIrreducible, dimZ_eq_zdim,
    ← exists_irredCert_iff (zk_iff_zConstructible.mp (coded h).zk), ← hl]
  eff [cert]

end OAI.AlgebraicGeometry.ZilberPink.Listing
