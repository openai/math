module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Rigging
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Deadweight
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Reel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
variable (z : Run)

@[internal] def halyard : z.Lineup z.cfg.L z.bull :=
  ℙᶠ(F.halyard (.inl 0))

abbrev bulls := z.Both z.bull z.bull

@[internal] def braces : z.Lineup z.cfg.twin z.bulls :=
  ℙᶠ(F.braces (.inl 0))

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Sail of width x. -/
abbrev sail (x : ℝˢ) := z.lot (z.cubeKey x)

abbrev mast := z.sail z.master
abbrev masts := z.combine z.mast z.mast

lemma cued_sail {x} (hx : z.Size x) : z.Cued (z.sail x) z.bull :=
  z.horn_on (z.cube_fit hx) (z.cube_print hx)

lemma focus_sail {x} (hx : z.Size x) :
    z.Focus (z.sail x) z.halyard (z.rangeLog x) := by
  have h := z.cube_print hx; have c := z.curtain
  have e := z.empty_cube_width x
  have d := z.cube_width x
  gstd with h c e d
  simpa only [d] using F.focus_halyard h c e

lemma focus_masts : z.Focus z.masts z.braces (z.rangeLog z.master) := by
  have h := z.cube_print z.size_master; have c := z.curtain
  have e := z.empty_cube_width z.master
  have d := z.cube_width z.master
  gstd with h c e d
  simpa only [d] using F.focus_braces h c e

lemma aboard : z.Cued z.mast z.bull := z.cued_sail z.size_master
lemma together : z.Cued z.masts z.bulls := z.aboard.combine z.aboard

variable [z.Starry]

lemma weight_sail {x} (hx : z.Size x) :
    (z.rc (z.sail x)).dim = z.base.unit * z.G.res x :=
  (z.tapped_axis hx).dim.symm.trans (z.dims hx)

lemma laden : z.Laden z.mast z.halyard := by
  refine ⟨z.aboard,z.focus_sail z.size_master,z.cfg.modL,?_⟩
  rw [z.cfg.multiple_L, Scale.res_one, one_mul]
  exact z.weight_sail z.size_master

lemma laden₂ : z.Laden z.masts z.braces := by
  refine ⟨z.together,z.focus_masts,z.cfg.modTwin,?_⟩
  rw [masts,z.rc_combine z.aboard.toFeed z.aboard.toFeed,Zone.dim_prod,
    z.cfg.multiple_twin, Scale.res_ofNat, mast, z.weight_sail z.size_master,
    two_mul, mul_add]

end Run

end OAI.NumberTheory.EllipticRank.Casting
