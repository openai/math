module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Lights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Audience

/-!
# Arch taper theorem
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open Common P4 P6.SampleSpec
open BSDSpec.Libra _root_.CategoryTheory CategoryTheory Log
open WX.Radio (ear)

variable {C : Context} (B : Bead C)

lemma listen_arch {n} (hx : (staff B double).N ≤ n) :
    ((lamp B).q hx).arch = listen B n := by
  change (ear C).map (B.flame (width n)).toReal = _
  rw [listen, full_eq, reading, solo, octave, ← (coiled B).arch]
  exact congrArg _ ((Raw.baseChange C.R.W.archAQ).map_comp ..)

public theorem shadows (U : Patch) {test} (h : Accurate B double () U test) :
    Shadows atlas (lamp B) U test := by
  refine ⟨occupied h (.inl rfl), fun t _ _ r x e => ?_⟩
  refine (wave_patch U t (aimed h t) r x e).congr fun i => ?_
  rw [listen_arch]; rfl

lemma turn_arch (z : ℂ) :
    turnOver atlas (lamp B) z = (ear C).map (B.cMass z) := by
  rw [rotate, Functor.map_add, ear_smul, ear_smul, (ear C).map_id]
  rfl

variable (Y : GS ℚ) [Y.IsSplitSemiAV]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ Y.Lie)

lemma sample_arch {n} (hy : (staff B Y.primary).N ≤ n) (i) :
    ((lyra B Y b).π hy i).arch = sample B Y b i n := by
  change (ear C).map (B.spark Y b (width n) i).toReal = _
  let e : note B Y b i = _ := ((rimmed B Y b).arch i).symm
  rw [sample, reading, e]
  unfold Bead.spark Proj.Hom.real Proj.Hom.toReal
  congr 1
  rw [Functor.map_comp, Functor.map_comp]

public theorem soundings
    (j : Y.primary.obj.ι) {test} (h : Accurate B Y.primary j ⊤ test) :
    Soundings atlas (lyra B Y b) ((Y.perMatrix b).col j) test := by
  refine ⟨occupied h (.inr Y.low_primary), fun t i => ?_⟩
  refine (wave_column B Y b j t (aimed h t) i).congr fun k => ?_
  rw [sample_arch, listen_arch, turn_arch]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
