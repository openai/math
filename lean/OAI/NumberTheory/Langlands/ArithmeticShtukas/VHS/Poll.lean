module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Surface
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Recipe tickets for a vertical year era
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)

open Emission

variable {L : Ac.{0}} [Tensor L]
  (G : GGov g L)
  {I J : Type} {U : UFrame I} {V : UFrame J}


open Cuisine

/-- Straits at the (uniform) campaign level. -/
abbrev strait (t : TariffCard) (a : ℚ) : Tide.Strait (xy b ι) where
  x := (side b ι).hub.2
  y := (side b (!ι)).hub.2
  bound := (t.g : ℝ) * a

lemma strait_sound {t : TariffCard} (g0 : 0 < t.g) {a : ℚ} (ha : 0 < a) :
    (strait b ι t a).Sound where
  good := xy_good b ι
  left := (side b ι).hub_mem
  right := (side b (!ι)).hub_mem
  nonneg := mul_nonneg (Rat.cast_nonneg.mpr g0.le) (Rat.cast_nonneg.mpr ha.le)

lemma strait_bound (t : TariffCard) (a : ℚ) :
    (strait b ι t a).bound = (thermo b ι t).threshold a :=
  (Rat.cast_mul t.g a).symm

variable [Serre.Available.{0}]

/-- One recipe per station (no deck parameter), aperture and
orientation. Claims separately, in particular movement on positive
usages and the wage package at fixed widths. -/
structure Poll (U : UFrame I) (x : Years L (G.script.theme I)) where
  recipe (m : (G.script.theme I).Records) (ι : Bool) (a : ℚ) :
    Recipe U (x.lamp m) (Worth.Mask g.setup)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
