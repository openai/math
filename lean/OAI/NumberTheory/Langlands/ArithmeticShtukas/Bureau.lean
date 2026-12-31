module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsPalette

/-!
# Year recipes for horizontal stations

Eligibility (Cases) and the recipes for stations are separate data.

* `Bureau` fixes one script and a year-by-year agenda choice.
  No dependence on the frame or deck.
* `District` sets the agenda parameters as well as
  the reference and color predicate used for geometry.
* Regular: parameters `Acre` and districts given by counties.
* Generic (at fixed level and stage): parameters `Unit`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {W : Type} {s : Script}

open Supply Travel

/-- Year-by-year agenda and scale assignment. -/
structure Bureau (g : Config F) (W : Type) (s : Script) where
  request : W → Face → (Col → g.clock.Color) → s.Request

/-- District in which we will have solutions for any eligible ramp. -/
structure District (g : Config F) (W I : Type) where
  page : I → W
  r : I → g.d.Leg → ℝ
  color : UFrame I → (I → g.clock.Color) → Prop

abbrev County.district (c : County g K I) : District g (Acre g K) I :=
  ⟨c.acre, c.r, c.Color⟩

abbrev Config.district (g : Config F) (s : Stage g.d.N) (I : Type) : District g Unit I :=
  ⟨fun _ => (), 0, fun U => g.Packet s U.f⟩

namespace District

abbrev Eligible (d : District g W I) (U : UFrame I) :=
  Variegated (d.color U)

abbrev Pal (d : District g W I) (i : ℕ) (x : Palette g.clock U) :=
  x.Pal i (d.color U)

end District

namespace Bureau

variable (B : Bureau g W s)

/-- Assign a patch on the constant theme. -/
def patch (d : District g W I) (x : Ramp g.clock I) : (s.theme I).Patch :=
  fun j => B.request (d.page j) x.shape (x.colors j)

/-- Plot for any fixed ramp. -/
abbrev plot (U : UFrame I) (d : District g W I) (x : Ramp g.clock I) :=
  (B.patch d x).plot U x.shape

/-- Unary farm: star palettes at one slot. -/
def farm (U : UFrame I) (d : District g W I) (i : ℕ) :
    (s.theme I).Farm U (Palette g.clock U) :=
  ⟨d.Pal i, fun p => B.patch d p.toRamp⟩

abbrev realm (U : UFrame I) (d : District g W I) (i : ℕ) :=
  (B.farm U d i).realm

end Bureau
end OAI.NumberTheory.Langlands.ArithmeticShtukas
