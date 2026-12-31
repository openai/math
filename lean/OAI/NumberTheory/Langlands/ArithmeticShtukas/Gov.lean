module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Settled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Government of horizontal stations

One such type for the regular case, and one per (allowed subtotal, stage)
for generic cases. The script (arithmetic root), year (issuer) and policy
are **fixed** throughout each case, in particular not varying year-by-year.
Agendas can still vary, but computed yearwise.

`Mature` is licensing of the stations at arithmetic solutions.
The other horizontal criteria are settlement/charter and use of
the right scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

/-- Dimension assignment for horizontal cases. -/
abbrev Config.dimensions (g : Config F) : ℕ → ℕ :=
  fun _ => g.clock.totalDim

structure Gov (g : Config F) (W : Type) (L : Ac.{0}) [Tensor L] where
  script : Script
  bureau : Bureau g W script
  year : Year L script
  buttons : year.Buttons

abbrev RGov (g : Config F) (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    (L : Ac.{0}) [Tensor L] :=
  Gov g (Acre g K) L

abbrev GGov (g : Config F) (L : Ac.{0}) [Tensor L] :=
  Gov g Unit L

namespace Gov

variable (H : Gov g W L)

abbrev years (I : Type) : Years L (H.script.theme I) := fun _ => H.year

abbrev coupon (I : Type) : (H.years I).Buttons := fun _ => H.buttons

abbrev Age (U : UFrame I) :=
  (H.years I).Age U (H.coupon I) g.dimensions

def Mature (U : UFrame I) (d : District g W I) : Prop :=
  ∀ ⦃x⦄ ⦃D : Deck U⦄ ⦃m⦄, d.Eligible U x → D.Under x.shape →
    (H.bureau.patch d x).OK D m → ∀ ⦃G : Face⦄, D.Covers G → G.Nonempty → H.Age U D G m

abbrev rPatch (R : RGov g K L) (c : County g K I) :=
  R.bureau.patch c.district

/-- Generic patch (definitional for `bureau.patch` on any district). -/
def gPatch (G : GGov g L) (x : Ramp g.clock I) : (G.script.theme I).Patch :=
  fun j => G.bureau.request () x.shape (x.colors j)

lemma patch_eq_gPatch (G : GGov g L) (d : District g Unit I) (x) :
    G.bureau.patch d x = G.gPatch x :=
  rfl

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
