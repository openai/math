module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot.Tenderloin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUp.Relax

import OAI.NumberTheory.Langlands.LatticeModifications.EmissionHop

/-!
# Widened payroll exercises on a paired stall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {q p : Pole g K} {a : Pilot q p} {b : Spark g}


/-- Geometry available to any stall of the era. -/
structure Market (R : RGov g K L) (D : Depot L) (fuel : Fuel) : Prop where
  tempo : mainTempo.Valid
  up : RUp R fuel
  rush : ∀ z : AbsPlan g K, z.OK →
    R.RushHour D mainU fuel (County.absolute z).district

namespace Pilot

structure Stall (a : Pilot q p) (b : Spark g) (D : Depot L) (R : RGov g K L)
    (s : ℕ) (x : Palette g.clock mainU) (i j : R.Pad mainU) : Prop where
  plain : R.Exercise a.v s x (a.xy b) i j
  pay : R.Salaried a.host s x j
  here : (a.patch b R).Apt x.shape b.union i
  there : (a.patch b R).Apt x.shape b.union j
  line : R.line D a.v x (a.xy b) i j =
    D.walk (R.years MainIdx) (a.patch b R) x.shape b.union i j

abbrev Left (a : Pilot q p) (b : Spark g) (D : Depot L) (R : RGov g K L) :=
  a.Stall b D R b.slot (a.xPal b)

abbrev Right (a : Pilot q p) (b : Spark g) (D : Depot L) (R : RGov g K L) :=
  a.Stall b D R b.twin.slot (a.yPal b)

variable {fuel : Fuel} {i : R.Pad mainU}
variable [Theme.GrowLaw]

lemma Valid.stall (h : a.Valid b) (m : Market R D fuel) (pad : a.Pad b R i)
    {s x} (hx : (County.absolute a.host).district.Pal s x)
    (pl : (County.absolute a.v.plain).district.Pal s x) (le : x ≤ a.xy b) :
    ∃ j, a.Stall b D R s x i j := by
  have hr := m.rush _ h.host
  have e := h.twoHost.eligible
  obtain ⟨j, hj, tj⟩ := hr.at_exists hx m.tempo
  have there := hr.expand hx.eligible e.toVariegated le hj.apt
  have plain : (County.absolute a.host).Retreat (I := MainIdx) (.absolute a.v.plain) :=
    .plain
  have sub : x.shape ⊆ b.union := le.1
  have ne := hx.eligible.nonempty
  have here := (Theme.Patch.sector_sub _ sub le_rfl).apt pad.apt
  refine ⟨j, ?_, ⟨hj, h.host, tj⟩, here, there, ?_⟩
  · refine ⟨⟨⟨pl, ?_⟩, h.vista.plain, tj⟩, le, h.twoPlain.eligible.toVariegated,
      ?_, pad.tempo⟩
    · exact m.up.retreat ⟨hx.eligible,e.ok⟩ hj.apt plain
    · exact (Theme.Patch.sector_sub _ sub le_rfl).apt (m.up.retreat e pad.apt plain)
  · exact (m.up.walk_retreat hr.basic e ne sub here there
      (pad.tempo.trans tj.symm).le plain).symm

lemma Valid.stalls (h : a.Valid b) (m : Market R D fuel) (pad : a.Pad b R i) :
    (∃ j, a.Left b D R i j) ∧ (∃ j, a.Right b D R i j) :=
  ⟨h.stall m pad h.twoHost.left h.twoPlain.left x_le,
   h.stall m pad h.twoHost.right h.twoPlain.right y_le⟩

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
