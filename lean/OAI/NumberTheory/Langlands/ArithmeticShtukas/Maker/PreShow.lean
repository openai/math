module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Glow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ThresholdIso
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

/-!
# Singleton maker criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Maker

open _root_.CategoryTheory SatakeEq DG

variable (t : Maker G)

variable [Theme.GrowLaw] {q : Fuel} (l : D.BasicLaw)
    (n : G.Noon mainU q (g.district s _))
include l n

lemma covered : Covered G := by
  intro p i hp hi ti
  have v : mainTempo.Valid := ti ▸ hi.in_time
  have tr := (n.full (hp.dot_ok s mainU)).tracks l
  obtain ⟨_, h⟩ := tr.valid.valid.has_stop ⟨subset_rfl, subset_rfl⟩ v 0
  exact ⟨⟨p, hp, i, _, hi, h, ti, rfl⟩, rfl, rfl⟩

lemma enter_iso (plus : D.Plus) (rad : G.Radiant D mainU (g.district s _))
    : IsIso (t.enter D) := by
  have h := n.expand (x := (t.p.dot mainU).toRamp) (y := t.p.ramp _) (i := t.j)
    (t.short.dot_ok s mainU) (t.short.variegated mainU s) (t.p.dot_le mainU) t.core
  have k := (rad.glow l n t.short).entry_iso l plus (i := t.j) (j := t.i) h t.full
    (t.core_speed.trans t.speed.symm)
  exact k

end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
