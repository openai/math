module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.ByRoad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main

/-!
# Maker's edition

Part of our concrete determinant construction. This file specifies

* exact singleton category and reading spark;
* motion as a polygonal excursion via the reading spark, through
  the weaver lens implementing coefficient-level motion.

The specification is relative to a generic case and the chosen traffic.
Its fidelity therefore also requires qualifications on those inputs!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

open _root_.CategoryTheory

abbrev Spark.dot (p : Spark g) (U : UFrame I) : Palette g.clock U :=
  ⟨{ p.ramp I with shape := {p.hub} }⟩

/-- We work at last stage and standard main frame and tempo. -/
structure Maker (G : GGov g L) where
  p : Spark g
  short : p.Short
  i : G.Pad mainU
  j : G.Pad mainU
  full : G.GApt (p.ramp _) i
  core : G.GApt (p.dot mainU).toRamp j
  speed : i.tempo = mainTempo
  core_speed : j.tempo = mainTempo

namespace Maker

variable (t : Maker G) (D : Depot L)

abbrev C := (G.hub D {t.p.hub} t.j).C

abbrev B := (G.hub D t.p.face t.i).C

/-- Name inclusion through the main reading spark. -/
abbrev enter : t.C D ⟶ t.B D :=
  G.inc D (g.district (Stage.last g.N_pos) _)
    (t.p.dot mainU) (t.p.palette mainU) t.j t.i

variable (u : Traffic R G (Stage.last g.N_pos))

abbrev moved (z : g.d.High → TimeGroup K) : Palette g.clock mainU :=
  t.p.spin mainU (fun _ => g.highLag z)

abbrev shift (z : g.d.High → TimeGroup K) :=
  u.weave (.id mainU) (fun _ => z)

def ByMotion (z : g.d.High → TimeGroup K) (f : t.B D ⟶ t.B D) : Prop :=
  ∃ n, (shift u z).Boarded (G.gPatch (t.moved z).toRamp) t.i n ∧
    ∃ h, G.ByRoad D (g.district (Stage.last g.N_pos) _) t.p.slot
          (t.moved z) (t.p.palette mainU) (t.i.roll (.id _) n) t.i h ∧
      f = D.emit (shift u z) _ t.i.data n ≫ h

structure Legitimate (η : (g.d.High → TimeGroup K) → (t.C D ⟶ t.C D)) : Prop where
  enter : IsIso (t.enter D)
  iso (z) : g.Fixes z → IsIso (η z)
  motion (z) : g.Fixes z → ∃ f, t.ByMotion D u z f ∧ η z ≫ t.enter D = t.enter D ≫ f

end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
