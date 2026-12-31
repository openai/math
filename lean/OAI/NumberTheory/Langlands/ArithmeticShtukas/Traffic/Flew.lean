module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.Mobile

/-!
# Spark flight to spun endpoint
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

namespace Traffic

variable {u : Traffic R G s} {q : Fuel}
variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}
    {δ : g.d.Leg → ℝ} {c : LongPlan g K J}

variable {p : Spark g} {d d' : J → g.d.Leg → ℝ} {t : Tempo V}
    {i : G.Pad U} {j j' : R.Pad V}

open _root_.CategoryTheory

structure Runway (G : GGov g L) (b : U.Branch V) (p : Spark g)
    (i : G.Pad U) (t : Tempo V) : Prop where
  short : p.Short
  apt : G.GApt (p.ramp I) i
  time : i.tempo.roll b ≤ t

structure Flew (R : RGov g K L) (S : Finset Nat.Primes)
    (b : U.Branch V) (t : Tempo V) (p : Spark g)
    (h : J → s.Packet → TimeGroup K)
    (c : LongPlan g K J) (d : J → g.d.Leg → ℝ) (j : R.Pad V) : Prop where
  flight : g.Flight S s b h c
  ok : c.OK V
  twine : g.Twine s b h (p.ramp I) (p.spin V d).toRamp
  endpt : R.Here (County.long c).district p.slot t (p.spin V d) j

abbrev arc (u : Traffic R G s) (D : Depot L) (b : U.Branch V) (p : Spark g)
    (i : G.Pad U) (h : J → s.Packet → TimeGroup K)
    (c : LongPlan g K J) (d : J → g.d.Leg → ℝ) (j : R.Pad V) :
    (G.hub D p.face i).C ⟶ (R.hub D p.face j).C :=
  D.dispatch (u.fly b h) (R.rPatch (.long c) (p.spin V d).toRamp) p.face p.face i j


abbrev span (U : UFrame I) (V : UFrame J) (p : Spark g) (d : J → g.d.Leg → ℝ) : Tandem g U V :=
  ⟨p.palette U, (p.spin V d).colors⟩

namespace Flew

variable (f : Flew R S b t p h c d j) (a : Runway G b p i t)
include f a

omit [Serre.Available] in
lemma leg :
    Tandem.Leg (g.district s I) (County.long c).district p.slot (g.Weft s b h)
      i.tempo t (span U V p d) i j :=
  ⟨location a.short a.apt s, f.endpt, f.twine.weft⟩

variable (w : u.Transit D q S)
include w

lemma delivers : ∃ v, (u.fly b h).Delivers (G.coupon I) (R.coupon J) g.dimensions
    (R.rPatch (.long c) (p.spin V d).toRamp) p.face p.face i j v := by
  obtain ⟨δ, hδ⟩ := f.flight.driftTo f.ok
  have g' := (w.flyPact f.flight f.ok hδ p.slot).delivers a.time (f.leg a)
  exact ⟨_, g'⟩

lemma relocate [Theme.GrowLaw] [CableKit] (r : Flew R S b t p h c d' j') :
    u.arc D b p i h c d' j' =
      u.arc D b p i h c d j ≫
        R.through D (County.long c).district p.slot (p.spin V d) (p.spin V d') j j' := by
  obtain ⟨δ, hδ⟩ := f.flight.driftTo f.ok
  have g' := (w.flyPact f.flight f.ok hδ p.slot).square a.time (f.leg a) (r.leg a)
  unfold Tandem.Square at g'
  erw [(w.rush U).through_id (f.leg a).left.toAt, Category.id_comp] at g'
  exact g'

end Flew
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
