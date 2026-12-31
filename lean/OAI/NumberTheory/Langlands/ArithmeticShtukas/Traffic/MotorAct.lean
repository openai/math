module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorEcho
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.MotorSplice

/-!
# Constant stabilizers act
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

variable {p : Spark g} {i : G.Pad U} {j : G.Pad V}
open _root_.CategoryTheory

abbrev whirl (u : Traffic R G s) (D : Depot L) (p : Spark g) (i : G.Pad U)
    (h : I → s.Packet → TimeGroup K) :=
  u.motor D (.id U) p h i i

abbrev turn (u : Traffic R G s) (D : Depot L) (p : Spark g) (i : G.Pad U)
    (e : s.Packet → TimeGroup K) :=
  u.whirl D p i (fun _ => e)

namespace Transit

variable [Theme.GrowLaw] (w : u.Transit D q S)
    (hp : p.Short)
include w hp

variable [CableKit] (hi : G.GApt (p.ramp I) i)
    {h k : I → s.Packet → TimeGroup K}
    {e z : s.Packet → TimeGroup K}
include hi

lemma whirl_comp (hw : g.Weave s U h) (hk : g.Weave s U k) :
    u.whirl D p i h ≫ u.whirl D p i k = u.whirl D p i (h * k) :=
  w.motor_comp hp hw hk hi hi hi (Tempo.roll_id _).le (Tempo.roll_id _).le

lemma whirl_iso (hw : g.Weave s U h) : IsIso (u.whirl D p i h) :=
  ⟨u.whirl D p i h⁻¹,
    by rw [w.whirl_comp hp hi hw hw.inv, mul_inv_cancel]; exact w.motor_id hp hi,
    by rw [w.whirl_comp hp hi hw.inv hw, inv_mul_cancel]; exact w.motor_id hp hi⟩

lemma turn_one : u.turn D p i 1 = 𝟙 _ := w.motor_id hp hi

lemma turn_comp (he : g.Stabilizes s e) (hz : g.Stabilizes s z) :
    u.turn D p i e ≫ u.turn D p i z = u.turn D p i (e * z) :=
  w.whirl_comp hp hi (.const he) (.const hz)

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
