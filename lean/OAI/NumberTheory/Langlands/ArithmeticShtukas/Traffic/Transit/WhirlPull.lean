module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips.Resilient
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorAct

/-!
# Whirl after acceleration by a branch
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

namespace Transit

variable [Theme.GrowLaw] (w : u.Transit D q S)
    (hp : p.Short)
include w hp

variable [CableKit] (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j)
    (t : i.tempo.roll b ≤ j.tempo)
include hi hj t

lemma whirl_after {k : I → s.Packet → TimeGroup K}
    (hk : g.Weave s U k) (hh : g.Weave s V h) (near : g.WindNear s b (k ∘ b.base) h) :
    u.motor D b p 1 i j ≫ u.whirl D p j h =
      u.whirl D p i k ≫ u.motor D b p 1 i j := by
  unfold whirl
  rw [w.motor_comp hp .one hh hi hj hj t (Tempo.roll_id _).le]
  change u.motor D _ _ (1 * h) i j = _
  rw [one_mul, b.trans_id]
  rw [w.motor_splice hp hk .one hh _ _ hi hi hj (Tempo.roll_id _).le t, b.id_trans]
  · rw [mul_one]
    exact near
  · rw [mul_one, b.id_trans]
    exact near

variable {a : Tips D G}

lemma motor_pull (r : a.Resilient) (c : I → Multiplier) :
    (u.motor D b p 1 i j).pull (a.read (c ∘ b.base) p j) = a.read c p i := by
  have he := Gov.gEcho_apt hi b
  rw [w.motor_echo hp hi hj t, (r.through hp hj _).isCharge.pull_comp,
    r.walk hp he hj t]
  exact r.echo hp hi he (f := b.reindex) ((location hp hi s).valid.sync_roll b) c


lemma whirl_pull {k : I → s.Packet → TimeGroup K}
    (hk : g.Weave s U k) (hh : g.Weave s V h) (near : g.WindNear s b (k ∘ b.base) h)
    (r : a.Resilient) (c : I → Multiplier) :
    (u.motor D b p 1 i j).pull ((u.whirl D p j h).pull (a.read (c ∘ b.base) p j)) =
      (u.whirl D p i k).pull (a.read c p i) := by
  have ch := (r.through hp hj (c ∘ b.base)).isCharge
  rw [← ch.pull_comp, w.whirl_after hp hi hj t hk hh near, ch.pull_comp,
    w.motor_pull hp hi hj t r]

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
