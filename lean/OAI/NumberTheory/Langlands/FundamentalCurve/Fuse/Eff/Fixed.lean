module

public import OAI.NumberTheory.Langlands.Efficiency
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Fixed cut lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {t : Tape P L} (ht : t.Valid)
include ht

namespace Eff

omit ht in
lemma bot (t : Tape P L) (X w) : t.Fixed X w ⊥ := by
  intro p q hp hq v hv
  rw [Mor.push_bot, Mor.push_bot]

lemma top (X w) : t.Fixed X w ⊤ := by
  intro p q hp hq v hv
  rw [Mor.push_top, Mor.push_top, (ht.radSG_iso hp X hv).epic.range,
    (ht.radSG_iso hq X hv).epic.range]

lemma inf {U V} (hU : t.Fixed X w U) (hV : t.Fixed X w V) : t.Fixed X w (U ⊓ V) := by
  intro p q hp hq v hv
  rw [(ht.radSG_iso hp X hv).monic.push_inf, (ht.radSG_iso hq X hv).monic.push_inf,
    hU hp hq hv, hV hp hq hv]

omit ht in
lemma sup {U V} (hU : t.Fixed X w U) (hV : t.Fixed X w V) : t.Fixed X w (U ⊔ V) := by
  intro p q hp hq v hv
  rw [Mor.push_sup, Mor.push_sup, hU hp hq hv, hV hp hq hv]

lemma rad_comm {r : Nat.Primes} (hr : r ∈ t.uses) (X) (hu : u ≤ v)
    (hp : p ∈ t.uses) (hw : u ≤ w) {z} (hz : v-u = z-w) (U) :
    (t.radSG p X v z).push ((t.radSG r X u v).push U) =
      (t.radSG r X w z).push ((t.radSG p X u w).push U) := by
  unfold Tape.radSG
  rw [← Mor.seq_push, ← Mor.seq_push, ← Bundle.map_seq, ← Bundle.map_seq,
    ht.radS_comm X hr hp hu hw hz]

lemma radix {r} (hr : r ∈ t.uses) (X) (hu : u ≤ v) (U) :
    t.Fixed X v ((t.radSG r X u v).push U) ↔ t.Fixed X u U := by
  constructor
  · intro h p q hp hq w hw
    have hz : v-u = (w+v-u)-w := by ring
    apply (ht.radSG_iso hr X (by linarith : w ≤ w+v-u)).monic.push_injective
    rw [← rad_comm ht hr X hu hp hw hz, ← rad_comm ht hr X hu hq hw hz]
    exact h hp hq (by linarith)
  · intro h p q hp hq z hz
    have hw : u ≤ z+u-v := by linarith
    rw [rad_comm ht hr X hu hp hw (by ring), rad_comm ht hr X hu hq hw (by ring), h hp hq hw]

lemma res_push (hy : Y ≤ X) {U} (h : t.Fixed X w U) :
    t.Fixed Y w ((t.resG X Y w).push U) := by
  intro p q hp hq v hv
  rw [← Mor.seq_push, ← ht.radS_resG hp hy hv, Mor.seq_push, h hp hq hv,
    ← Mor.seq_push, ht.radS_resG hq hy hv, Mor.seq_push]

lemma res_pull (hy : Y ≤ X) {V} (h : t.Fixed Y w V) :
    t.Fixed X w ((t.resG X Y w).pull V) := by
  intro p q hp hq v hv
  have e r (hr : r ∈ t.uses) :
      (t.radSG r X w v).push ((t.resG X Y w).pull V) =
        (t.resG X Y v).pull ((t.radSG r Y w v).push V) := by
    rw [← (ht.radSG_iso hr X hv).epic.push_pull ((t.resG ..).pull ((t.radSG ..).push V)),
      ← Mor.seq_pull, ht.radS_resG hr hy hv, Mor.seq_pull, (ht.radSG_iso hr Y hv).monic.pull_push]
  rw [e p hp, e q hq, h hp hq hv]

lemma chain (hp : p ∈ t.uses) (X) (hu : u ≤ v) (hv : v ≤ w) (U) :
    (t.radSG p X v w).push ((t.radSG p X u v).push U) = (t.radSG p X u w).push U := by
  unfold Tape.radSG
  rw [← Mor.seq_push, ← Bundle.map_seq, ht.radS_trans X hp hu hv]

end Eff

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
