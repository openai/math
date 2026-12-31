module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Transport of emitter tape slot cuts
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam

open Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
  {t : ETape P L} {B : Box L} {c d : t.CutFam B}

theorem Invariant.le_of_eventually (hc : Invariant c) (hd : Invariant d)
    (h : ∀ᶠ w in atTop, c w ≤ d w) (u : ℝ) : c u ≤ d u := by
  obtain ⟨w, huw, hw⟩ := ((eventually_ge_atTop u).and h).exists
  rw [← hc default huw, ← hd default huw]
  exact Mor.push_mono _ hw

theorem Invariant.eq_of_eventually (hc : Invariant c) (hd : Invariant d)
    (h : ∀ᶠ w in atTop, c w = d w) : c = d := by
  funext u
  obtain ⟨w, huw, hw⟩ := ((eventually_ge_atTop u).and h).exists
  rw [← hc default huw, ← hd default huw, hw]

theorem Invariant.tail (hc : Invariant c) : InvariantTail c :=
  Eventually.of_forall (fun _ p _ h => hc p h)

variable (ht : t.Laws)
include ht

open Arith.Bundle in
theorem InvariantTail.exists_extension (hc : InvariantTail c) :
    ∃ d : t.CutFam B, d.Invariant ∧ ∀ᶠ w in atTop, d w = c w := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hc
  let q : Nat.Primes := default
  let d : t.CutFam B := fun u => (t.radSG q B u (max a u)).push (c _)
  have hd {u w} (hw : a ≤ w) (huw : u ≤ w) :
      d u = (t.radSG q B u w).push (c w) := by
    dsimp only [d]
    rw [← ha _ (le_max_left a u) q (max_le hw huw), ← Mor.seq_push]
    unfold radSG
    rw [map_seq_map, ht.radS_trans q B (le_max_right ..) (max_le hw huw)]
  refine ⟨d, ?_, eventually_atTop.mpr ⟨a, fun w hw => ?_⟩⟩
  · intro p u v huv
    let b := max a u
    let w := v - u + b
    have hub : u ≤ b := le_max_right ..
    have hb : a ≤ b := le_max_left ..
    have e : v-u = w-b := (add_sub_cancel_right ..).symm
    have hbw : b ≤ w := by linarith
    have hvw : v ≤ w := by linarith
    rw [hd (hb.trans hbw) hvw, ← Mor.seq_push, hd hb hub, ← ha _ hb p hbw, ← Mor.seq_push]
    unfold radSG
    rw [map_seq_map, map_seq_map, ht.radS_comm p q B huv hub e]
  · rw [hd hw le_rfl, ha _ hw q le_rfl]

theorem InvariantTail.transport_invariant (hc : InvariantTail c) : Invariant c.transport := by
  have h := hc.exists_extension ht
  rw [transport, dite_eq_left h]
  exact h.choose_spec.1

theorem InvariantTail.eventually_transport (hc : InvariantTail c) :
    ∀ᶠ w in atTop, c.transport w = c w := by
  have h := hc.exists_extension ht
  rw [transport, dite_eq_left h]
  exact h.choose_spec.2

theorem InvariantTail.transport_eq (hc : InvariantTail c) {p : Nat.Primes} {u : ℝ}
    (h : ∀ᶠ w in atTop, (t.radSG p B u w).push (c w) = c u) :
    c.transport u = c u := by
  obtain ⟨w, huw, hw, hw'⟩ := ((eventually_ge_atTop u).and
    (h.and (hc.eventually_transport ht))).exists
  rw [← hc.transport_invariant ht p huw, hw', hw]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam
