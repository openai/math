module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Power
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
contact set of the tangent, then take the finite maximum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {o u a : Sig n E (ZMod q)}

theorem Deep.pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le

private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.contact := by
  refine (hu.rem_high l).pow_k.high fun _ hp => ?_
  rw [cap_on (contact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)

private theorem high_lower (l : Tangent p p.psi) (t : Context s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.contact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := contact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  pulse_bound p [h1]

variable [Fact q.Prime]

/-- Frobenius fixes genuine vectors. -/
theorem pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _

private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, pow_fix]

/-- Boost for one tangent, on its contact set. -/
theorem Context.local_boost (t : Context s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.contact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.add_eq, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (goal_bound hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.contact :=
      (ro.rem_high l).restrict (contact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact goal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg

theorem Context.boost (t : Context s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.boostDep := by
  obtain ⟨S, hS⟩ := cover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.boostRegion := by
    by_contra hn
    rw [Params.boostDep, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.boostDep, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
