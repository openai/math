module

public import OAI.NumberTheory.Langlands.BlochKato.World.Radial
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab

import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Apertures for slabs

Needed also at bad primes: the trivial label is valid locally even
there. Thus full aperture for a slab irrespective of the RF-label
specialization quality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

abbrev film (P : Pack) := W.P.t.T P.size

abbrev spot (p : Nat.Primes) (P : Pack) (a b : ℝ) :=
  B.P.sp p a b (W.film P)

abbrev gate (P : Pack) := W.P.label.kernel P.size

namespace Aligned

variable {W} [LengthComplete B.R.G] (h : W.Aligned)
include h

lemma slab (p : Nat.Primes) (P : Pack)
    {x y c : ℝ} (xy : x ≤ y) (len : y - x ≤ logPrime p) (hc : 0 < c)
    {f : Profile (C.G k)} (hf : f ≤ Profile.slab x y c)
    {d} (hcd : c * logPrime p ≤ d) (hw : d ≤ P.size)
    {a b} (hab : a ≤ b)
    (dep : b - a ≤ (d - c * logPrime p) * Real.exp x) :
    W.spot p P a b (W.bulb p P d) ≤ W.spot p P a b (W.gate P f) := by
  have l := h.projector.phase.label
  have hp := h.uses p
  refine le_trans ?_ (h.tape.places.sp_mono hp _ _ _ ((l.kernel_laws h.tape P.size_pos.le).anti hf))
  have u := h.tape.trivial_at Unit hp (fun _ => 1)
  have eq : W.P.label.kernel P.size (Profile.slab x y c) =
      (W.P.t.trivialLabel Unit).kernel P.size (Profile.slab x y c) := by
    obtain ⟨s,ps⟩ := FBand.exists_partition xy h.tape.pos
    rw [← ps.sup_slab hc,← ps.sup_slab hc,
      (l.kernel_laws h.tape P.size_pos.le).finset_sup,
      (u.label.kernel_laws h.tape P.size_pos.le).finset_sup]
    simp_rw [l.kernel_profile h.tape P.size_pos.le,u.label.kernel_profile h.tape P.size_pos.le]
  have hd : 0 ≤ d := (mul_nonneg hc.le (logPrime_pos p).le).trans hcd
  rw [eq, spot, bulb,
    h.tape.sp_radT hp hp (sub_nonneg.mpr hw) (sub_le_self _ hd)]
  refine le_trans (u.rad_le_actual_slab (y := y) hc.le le_rfl (sub_nonneg.mpr hw)
    (sub_le_self _ hd) hab (by simpa using dep)) ?_
  exact (u.sp_slab len hc.le (hcd.trans hw) le_rfl a b).ge

open _root_.Filter Spines

lemma probe (p : Nat.Primes) (P : Pack) {d} (hd : 0 < d) (hw : d ≤ P.size) :
    ∀ᶠ t : Strip (C.G k) in rightProbe, ∀ a b, a ≤ b → b - a ≤ d →
      W.spot p P a b (W.bulb p P d) ≤ W.spot p P a b (W.gate P t.profile) := by
  filter_upwards [rightProbe_deep p h.tape.pos hd] with t ht
  obtain ⟨Q,u,dep⟩ := ht
  intro a b hab le
  have w := Q.band.short.trans (h.tape.short.trans (tapeBandwidth_lt_logPrime p).le)
  rcases le_total 0 (d - Q.age * logPrime p) with hq | hq
  · rw [Box.lowerDepth,max_eq_left hq] at dep
    exact h.slab p P Q.band.lt.le w Q.pos u (sub_nonneg.mp hq) hw hab (le.trans dep)
  · rw [Box.lowerDepth,max_eq_right hq,zero_mul] at dep
    exact (hd.not_ge dep).elim

end Aligned

end OAI.NumberTheory.Langlands.BlochKato.World
