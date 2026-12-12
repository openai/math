module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ProbeSpec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Potential

/-!
# Propagation of probe depth

We instantiate the propagation induction with the target depth given
by `potential`: this propagates by infimal convolution because of

* the Jensen inequality, in a multiplication at a retained packet,
* a Lipschitz estimate, in an application of the controller.

For the scrambled input we additionally use the power rule at
the prime-power exponent `k`, separately from the induction.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Probes Set Propagate

variable {q : ℕ} (p : Params q) {E : Type} {V : View Plane E} {d : Depth q E}

/-- Attain the convex potential on the region. -/
private def probing (hs : d.Supports V) : Propagator (depthWindow p) V (ZMod q) where
  Good i x U := d.Has (d.ι x) (U.indicator (potential p i))
  subset hx hsub := by
    refine hx.nonneg.mono fun P => indicator_apply_le' (fun hp => ?_)
      (fun _ => le_max_right ..)
    rw [indicator_of_mem (hsub hp)]
    exact le_max_left ..
  union hx hy := (hx.sup hy).mono indicator_union_le
  zero := by rw [map_zero]; exact d.zero _
  sub hx hy := by rw [map_sub]; exact hx.sub_same hy
  wall hx hi := (hs hx).mono (indicator_wall (fun _ => potential_le p hi))
  mul {A B _ _ _ _ _} ha hb hx hy hi hik hgeom := by
    rw [map_mul]
    -- Use the better of support and propagated depth on each side.
    refine (hx.sup (hs ha)).mul (hy.sup (hs hb)) fun X Y => ?_
    refine via_small p (fun hp => potential_le p hik hp.1)
      (le_max_of_le_right (A.support_nonneg X))
      (le_max_of_le_right (B.support_nonneg Y)) ?_
    intro hp hX hY
    obtain ⟨hXb, hYb⟩ := hgeom X Y hp (max_le_iff.mp hX).2 (max_le_iff.mp hY).2
    rw [indicator_of_mem hXb, indicator_of_mem hYb]
    exact (potential_succ p X Y hi).trans (add_le_add (le_max_left ..) (le_max_left ..))
  bit {K _ _ _ _} hz hw _ hx hi hik := by
    rw [map_mul]
    refine (hs hz).mul hx.nonneg fun X Y => ?_
    refine via_small p (potential_le p hik) (K.support_nonneg X) (le_max_right ..) ?_
    intro hp hX _
    rw [indicator_of_mem (hw.step hi hp hX)]
    exact (potential_shift p hw X Y hi).trans (add_le_add le_rfl (le_max_left ..))

private theorem seedBase_eq :
    p.seedBase = ((depthWindow p).band 1 0).indicator (potential p 1) := by
  funext P
  simp [Params.seedBase, indicator, Window.band, potential, depthWindow]

/-- Both probe-depth estimates: convex propagation, and
the base estimate for scrambled input. -/
public theorem probePropagation : ProbePropagation where
  seed {q p E V n} s {d} hs hY := by
    rw [seedBase_eq] at hY
    intro i h x dx hi hh j
    have hx := (probing p hs).propagate dx hi hY j
    change d.Has _ _ at hx
    refine hx.nonneg.mono fun P => ?_
    unfold Params.seedDep
    split
    · rename_i hgood
      have hb : P ∈ (depthWindow p).band i h := depthWindow_trims p hh hgood
      rw [indicator_of_mem hb]
      exact le_max_left ..
    · exact le_max_right ..

  base {q _ p E V n} s {d} hs X hX hY j := by
    -- Scramble with no loss on a Lipschitz target.
    have hb : d.Has (d.ι (s.b j)) (fun P => p.c * X (P 0)) := by
      rw [Setup.b, scramble_apply_eq_sum, map_sum]
      refine Depth.sum fun l _ => ?_
      have hp : V.center.HoldsOn p.S (permEntry (ZMod q) s.ctrl j l) :=
        s.hctrl.map (fun π => if l = π.symm j then 1 else 0)
      rw [map_mul]
      refine (hs hp).mul (hY l) fun U W => ?_
      simpa only [mul_one, div_one] using lipschitz_shift p hX p.S_horizontal U W zero_lt_one
    -- Power rule; the signal itself is fixed by the power.
    obtain ⟨a, hk⟩ := p.k_pow
    have hpow : (s.b j) ^ (q ^ a) = s.b j := by
      funext e
      exact ZMod.pow_card_pow _
    have hb' := hb.pow a
    rw [← map_pow, hpow] at hb'
    refine hb'.mono fun P => ?_
    rw [hk, Nat.cast_pow]
    change _ ≤ _ * (_ * X (((q : ℝ) ^ a)⁻¹ * P 0))
    rw [div_eq_inv_mul]
    exact le_of_eq (by ring)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
