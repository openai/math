module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap

-- internal

/-!
# Spatial clamp into a cylinder

Interface extracted from Fourth.Exterior.Exact. Use the generic Wrap
clamp at radius 2 (large enough to preserve even the whole unit tube);
postcompose by a radial shrink.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Clip

set_option autoImplicit false

open Extensions

/-- Smooth spatial “retraction”: range inside radius R, identity within radius r,
time-equivariant and space periodic. -/
structure Retract (R r : ℝ) (p : X 4 → X 4) : Prop where
  maps (x) : rad (p x) < R
  eq (x) : rad x < r → p x = x
  add (x) (t : ℝ) : p (x + X.cons t 0) = p x + X.cons t 0
  space (x) (k : Torus.Z 3) : p (x + X.cons 0 (Torus.step k)) = p x
  smooth (n : ℕ∞) : ContDiff ℝ n p

lemma retract {R r : ℝ} (hr : 0 < r) (hlt : r < R) (hle : R ≤ 1) :
    ∃ p, Retract R r p := /-impl-/ by
  obtain ⟨q, clamp, per⟩ := Wave.Energy.Wrap.wave (d := 3) zero_lt_two Real.two_le_pi
  let χ : ContDiffBump (0 : ℝ) := ⟨r^2, R^2, by positivity,
    pow_lt_pow_left₀ hlt hr.le (by decide)⟩
  let f (y : X 3) := χ (len y ^ 2) • y
  refine ⟨fun x => X.cons (x 0) (f (q x.tail)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [rad_cons]
    generalize q x.tail = y
    unfold f
    have pos := hr.trans hlt
    rcases lt_or_ge (len y) R with h | h
    · rw [len_smul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (len_nonneg _) χ.le_one).trans_lt h
    · have bound : R^2 ≤ len y ^ 2 := pow_le_pow_left₀ pos.le h 2
      rw [χ.zero_of_le_dist (by simpa using bound), zero_smul, len_zero]
      exact pos
  · intro x hx
    have hx' : ‖x.tail‖ ≤ 2/2 := (norm_le_len _).trans
      ((hx.trans hlt).le.trans (hle.trans (by norm_num)))
    have bound : len x.tail ^ 2 ≤ r^2 := pow_le_pow_left₀ (rad_nonneg x) hx.le 2
    unfold f
    rw [clamp.eq _ hx', χ.one_of_mem_closedBall (by simpa using bound), one_smul, X.cons_tail]
  · intro x t
    rw [← X.cons_add, Pi.add_apply, X.cons_zero, X.tail_add, X.tail_cons, add_zero, add_zero]
  · intro x k
    rw [Pi.add_apply, X.cons_zero, add_zero, X.tail_add, X.tail_cons, per]
  · intro n
    have cd : ContDiff ℝ n f := (χ.contDiff.comp contDiff_len_sq).smul contDiff_id
    exact (contDiff_apply ℝ ℝ 0).xcons
      (cd.comp ((clamp.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp X.contDiff_tail))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Clip
