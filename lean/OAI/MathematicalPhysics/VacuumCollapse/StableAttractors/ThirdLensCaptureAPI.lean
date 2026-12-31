module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch.ThirdLensHold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensViewing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation

-- end internal

/-!
# Angular capture (ELens.10)

For an approximate ray entering a thin wire near the central launch,
if the angular deviation is power-small but not too small, it can't
follow the lens turn: at a time power-close to bend time its direction
(normalized spatial covector) must be power-close to the incident one.

Conclusion: `captureOK`. Guide to the proof:

* Guide: the incoming host continuation across the lens time
  (bend with no turn), compared with the ruler (wall/guide) itself.
  A quadratic kick for its affine velocity, with precision down
  through extremely small turn fractions, including the tapered edge.
* Sight: fixed screen readout adapted to the ruling foliation,
  with derivative approximating the ideal incoming screen rows.
* Launch: reach a final, power-short interval with a transverse
  offset. Here we use capture's lower angle threshold and the
  input's nonconjugacy.
* Visits: height-sensitive bootstrap. Near encounters, the ruler
  separates swiftly in screen. Thus all visits are confined to a
  tiny interval.
* Hold: test momentum against a field tangent to U levels; integrate
  using sparsity of visits and force decay outside them. Bootstrap
  closes without reparametrizing the approximate ray.
* Here: interface to approximate rays on the installed solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped EvRW

set_option autoImplicit false

-- begin internal

noncomputable section
namespace Lens.Lab.Catch
open scoped Dominance VDom

open scoped Accelerate
open Ep Gauge Scan

/-- Normalize the frequency (constant factor) and translate time
by a period. -/
lemma approximate {g : Field} {s t ε d h : ℝ} {z : ℝ → Pose}
    (p : Function.Periodic g (X.cons d 0))
    (a : Approx g ε s t z) (c : 0 < h)
    {v} (m : v ∈ Set.Icc (s - d) (t - d)) :
    let y := fun u => Ray.dil h (z (u + d))
    let e := deriv y v - Ray.rhs g 0 v (y v)
    DifferentiableAt ℝ y v ∧ ‖e.1‖ ≤ ε ∧ ‖e.2‖ ≤ ε * Ray.freq (y v) := by
  have j : v + d ∈ Set.Icc s t := ⟨sub_le_iff_le_add.mp m.1, le_sub_iff_add_le.mp m.2⟩
  intro y
  have f : HasDerivAt (fun u => z (u + d)) (deriv z (v + d)) v :=
    (a.diff _ j).hasDerivAt.comp_add_const _ _
  have e : HasDerivAt y (Ray.dil h (deriv z (v + d))) v :=
    (Ray.dilL h).hasFDerivAt.comp_hasDerivAt v f
  dsimp only
  rw [e.deriv]
  unfold y
  rw [Ray.rhs_dil _ c, ← Ray.rhs_periodic p v, Ray.freq_dil c.le]
  refine ⟨e.differentiableAt, a.base _ j, ?_⟩
  rw [Prod.snd_sub, Ray.dil, Ray.dil, ← smul_sub, norm_smul, Real.norm_of_nonneg c.le]
  rw [mul_left_comm ε h]
  exact mul_le_mul_of_nonneg_left (a.momentum _ j) c.le

def direction (y : Pose) := (Ray.dir y).2

lemma direction_near {x y : ℋ Pose} (q : SoundPose y) (d : tiny (x - y)) :
    tiny (direction x - direction y) := by
  have m : x - y ≲ ‖x - y‖ := Dom.self_norm
  have lo : (1 : ℋ ℝ) ≲ Ray.freq y := by dominance only [q.mag]
  have e : direction x - direction y ≲ ‖x - y‖ := m.snd.bearing_right lo
  dominance only [e, d]

lemma capture [Epoch] [Ladder] [Lab] [Ready] [Armed] (priceThin : priceH = 0.98)
    {s t ε d : ℋ ℝ} {z : ℋ (ℝ → Pose)}
    (p : Ev (Function.Periodic realG (X.cons d 0)))
    (a : Ev (Approx realG ε s t z)) (small : H.Bd (-10) ε)
    (init : H.Bd (-0.99) (s - (design.start + d)))
    (place : H.Bd (-0.99) ((z s).1 - design.z.1))
    (last : tiny (t - (design.t + d)))
    (n : tiny (direction (z s) - direction design.z))
    (l : H.Lo (-0.882) (direction (z s) - direction design.z)) :
    tiny (direction (z t) - direction (design.before model)) := by
  let h : ℋ ℝ := Ray.freq design.z / Ray.freq (z s)
  let : Chase := ⟨s - d, t - d, fun u => Ray.dil h (z (u + d))⟩
  have f : Ev (0 < Ray.freq design.z) := pose0_sound.ne.mono fun g => Ray.freq_pos.mpr g
  have pos : Ev (0 < Ray.freq (z s)) :=
    a.mono fun b => b.freq s ⟨le_rfl, b.le⟩
  have c : Ev (0 < h) := by evt [f, pos] with d e; exact div_pos d e
  have eq : Ev (Chase.z start = Ray.dil h (z s)) := by
    evt []
    change Ray.dil h (z ((s - d) + d)) = _
    rw [sub_add_cancel]
  have angle : Ev (b = ‖Ray.freq design.z • (direction (z s) - direction design.z)‖) := by
    evt [eq, (f.mono fun d => d.ne')] with e k
    rw [b, err, e]
    simp [direction, h, div_eq_mul_inv, Ray.dir, Ray.dil, smul_sub, smul_smul, mul_inv_cancel₀ k]
  have ap (v : ℋ ℝ) (m : On v) :
      Ev (DifferentiableAt ℝ Chase.z v ∧
          ‖(dz v - Ray.rhs realG 0 v (Chase.z v)).1‖ ≤ ε ∧
          ‖(dz v - Ray.rhs realG 0 v (Chase.z v)).2‖ ≤ ε * Ray.freq (Chase.z v)) := by
    unfold On at m; evt [p, a, c, m]
    exact approximate p a c m
  have : Fair := by
    constructor
    · change s - d - design.start ≲ hue
      refine ((show s - (design.start + d) ≲ hue by pay [init])).congr ?_
      evt []; ring
    · evrw [eq]; change (z s).1 - design.z.1 ≲ hue
      pay [place]
    · evt [eq, c, pos]
      have e : Ray.freq (Chase.z start) = Ray.freq design.z := by
        rw [eq, Ray.freq_dil c.le]
        exact div_mul_cancel₀ _ pos.ne'
      rw [← len_sq_dot, ← len_sq_dot]
      exact congrArg (· ^ 2) e
    · dominance only [angle, n, pose0_sound.mag]
    · pay [priceThin, l, angle, pose0_sound.mag]
    · change tiny (t - d - design.t); vdom [last]
    · evt [a]; exact sub_le_sub a.le le_rfl
    · exact fun m => (ap _ m).mono fun d => d.1
    · intro v m k
      have err : ε ≲ ℓ ^ 9 := by pay [small]
      have g := (ap v m).mono fun d => d.2.1
      have j := (ap v m).mono fun d => d.2.2
      exact Dom.prodMk (err.mono_left (g.mono fun d => d.trans (le_abs_self _)))
        (((err.mul (show Ray.freq (Chase.z v) ≲ 1 by dominance only [k.sound.mag])).trans
          (by dominance)).mono_left (j.mono fun d => d.trans (le_abs_self _)))
  have e : Ev (direction (Chase.z finish) = direction (z t)) := by
    evt [c]
    change (Ray.dir (Ray.dil h (z (t - d + d)))).2 = _
    rw [sub_add_cancel, Ray.dir_dil c]; rfl
  evrw [← e]; exact direction_near before_sound miss

end Lens.Lab.Catch
end

-- end internal

public section
noncomputable section

namespace Ep

open Scan

class CaptureOK [Epoch] : Prop where
  capture {p : ℋ Port} {l : ℋ Leg} {i : ℋ ℤ} {s t ε : ℋ ℝ} {z : ℋ (ℝ → Ray.Phase 3)} :
    Ev (board.IsWire p) → Ev (¬ board.thick p) →
    Ev (l = (txWire tuned.1 p).leg 0) →
    Ev (Approx (ER.tensor g0) ε s t z) → H.Bd (-10) ε →
    H.Bd (-0.99) (s - (l.start + mark i)) →
    H.Bd (-0.99) ((z s).1 - l.z.1) →
    (¬ K.Lo 0 (t - (l.t + mark i))) →
    (¬ K.Lo 0 (Node.dir (s, z s) - Node.dir (l.start, l.z))) →
    H.Lo (-0.882) (Node.dir (s, z s) - Node.dir (l.start, l.z)) →
    ¬ K.Lo 0 (Node.dir (t, z t) - Node.dir (l.t, l.before stationI))

open Lens in -- internal
theorem captureOK : Usually CaptureOK := /-impl-/ by
  refine Viewing.usually.mono ?_
  intro _ _
  constructor
  intro p l i s t ε z w thin hit
  evrw [hit]
  intro a small init place last n lo
  have stride := (TxTrials.trial (Test.norm (.all tuned_norm)) w).stride
  have b : Slot p 0 := Slot.mk w (stride.ok.mono fun g => g.pos)
  let := atlas p 0
  have : Lab.Ready := b.ready
  have : Lab.Armed := b.armed
  refine Lab.Catch.capture (s := s) (t := t) (d := mark i) (ε := ε) (z := z)
    ?_ ?_ a small init place last n lo
  · change gaugeH p = _
    exact ite_eq_right (Ev.not_iff.mp thin)
  · evt [Viewing.low.periodic] with f
    exact fun x => congrArg ER.unpack (Cyl.Periodic.int_mul f i x)

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
