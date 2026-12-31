module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bearing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Governor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Sandwich
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rim.Compact
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Clearance

/-!
# Timing the half turn

Gear against the seam meter, at both drive regimes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Amp Scale _root_.Filter Studio

open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  (I : Batch) {J : Type} [Fintype J]
  (r : Echo.Radar K J)
  (x y : ℕ)

lemma gear_compact (l : Label K) (k : ℕ) :
    T.target.Compact (d.Gear dye B.bass T r x y l k) :=
  Rim.compact_mesh _ _ _ _ _ _ (Rim.sound B.bass T) _ _ _

variable (l : ℕ → Label K) (k : ℕ → ℕ)

abbrev beatSignal (n : ℕ) := d.signal r x y (l n) (k n)

abbrev Touch (w : HZ) (u : d.Rack B T U I J x k)
    (v : d.Rack B T U I J y (following l k)) : Prop :=
  Signal.HalfTurn B T U I (d.beatSignal r x y l k) r w (charge k w) u v

variable {d B T U I r x y l k}
  {u : d.Rack B T U I J x k} {v : d.Rack B T U I J y (following l k)}

lemma Engaged.touch {z : HZ}
    (e : d.Engaged B T U I r x y l k (U.hz _ z u) (U.hz _ z v))
    (hz : Den z) (hi : High k)
    (valid : d.Valid) (ground : ∀ m [NeZero m], Mesh.Ground B T m) :
    d.Touch B T U I r x y l k (overdrive k * z) u v := by
  have hc : (1:ℝ) ≤ (B.C:ℝ)^5 := one_le_pow₀ (by exact_mod_cast one_le_two.trans B.two_le)
  refine Signal.start (a := fun n => Gait.gain (freq k n)) (z := z) ?_
    (room_nn l k) (room_high l hi hz)
    ?_ (bill_high l hi hz _ hc) hi.modulus ?_
  · rw [cast_gain]
    exact (congrArg (· * z) hi.overdrive_mul.symm).trans (mul_right_comm ..)
  · exact .of_forall fun n => one_le_mul_of_one_le_of_one_le hc (billed l k n)
  filter_upwards [e] with ω h i
  exact Mesh.upper (ground _) (valid.roomy ..) _ _ (billed l k _) (h i)

lemma Touch.engaged
    (h : d.Touch B T U I r x y l k (overdrive k) u v)
    (hw : Den (overdrive k)) (lo : Probe k)
    (valid : d.Valid) (ground : ∀ m [NeZero m], Mesh.Ground B T m) :
    d.Engaged B T U I r x y l k u v := by
  have hc : (1:ℝ) ≤ (B.C:ℝ)^3 := one_le_pow₀ (by exact_mod_cast one_le_two.trans B.two_le)
  have low := billed_probe l lo hw _ hc
  have t := Signal.finish ((cast_gain (freq k)).trans lo.overdrive_mul.symm)
    (room_nn l k) (room_probe l lo) low (bill_probe l lo _ hc) (charge_one k hw) lo.headroom h
  filter_upwards [U.eventually low, t] with ω paid ok i
  exact Mesh.lower (ground _) (valid.roomy ..) _ _ paid
    (mul_div_cancel₀ _ (zero_lt_one.trans_le hc).ne').le (ok i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
