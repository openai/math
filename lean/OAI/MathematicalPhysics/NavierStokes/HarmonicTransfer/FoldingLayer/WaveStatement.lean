module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DynamicsStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PolarDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Route
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums

/-!
# Playing the folds, with axial transport

Paper II A5 and A18. Input: geometry of a folding route in torus coordinates.
Output: a prescribed wave of degree two executing all the geometry, already
scheduled symmetrically for the layer dynamics. It comes with ambient
coordinate controls for stability (also outside the layer), and moves the
pocket between the side point and the origin while respecting a separating
cone.
-/

open OAI.Analysis AsymptoticField.Hyperfinite
open AsymptoticField.SeparatedParameters
open scoped AsymptoticField.StandardScale NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer

open AsymptoticField Set Metric MovingLoop

section
variable [Scale]

/-! ## Uniform timing -/

open Hyper
open Timeline (Grid)
variable [p : Params]

/-- Hyperinteger length identified with the number of folding steps. -/
structure Tempo (r : Route) where
  n : Hyper ℕ
  poly : n.Poly
  pos : 0 < n
  count : n.colNat = r.N
  short : ‖n.colNat‖ = 1
  room : Slot.tiny ≤ maxClock

namespace Tempo
variable {r : Route} (c : Tempo r) {i : Hyper ℕ}

def g : Timeline.Grid := ⟨c.n, c.poly, c.pos, Slot.flip,
    ChargingGeometry.entry, sub_lt_self _ (cpowN_pos _)⟩

def line := c.g.line

def node (j : Hyper ℕ) := c.g.n.colNat - j.colNat

def leg (j) := c.node (j + 1)

lemma node_mem (hi : i ≤ c.line.n) : c.node i ∈ r.nodes := by
  have h := c.g.poly
  have b := h.mono hi
  exact ⟨sub_mem h.colNat_mem b.colNat_mem, sub_nonneg.mpr (h.colNat_mono hi),
    (sub_le_self _ b.colNat_nonneg).trans c.count.le⟩

lemma leg_next (hi : i < c.line.n) : c.leg i + 1 = c.node i := by
  rw [leg, node, node, (c.g.poly.mono hi.le).colNat_succ]
  abel

lemma leg_mem (hi : i < c.line.n) : c.leg i ∈ r.steps := by
  have h := c.node_mem (hsucc_le hi)
  refine ⟨h.1, h.2.1, le_sub_iff_add_le.mpr ?_⟩
  rw [c.leg_next hi]
  exact (c.node_mem hi.le).2.2

lemma leg_succ (hi : i + 1 < c.line.n) : c.leg (i + 1) + 1 = c.leg i := c.leg_next hi

lemma leg_zero : c.leg 0 = r.N - 1 := by simp [leg, node, g, c.count]

lemma leg_end (hi : i + 1 = c.line.n) : c.leg i = 0 := by
  rw [leg, node, show i + 1 = c.g.n from hi, sub_self]

lemma leg_ne (hi : i + 1 < c.line.n) : c.leg i ≠ 0 :=
  (sub_pos.mpr (c.g.poly.colNat_strictMono hi)).ne'

lemma ni_node : NearlyInternalOn c.node (Iic c.line.n) :=
  (NearlyInternalOn.const _).sub
    (NearlyInternalOn.colNat NearlyInternalOn.id fun _ hi => c.g.poly.mono hi)

lemma leg_ni : NearlyInternalOn c.leg (Iio c.line.n) :=
  c.ni_node.comp (NearlyInternalOn.hgmap₂ (hf := NearlyInternalOn.id) (· + ·) (.const 1))
    (fun _ hi => hsucc_le hi)

lemma leg_last : c.leg (c.line.n - 1) = 0 := c.leg_end c.line.last_add

def clock := -c.g.dur

def u (j : Hyper ℕ) (s : 𝓡) := (s - c.line.t (j + 1)) / c.clock

abbrev stage (j : Hyper ℕ) := thicken Slot.tiny (c.line.seg j)

lemma duration (hi : i < c.line.n) : c.line.dur i = -c.clock :=
  (c.g.duration hi).trans (neg_neg _).symm

lemma clock_neg : c.clock < 0 := neg_neg_of_pos c.g.dur_pos

lemma clock_norm : ‖c.clock‖ = maxClock := by
  change ‖ - ((ChargingGeometry.entry - Slot.flip) / c.n.colNat)‖ = _
  rw [Slot.flip, sub_sub_cancel, norm_neg, norm_div, c.short, div_one]
  exact norm_cpowN _

lemma start : c.line.start = Slot.flip := c.g.start
lemma stop : c.line.stop = ChargingGeometry.entry := c.g.stop

lemma u_left (hi : i < c.line.n) : c.u i (c.line.t i) = 1 := by
  rw [u, ← neg_sub (c.line.t (i + 1)), ← Timeline.dur, c.duration hi, neg_neg,
    div_self c.clock_neg.ne]

lemma u_right (i) : c.u i (c.line.t (i + 1)) = 0 := by simp [u]

lemma diff (i t s) : c.u i t - c.u i s = (t - s) / c.clock := by
  rw [u, u, ← sub_div, sub_sub_sub_cancel_right]

lemma anti (i) : Antitone (c.u i) := by
  intro t s h
  rw [← sub_nonneg, c.diff]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr h) c.clock_neg.le

lemma ni_u : NearlyInternalOn (Function.uncurry c.u) (Iio c.line.n ×ˢ univ) :=
  (NearlyInternalOn.id.snd.sub
    (c.line.ni.comp (NearlyInternalOn.hgmap₂ (hf := NearlyInternalOn.id.fst) (· + ·) (.const 1))
    (fun _ hp => hsucc_le hp.1))).div (.const _) (fun _ _ => c.clock_neg.ne)

lemma affine (i t) : c.u i t = c.u i 0 + c.clock⁻¹ * t := by
  rw [← sub_eq_iff_eq_add', c.diff, sub_zero, div_eq_inv_mul]

lemma fits : c.line.Fits Slot.tiny :=
  ⟨Real.exp_pos _, fun _ hi => by rw [c.duration hi, norm_neg, c.clock_norm]; exact c.room⟩

lemma u_mem (hi : i < c.line.n) : MapsTo (c.u i) (c.stage i) times := by
  rintro t ⟨s, hs, h⟩
  have l : 0 ≤ c.u i s := (c.u_right i).symm.trans_le (c.anti i hs.2)
  have r : c.u i s ≤ 1 := (c.anti i hs.1).trans (c.u_left hi).le
  change ‖c.u i t‖ ≤ 1
  have d : ‖c.u i t - c.u i s‖ ≤ 1 := by
    rw [c.diff, norm_div, c.clock_norm]
    exact (div_le_one (Real.exp_pos _)).mpr (h.le.trans c.room)
  rw [← sub_add_cancel (c.u i t) (c.u i s)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le d ((AsymptoticField.norm_mono l r).trans norm_one.le))

end Tempo

/-! ## Scheduled motion -/

/-- A slot-time wave equipped with its score in the backwards time
of the folding dynamics. Each segment is assigned to a step (`leg`).
The coordinate maps `q` go to the right endpoint of the segment.
`cart` carries the side pocket all the way back next to the origin. -/
structure Puppet (r : Route) extends Tempo r where
  pulse : Program.Wave 2
  act : 𝓡 → Gesture
  q : Hyper ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3
  weight : Hyper ℕ → 𝓡
  cart : 𝓡 → AsymptoticVector3 → AsymptoticVector3

namespace Puppet

variable {r : Route} (P : Puppet r)

def vel (t : 𝓡) (x : AsymptoticVector3) :
    AsymptoticVector3 := Harmonic.SolidHarmonic.VJet.ceval (P.pulse t) x

/-- The actual program and scheduler. -/
structure Performs : Prop where
  active : TwoRegionControl.Active Slot.flip ChargingGeometry.entry P.pulse (TwoRegionControl.e 175)
  drive : Drive r P.act P.clock
  match_act {i} (hi : i < P.line.n) {t} (ht : t ∈ P.stage i) :
    (P.act (P.leg i)).cmd (P.u i t) = P.clock • P.vel t

structure Good [Score] [Session] : Prop extends P.Performs where
  portage : Return.Portage Slot.flip ChargingGeometry.entry P.vel P.cart
  arrive : ∀ x, ‖x‖ < 1 → P.cart ChargingGeometry.entry x = x
  far {i} (hi : i < P.line.n) {t} (ht : t ∈ P.stage i)
    {x y} (hx : ‖x‖ < 1) (hy : ‖y - P.cart t x‖ < 1) :
      (P.act (P.leg i)).Far r (P.leg i) (P.u i t) y
  cone {x y} (hx : ‖x‖ ≤ scalePowerNorm (p.S 232))
    (hy : ‖y - P.q (P.line.n - 1) (P.line.t (P.line.n - 1)) x‖ < 1) :
    ‖y‖ ≤ scalePowerNorm (p.S 232) ∧
      (y 2 ≤ 0 ∨ (y 2) ^ 2 ≤ (Session.high ^ 2 + area y / Session.cone) / 102)
  route : HyperfiniteJoining.Route P.line P.vel P.q P.weight ‖TwoRegionControl.rSide‖
    (TwoRegionControl.e 200)

end Puppet
end
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
