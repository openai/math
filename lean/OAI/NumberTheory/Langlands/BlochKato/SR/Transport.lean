module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Vial
public import OAI.NumberTheory.Langlands.BlochKato.SR.Beat
import OAI.NumberTheory.Langlands.BlochKato.SR.Stride
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Warmth and meters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

theorem single_lon (G : Geo finiteKit) {r : ℝ} (hr : 0 ≤ r)
    {A B : ALab finiteKit} (f : A →+ B) (hf : Function.Surjective f) :
    lon ((Tone.single (A := A.lab) f r).state G) = r * G.rate B.lab := by
  obtain ⟨C,p,rfl⟩ := exists_quotient_flag f hf
  have h := Tone.Chime.full (Y := B) hr
  have : Tone.single (A := A.lab) p.p.addHom r =
      Tone.pull p.coord ((Tone.full B.lab r).product 0) := by
    rw [product_eq_proj h.good h.nonneg]
    funext x y; simp only [Tone.pull,ALab.Flag.coord_fst]; rfl
  rw [this,Tone.state_pull _ _ (h.good.product Tone.good_zero),
    Tone.state_product _ h.good Tone.good_zero, Tone.state_zero,Tone.state_full,
    lon_push,lon_tens,lon_zero,add_zero,lon_anchor]


namespace Screen.Running
variable (h : T.Running)

theorem rule_warm (i : T.I) (o r t) : warm (T.rule i o r) t = T.rule i o (r-t) := by
  rw [rule,rule,warm_warm]; ring_nf

include h

theorem rule_dist (i : T.I) (o r s) :
    dist (T.rule i o r) (T.rule i o s) = |r-s| := by
  rw [rule,rule, dist_warm_warm_self,show (T.E i).X.rate (T.tile i).lab = 1
      from h.rate_block i, Real.sqrt_one, mul_one, neg_sub_neg,
    abs_sub_comm]

end Screen.Running


namespace Venue.Good
variable {A : Venue T} (h : A.Good) (o : Bool) (v : T.Vial i X)
include h

theorem dose (l) :
    Piping (T.E i).X _ (A.dose v l) (A.s.d^2) := by
  rw [← mul_one (A.s.d^2), ← h.toRunning.rate_block i]
  exact Piping.single _ A.s.dpos.le _ (v.onto l)

theorem speed :
    BoundSpeed (A.axis o i (A.dose v)) A.s.d :=
  h.axis_speed o (fun l => (h.dose v l).good) (fun l =>
    le_of_sq_le_sq (h.dose v l).norm.le A.s.dpos.le)

theorem probe_lip (x y z w) :
    |A.probe o v x z - A.probe o v y w| ≤ dist (x ⊗ₑ z) (y ⊗ₑ w) := by
  rw [probe,probe, ← sub_div, abs_div, abs_of_pos A.s.dpos, div_le_iff₀' A.s.dpos]
  exact h.speed o v ..

theorem probe_z (x z w) :
    |A.probe o v x z - A.probe o v x w| ≤ dist z w :=
  (h.probe_lip o v x x z w).trans_eq (dist_tens_tens_left ..)

theorem gauge_sq (x y r s) :
    (A.gauge o v x r - A.gauge o v y s)^2 ≤ dist x y ^ 2 + (r-s)^2 := by
  rw [gauge,gauge, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h.probe_lip ..) 2).trans_eq ?_
  rw [dist_tens_sq,h.toRunning.rule_dist,sq_abs]


theorem gauge_warm (x r t) :
    A.gauge o v (warm x t) r = A.gauge o v x (r+t) + t := by
  have : IsCone (T.view o i).X := (h.sound o i).cone
  have hl (l) : lon ((A.dose v l).state (T.view o i).X) = A.s.d := by
    simpa only [h.toRunning.rate_block, mul_one] using!
      single_lon (T.E i).X A.s.dpos.le _ (v.onto l)
  have he := (h.axis o i false A.p h.good).1
  have hw := Screen.Running.rule_warm i o (r+t) t
  rw [add_sub_cancel_right] at hw
  rw [gauge,gauge,probe,probe, ← hw, ← warm_tens]
  unfold axis
  simp only [he.J_warm,hl]
  rw [integral_add (h.int_axis o (fun l => (h.dose v l).good) _) (integrable_const _),
    integral_const, phaseMeasure_real_univ, ← h.prime, smul_eq_mul]
  field_simp [A.s.dpos.ne', A.s.p_pos.ne']

variable (v : ℕ → T.Vial i X)

theorem hum_speed (r) : BoundSpeed (fun x => A.hum o v x r) A.s.force :=
  BoundSpeed.sum (fun j x y => by
    rw [← mul_sub, abs_mul, abs_of_pos (stakeW.pos A.s.cpos j)]
    exact mul_le_mul_of_nonneg_left
      ((h.probe_lip ..).trans_eq (dist_tens_tens_right ..))
      (stakeW.pos A.s.cpos j).le)

end Venue.Good
end OAI.NumberTheory.Langlands.BlochKato.SR
