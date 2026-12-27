module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Dilate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit

/-!
# Feasibility at exponential precision

Consider a varying system f of equations and an observation map o.
Form the body of feasible outputs
`P_n = {o x | x ∈ ball 1 ∧ f x ∈ ball exp(-n)}`
and thicken to `P_n + ball exp(-n)`.

For fixed finite output space, we compute the subobject defined by
solvability at exponential precision: its carrier is exactly the star
of the thickened body. This is clear if we take a union over slackened
radii; to see that no slack is needed we pay for dilation using the
body capacity-scale bound.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

open SharedCat

variable {i : Index}
variable {X Y W : ℕ → Ban 𝕜 P}

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

theorem h_carrier (S T : Subobject (asObj i W)) :
    h (carrier S).part (carrier T).part = h S.part T.part := by
  simp only [carrier, ofGrade, part_pull, part_push, h_preimage_of_epi, h_image_of_mono]

variable [P.Saturated]
variable {Z : Ban 𝕜 P}

private theorem bound {A : Z.obj.Part} (d : Z.IsDisk A)
    (g : ∃ t > 0, Z.ball t ≤ A) (x : ℝ) :
    h (Z.dilate (Real.exp x) A) A ≤ Z.rank * ENNReal.ofReal (1 + max x 0) := by
  obtain ⟨t, ht, ht'⟩ := g
  conv_lhs => rhs; rw [← Z.dilate_one A]
  refine (Z.h_body_upper (fun r => Z.dilate r A) ?_ (fun r hr s hs => d.convex hr.le hs.le)
    (fun r _ => (d.dilate r).neg.le) ?_ (Real.exp_pos x) zero_lt_one).trans ?_
  · intro s hs
    refine ⟨s * t, mul_pos hs ht, ?_⟩
    rw [← Z.dilate_ball hs.le]
    exact Z.dilate_mono _ ht'
  · intro a _ r _
    rw [Z.dilate_mul]
    exact le_rfl
  · rw [div_one]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    calc
      _ ≤ Real.exp (max x 0) + Real.exp (max x 0) :=
        add_le_add (Real.one_le_exp_iff.mpr (le_max_right ..))
          (Real.exp_le_exp.mpr (le_max_left ..))
      _ ≤ _ := by rw [← two_mul]; gcongr; simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)

/-- At moderate extra dilation a family of bodies can still be represented
literally after passing to the star site. -/
theorem star_dilate_le (hz : Z.Finite) (A : ℕ → Z.obj.Part) (d : ∀ n, Z.IsDisk (A n))
    (g : ∀ n, ∃ t > 0, Z.ball t ≤ A n) {s} (hs : SublinearAt i s) :
    Part.star i.U weight (fun n => Z.dilate (Real.exp (s n)) (A n)) ≤
      Part.star i.U weight A := by
  rw [← h_eq_zero, h_star, ← nonpos_iff_eq_zero]
  have l := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
    ((SublinearAt.const 1).add (hs.max (SublinearAt.const 0)))) (Or.inr hz.rank_ne_top)
  rw [ENNReal.ofReal_zero, mul_zero] at l
  apply le_of_tendsto_of_tendsto (i.tendsto _) l
  filter_upwards [i.free (eventually_gt_atTop 0)] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (bound (d n) (g n) _) _

theorem zone_eq_orb (i : Index) (hz : Z.Finite) (r : ℝ) :
    (zone i (fun _ => Z) r).part = orb i (fun _ => Z) r := by
  refine le_antisymm ?_ (orb_le_zone ..)
  rw [zone_part]
  refine iSup_le fun s => le_trans ?_ (star_dilate_le hz _
    (fun n => Z.isDisk_ball _) (fun n => ⟨_, Real.exp_pos _, le_rfl⟩) s.property)
  refine Part.star_mono fun n => ?_
  rw [Z.dilate_ball (Real.exp_pos _).le, ← Real.exp_add, add_comm]

variable {f : ∀ n, X n ⟶ Y n} {o : ∀ n, X n ⟶ Z}

private theorem carrier_eq (hf : IsGood f) (ho : IsGood o) :
    (carrier ((kernelSubobject (asMap i hf)).push (asMap i ho))).part =
      ⨆ u : Slack i, ⨆ s : Slack i, ⨆ t : Slack i,
        Part.star i.U weight (fun n =>
          Z.ball (Real.exp (-(n:ℝ) + u.val n)) +
          ((X n).ball (Real.exp (s.val n)) ⊓
            ((Y n).ball (Real.exp (-(n:ℝ)+t.val n))).preimage (f n).hom).image (o n).hom) := by
  rw [carrier_push, carrier_kernel, part_sup, part_push, part_inf, part_pull,
    zone_part _ X, zone_part _ Y, Part.preimage_iSup, iSup_inf_eq, Part.image_iSup,
    zone_part, Part.iSup_add]
  simp only [Part.add_iSup, Part.star_add, inf_iSup_eq, Part.image_iSup, Part.star_image,
    Part.star_inf, Part.star_preimage, neg_mul, one_mul, zero_mul, zero_add, starHom]

/-- Padded feasible-body comparison without radius slack. -/
theorem carrier_feasible (hf : IsGood f) (ho : IsGood o) (hz : Z.Finite) :
    (carrier ((kernelSubobject (asMap i hf)).push (asMap i ho))).part =
      Part.star i.U weight (fun n =>
        feasible (o n) (f n) (Real.exp (-(n:ℝ))) + Z.ball (Real.exp (-(n:ℝ)))) := by
  rw [carrier_eq]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun s => iSup_le fun t => le_trans ?_
      (star_dilate_le hz _ (fun n => ((((X n).isDisk_ball _).inf
        (((Y n).isDisk_ball _).preimage (f n))).image (o n)).add (Z.isDisk_ball _))
        (fun n => ⟨_, Real.exp_pos _, Part.le_add_r _ _⟩)
        (u.property.max (s.property.max t.property)))
    refine Part.star_mono fun n => ?_
    rw [Ban.dilate_add, Ban.dilate_image, Ban.dilate_inf,
      Ban.dilate_preimage _ _ (Real.exp_pos _).ne']
    rw [add_comm]
    simp only [Ban.dilate_ball _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
    refine add_le_add (Part.image_mono _ (inf_le_inf ((X n).gauge.ball_mono ?_)
      (Part.preimage_mono _ ((Y n).gauge.ball_mono ?_)))) (Z.gauge.ball_mono ?_)
    all_goals simp [Real.exp_le_exp, add_comm _ (-(n:ℝ))]
  · let z : Slack i := ⟨_, SublinearAt.const 0⟩
    refine le_iSup_of_le z (le_iSup_of_le z (le_iSup_of_le z ?_))
    simp [feasible, z, add_comm]

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
