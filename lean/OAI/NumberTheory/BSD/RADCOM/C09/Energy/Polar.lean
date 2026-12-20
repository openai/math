module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Twirl

/-!
# Polarized correlation estimate

Ramps give the twirled savings between packets through second
order with an error controlled by the two δ's. Only the one-sided
bound needed for the energy proof.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

lemma Coarse.rect_bound {f : ℝ → ℝ} (hf : Coarse f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v : Wave,
      |rect w v f| ≤ C * (Real.sqrt w.L * Real.sqrt v.L) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨4*C, by positivity, fun w v => ?_⟩
  have h1 (d : ℝ) (u : Wave) (x y : ℝ) (he : x-y = u.L) (hd : u.L ≤ d) :
      |f x - f y| ≤ C * (2 * d) := by
    apply (h x y).trans
    rw [he, abs_of_pos u.L_pos]
    gcongr
    linarith [u.one_lt_L]
  rcases le_total v.L w.L with hv|hw
  · have hd : v.L ≤ Real.sqrt w.L * Real.sqrt v.L :=
      (Real.mul_self_sqrt v.L_pos.le).symm.le.trans (by gcongr)
    have h2 (x : ℝ) := abs_le.mp
      (h1 _ v (x-v.left) (x-v.right) (by unfold Wave.L; ring) hd)
    rw [rect, abs_le]
    constructor <;> linarith only [h2 w.left, h2 w.right]
  · have hd : w.L ≤ Real.sqrt w.L * Real.sqrt v.L :=
      (Real.mul_self_sqrt w.L_pos.le).symm.le.trans (by gcongr)
    have h2 (x : ℝ) := abs_le.mp
      (h1 _ w (w.right-x) (w.left-x) (by unfold Wave.L; ring) hd)
    rw [rect, abs_le]
    constructor <;> linarith only [h2 v.left, h2 v.right]

lemma rect_poly (w v : Wave) (a : ℝ) :
    rect w v (fun x => a * x^2 / 2) = a * (w.L * v.L) := by
  rw [rect, Wave.L, Wave.L]
  ring

lemma rect_exp (w v : Wave) :
    (w.mass * v.comass + v.mass * w.comass) * (w.L * v.L) =
      w.b * v.b * rect w v (fun x => 4 * (Real.exp (x/2) + Real.exp (-x/2))) := by
  rw [w.comass_eq, v.comass_eq, Wave.mass, Wave.mass, rect]
  simp only [neg_sub]
  simp only [sub_eq_add_neg, add_div, Real.exp_add]
  field_simp [w.L_pos.ne', v.L_pos.ne']
  ring

lemma inner_waves (w v : Wave) :
    |2 * ⟪w.q, v.q⟫| ≤ w.b * v.b := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by linarith [w.amp, w.b_nonneg]) (by linarith [v.amp, v.b_nonneg])
    (norm_nonneg _) w.b_nonneg


lemma δ_mul (w : Wave) : w.δ * w.L = w.b * Real.sqrt w.L := by
  rw [Wave.δ, div_mul_eq_mul_div,
    div_eq_iff (Real.sqrt_pos.mpr w.L_pos).ne',
    mul_assoc, Real.mul_self_sqrt w.L_pos.le]

/-- Difference of polarizations of quadratic energy main term and collision potential.
This involves no h-cost, and is bi-additive in packets. -/
def defect (R : Rotation B G) (T : Finset B.good) (a : ℕ) (p q : Packet) : ℝ :=
  (p.mass * q.comass + q.mass * p.comass) - 2 * ⟪p.q, q.q⟫ * a -
    (saved R T (p.profile G) (q.profile G) + saved R T (q.profile G) (p.profile G))

section
variable (R : Rotation B G) (T : Finset B.good) (a : ℕ) (p p' q : Packet)

@[simp] lemma defect_zero : defect R T a 0 q = 0 := by simp [defect]

lemma defect_symm : defect R T a p q = defect R T a q p := by
  unfold defect; rw [real_inner_comm]; ring

lemma defect_add : defect R T a (p+p') q = defect R T a p q + defect R T a p' q := by
  simp [defect, inner_add_left, saved_add_left, saved_add_right]; ring

end

variable {tr : Nat.Primes → ℤ} {R : Rotation B G} {a : ℕ}

lemma defect_wave (hG : G.Full) (hR : R.Trace tr) (w v : Wave) :
    ∀ᶠ T : Finset B.good in atTop,
      defect R T a w.packet v.packet * (w.L * v.L) =
        -(w.b * v.b * rect w v (fun x =>
          ramps B.good (fun _ _ => 1) x - 4 * (Real.exp (x/2) + Real.exp (-x/2))) +
          2 * ⟪w.q, v.q⟫ * rect w v (fun x =>
            ramps B.good (pairTrace tr) x + a * x^2 / 2)) := by
  filter_upwards [saved_wave w v hG hR] with T h
  simp only [defect, Packet.mass_packet, Packet.comass_packet, Packet.q_packet,
    Packet.profile_packet]
  rw [sub_mul, sub_mul, h, rect_exp, rect_sub, rect_add, rect_poly]
  ring

lemma defect_bound_wave (hr : RampLaw tr a) (hG : G.Full) (hR : R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w v : Wave, ∀ᶠ T : Finset B.good in atTop,
      |defect R T a w.packet v.packet| ≤ C * (w.δ * v.δ) := by
  obtain ⟨C,hC,h1⟩ := (hr.scalar _ B.cofinite).rect_bound
  obtain ⟨D,hD,h2⟩ := (hr.elliptic _ B.cofinite).rect_bound
  refine ⟨C+D, add_nonneg hC hD, fun w v => ?_⟩
  filter_upwards [defect_wave (a := a) hG hR w v] with T h
  have hL := mul_pos w.L_pos v.L_pos
  apply le_of_mul_le_mul_right _ hL
  nth_rw 1 [← abs_of_pos hL]
  rw [← abs_mul, h, abs_neg, mul_assoc (C+D), mul_mul_mul_comm w.δ,
    δ_mul, δ_mul]
  have hb := mul_nonneg w.b_nonneg v.b_nonneg
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hb, abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h1 w v) hb)
    (mul_le_mul (inner_waves w v) (h2 w v) (abs_nonneg _) hb)).trans_eq (by ring)

/-- Polarized packet correlation bound, using arbitrary sufficiently inclusive finite sums. -/
theorem defect_bound (hr : RampLaw tr a) (hG : G.Full) (hR : R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : Packet, ∀ᶠ T : Finset B.good in atTop,
      |defect R T a p q| ≤ C * (p.δ * q.δ) := by
  obtain ⟨C,hC,h⟩ := defect_bound_wave hr hG hR
  let P (p q : Packet) := ∀ᶠ T : Finset B.good in atTop,
    |defect R T a p q| ≤ C * (p.δ * q.δ)
  have extend (p q : Packet) (hp : ∀ w : Wave, P w.packet q) : P p q := by
    induction p with
    | zero => simp [P]
    | wave w => exact hp w
    | add x y hx hy =>
      filter_upwards [hx, hy] with T h1 h2
      rw [defect_add, Packet.δ_add, add_mul, mul_add]
      exact (abs_add_le ..).trans (add_le_add h1 h2)
  refine ⟨C,hC, fun p q => extend p q fun w => ?_⟩
  have h' := extend q w.packet fun v => by simpa [P] using h v w
  simpa only [P, defect_symm _ _ _ q w.packet, mul_comm q.δ] using h'

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
