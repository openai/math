module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.StripSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

noncomputable section

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC CE

variable {D : Dim} {A : CB.Alphabet D.d}

/-- Bounds on one placement. -/
structure PlaceBound {d : ℕ} (k : Knobs) (n : ℕ) (M : Lift d ℂ) : Prop where
  good : M.Good
  cot (z) : ‖M.cot z‖ ≤ ‖z‖
  small {z} : ‖z‖ ≤ 1 → ‖M.f z‖ ≤ scaleL n ^ k.lo 31800

/-- At this size index. -/
structure SeatBounds (E : CB.Engine A) (k : Knobs) (n : ℕ) : Prop where
  seat (p : Priv D) (hp : p.n = n) (lane off mem) :
    PlaceBound k n (seat E k p lane off mem)
  room : scaleL n ^ (-0.8 * k.A) ≤ CD.room k n (depth k n)

abbrev Seats (E : CB.Engine A) (k : Knobs) := ∀ᶠ n in atTop, SeatBounds E k n

/-! Consequences. -/

theorem layout_fits (k : Knobs) (n : ℕ) (s : Setting D) :
    CD.Fits (fun _ => depth k n) (layout k n s) :=
  layout_size k n s

namespace SeatBounds

variable {E : CB.Engine A} {k : Knobs} {n : ℕ}

theorem box (h : SeatBounds E k n) {z : Pairs D.d ℂ} (hz : ‖z‖ ≤ scaleL n ^ (-0.8 * k.A)) :
    z ∈ CD.box k n (fun _ => depth k n) :=
  fun i => (norm_le_pi_norm z i).trans (hz.trans h.room)

end SeatBounds
end OAI.MathematicalPhysics.NewtonianGravity.Three.CK

/-! ## Rate-accounting weights for terminal scales -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter Rates

abbrev Weight (f : ℕ → ℝ) (x : ℝ) := Rates.Weight atTop scaleL f x

theorem grainWt (x : ℝ) (hx : 0 ≤ x) : Weight (grain x) (-x) :=
  weight_grain atTop id x hx

theorem dyadWt (x : ℝ) (hx : 0 ≤ x) :
    Weight (fun n => 2 ^ ⌈x * n⌉₊) x := by
  simpa only [grain, inv_inv, neg_neg] using (grainWt x hx).inv scaleL.tendsto

variable (k : Knobs)

theorem widthWt : Weight (fun n => 2 ^ k.width n) k.ν :=
  dyadWt _ (k.lo_pos _).le

theorem tabletWt : Weight k.tablet (-(0.00001 * k.A)) :=
  grainWt _ (by positivity)

theorem trimWt :
    Weight (fun n => (CD.radix : ℝ) ^ trim k n) (0.79 / 4 * k.A) := by
  let x := 0.79 / (4 * CD.k) * k.A
  have hx : 0 ≤ x := by unfold x; positivity
  refine (((dyadWt x hx).pow scaleL.tendsto CD.k).adjust _ ?_).congr (.of_forall fun n => ?_)
  · unfold x
    rw [CD.k_val]
    est
  · change ((2 : ℝ) ^ trim k n) ^ CD.k = _
    rw [CD.radix, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm]

theorem depthWt :
    Weight (fun n => (CD.radix : ℝ) ^ depth k n) (0.79 * k.A) := by
  refine (((trimWt k).pow scaleL.tendsto 4).adjust _ (by est)).congr (.of_forall fun n => ?_)
  dsimp only
  rw [depth, ← pow_mul, mul_comm]

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK

end

/-! ## Establishing the bounds -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC CE CB

variable {d : ℕ}

/-- The header is position translation after anisotropic reciprocal dilation. -/
theorem place_bound {v : Fin d → ℝ} {j : Fin d → ℕ} {R C : ℝ}
    (hv : ‖v‖ ≤ C) (hR : 1 ≤ R) (hj : ∀ i, (2 : ℝ) ^ j i ≤ R) (z : Pairs d ℂ) :
    ‖(place v j).f z‖ ≤ C + R * ‖z‖ := by
  have h1 (i) : (1 : ℝ) ≤ 2 ^ j i := one_le_pow₀ one_le_two
  have h2 (i) : ‖(v i : ℂ)‖ ≤ C := by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm v i).trans hv
  rw [pi_norm_le_iff_of_nonneg (by est [hv, hR])]
  rintro (i | i)
  · rw [place_f_q]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    est [h1 i, h2 i, norm_le_pi_norm z (.inl i), hR]
  · rw [place_f_p, norm_mul, norm_pow, Complex.norm_ofNat]
    est [hj i, norm_le_pi_norm z (.inr i), hv, hR]

variable {k : Knobs} {n : ℕ} {A : Alphabet d} {E : Engine A}

theorem placeBound (spec : E.Spec) (ht : d * k.tablet n ≤ 1)
    (full : (2 ^ k.width n) ^ E.a * (|E.C| + 2) ≤ scaleL n ^ k.lo 31800)
    (l s) {b : Boot} (hb : b.width = k.width n) (c mem) :
    PlaceBound k n (E.head b c mem * CD.place k n l s) := by
  let v : Pairs d ℂ := fun a => CD.anchors k n l s a
  have hv : ‖v‖ ≤ k.tablet n := by
    rw [pi_norm_le_iff_of_nonneg (k.tablet_pos n).le]
    intro a
    simp only [v, Complex.norm_real, Real.norm_eq_abs]
    est [CD.anchors_le k n l s a]
  change PlaceBound k n (E.head b c mem * Lift.center v)
  constructor
  · exact (spec.toValid.kickable_head b c mem).good.mul (Lift.Good.center _)
  · intro z
    rw [Lift.cot_mul, Engine.head, cot_place, add_zero, Lift.cot_center, norm_neg]
    est [Pairs.norm_pq_le v z, hv, ht]
  · intro z hz
    have h1 : 1 ≤ ((2 : ℝ) ^ k.width n) ^ E.a :=
      one_le_pow₀ (one_le_pow₀ one_le_two)
    have hj (i) : (2 : ℝ) ^ (E.ecc i * b.width) ≤ (2 ^ k.width n) ^ E.a := by
      rw [hb, mul_comm, pow_mul]
      exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) (spec.ecc i)
    refine (place_bound (spec.center b c mem) h1 (j := fun i => _) hj (z + v)).trans ?_
    est [h1, hz, hv, k.tablet_le_one n, full]

public theorem eventually_seats {D : Dim} {A : Alphabet D.d} {E : Engine A}
    (spec : E.Spec) : ∀ᶠ k in hierarchy, Seats E k := by
  have h : ∀ᶠ k in hierarchy, (E.a : ℝ) * k.ν < k.lo 31800 := by knobs
  filter_upwards [h, Knobs.eventually_strong] with k hs _
  have ha : ∀ᶠ n in atTop, scaleL n ^ (-0.8 * k.A) ≤ CD.room k n (depth k n) := by
    rates scaleL.tendsto [tabletWt k, depthWt k]
  have hb : ∀ᶠ n in atTop, (D.d + 1 : ℝ) * k.tablet n ≤ 1 := by
    rates scaleL.tendsto [tabletWt k]
  have hc : ∀ᶠ n in atTop, (2 ^ k.width n) ^ E.a * (|E.C| + 2) ≤ scaleL n ^ k.lo 31800 := by
    rates scaleL.tendsto [widthWt k, hs]
  filter_upwards [ha, hb, hc] with n a b c
  have le : D.d * k.tablet n ≤ 1 := by est [b, k.tablet_pos n]
  refine ⟨?_, a⟩
  rintro p rfl lane off mem
  unfold CE.seat Macro.seam staticPlace
  exact placeBound spec le c _ _ rfl _ _

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
