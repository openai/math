module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Mean value bounds for analytic arcs

`Hol.price_sub_of_difZ` controls increments by a differential bound on a disc.
No liftability needed. It uses a one-direction version, `Hol.price_sub_of_dir`.

Throughout this file the argument is analytic, not using an intermediate value
property. We only integrate along arcs, on which a bound on the derivative
gives a bound on all the positive-order coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Filter

variable [Zoom] {A B : Type} [AddCommGroup A] [Module K A] [Prices A]

theorem coeffZ_succ_eq (f : K → A) (n : ℕ) :
    coeffZ f (n + 1) = ((n + 1 : ℕ) : K)⁻¹ • coeffZ (fun u => difZ f u 1) n := by
  rw [coeffZ, coeffZ, iterZ_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul]

variable [Arcs A] [Cart A] [ArcTheory]
variable {p q r : ℝ}

namespace Arc

variable {f : K → A}

theorem price_of_coeffZ (h : Arc f) (hp : ∀ n, Price p (coeffZ f n))
    {t : K} (ht : t ∈ delta) : Price p (f t) := by
  have ht' := (mem_delta.mp ht).price
  refine (h.convs_sum_range ht).price (Eventually.of_forall fun n => .sum fun i _ => ?_)
  simpa only [mul_zero, zero_add] using (ht'.pow i).smul (hp i)

/-- If the derivative is bounded on the whole disc of an arc, then the
difference quotient at the origin satisfies the same bound. -/
theorem price_shift_of_difZ (h : Arc f)
    (hp : ∀ t ∈ delta, Price p (difZ f t 1))
    {t : K} (ht : t ∈ delta) :
    Price p (shiftZ f t) := by
  refine h.shift.price_of_coeffZ (fun n => ?_) ht
  rw [h.coeffZ_shift, coeffZ_succ_eq]
  have hs : Price 0 (((n + 1 : ℕ) : K)⁻¹) := by
    simpa only [map_inv₀, map_natCast] using Price.real (((n + 1 : ℕ) : ℝ)⁻¹)
  have hd := h.hol.arc_difZ .delta .id (.const 1) (fun _ h => h)
  simpa only [zero_add] using hs.smul (hd.price_coeffZ hp n)

/-- Mean value bound along an arc. -/
theorem price_sub_of_difZ (h : Arc f)
    (hp : ∀ t ∈ delta, Price p (difZ f t 1))
    {t : K} (ht : t ∈ delta) (hq : Price q t) : Price (p + q) (f t - f 0) := by
  rw [← smul_shiftZ, add_comm]
  exact hq.smul (h.price_shift_of_difZ hp ht)

end Arc

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f : A → B} {x y : A}

/-- Mean value bound along a zoom line. Here `x` to `y` should be
covered by a single disc in the line. More precisely `S` must contain the
disc `x + delta • v`, where `v` is obtained by scaling `y - x` by some
large monomial. -/
theorem Hol.price_sub_of_dir {S : Set A} (h : Hol f S)
    (hp : ∀ z ∈ S, Price p (difZ f z (y - x))) (hr : 0 < r)
    (hv : ∀ t ∈ delta, x + t • mon (-r) • (y - x) ∈ S) :
    Price p (f y - f x) := by
  let v := mon (-r) • (y - x)
  have e : mon r • v = y - x := by
    unfold v
    rw [mon_neg, smul_inv_smul₀ (mon_pos r).ne']
  let g (t : K) := f (x + t • v)
  have hg : Arc g := h (.line x v) fun _ => hv _
  have hd t (ht : t ∈ delta) : Price (-r + p) (difZ g t 1) := by
    have E : difZ f (x + t • v) (y - x) = difZ g t (mon r) := by
      refine difZ_congr_line (Eventually.of_forall fun s => ?_)
      unfold g
      rw [add_smul, smul_assoc, e, add_assoc]
    rw [← inv_smul_smul₀ (mon_pos r).ne' (difZ g t 1), ← mon_neg,
      ← (hg.atZ ht).difZ_dir_smul, smul_eq_mul, mul_one, ← E]
    exact (Price.mon _).smul (hp _ (hv t ht))
  simpa only [g, zero_smul, add_zero, e, add_sub_cancel, show -r + p + r = p by abel]
    using hg.price_sub_of_difZ hd ((Price.mon _).high hr) (.mon r)

variable {c : A}

/-- Directional mean value bound on a disc. -/
theorem Hol.price_sub_disc_of_dir (h : Hol f (disc r c))
    (hp : ∀ z ∈ disc r c, Price p (difZ f z (y - x)))
    (hy : y ∈ disc r c) (hx : x ∈ disc r c) :
    Price p (f y - f x) := by
  have hyd : y ∈ disc r x := disc_eq hx ▸ hy
  obtain ⟨s, hs, hd⟩ := mem_disc.mp hyd
  have hv := (Price.mon (-(s - r))).smul hd
  rw [show -(s - r) + s = r by abel] at hv
  exact h.price_sub_of_dir hp (sub_pos.mpr hs)
    (fun _ ht => disc_subset hx (mapsTo_line_disc x hv ht))

/-- Mean value bound on a disc. A price bound on derivatives is given by
a price bound in all unit directions. -/
theorem Hol.price_sub_of_difZ (h : Hol f (disc r c))
    (hp : ∀ z ∈ disc r c, ∀ v, Price 0 v → Price p (difZ f z v))
    (hy : y ∈ disc r c) (hx : x ∈ disc r c) (hd : Price q (y - x)) :
    Price (p + q) (f y - f x) := by
  refine h.price_sub_disc_of_dir (fun z hz => ?_) hy hx
  rw [add_comm, ← smul_inv_smul₀ (mon_pos q).ne' (difZ f z (y - x)),
    ← (h.at_disc hz).difZ_dir_smul, ← mon_neg]
  exact (Price.mon q).smul (hp z hz _ (neg_add_cancel q ▸ (Price.mon (-q)).smul hd))

theorem Hol.high_sub_of_difZ (h : Hol f (disc r c))
    (hp : ∀ z ∈ disc r c, ∀ v, Price 0 v → Price p (difZ f z v))
    (hy : y ∈ disc r c) (hx : x ∈ disc r c) (hd : High q (y - x)) :
    High (p + q) (f y - f x) :=
  let ⟨_, hq, hd'⟩ := hd
  (h.price_sub_of_difZ hp hy hx hd').high (by gcongr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
