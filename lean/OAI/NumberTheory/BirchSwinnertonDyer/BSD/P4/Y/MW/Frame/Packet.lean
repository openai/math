module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame.Sample

/-!
# Torsion tight frames II: Gaussian packets on Y

Specialize the tight-frame argument to our line and its powers.
For the Gaussian peak use explicit quantitative separation via the
same shear law that will also be used with much larger slopes.
The section in `peak` has norm one at its center. Its norm at any
other point is bounded by a Gaussian in the distance from that center.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame

open Finset Module Common

/-- Retain any set of centers `z + t`, with `t` from the `2n`-torsion H.
Get dimension fraction ≥ retained fraction minus 1/(2n), and Gaussian
suppression on the resulting space.

No Hilbert norm needs to be exposed: we give bounds relative to any sup bound.
Distances in period coordinates.
-/
@[expose] def Packet (z : T ℂ) (a : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n →
  ∀ s : Finset (ntors (T ℂ) (2*n)),
    ∃ W : Submodule ℂ (V ℂ n),
      s.card ≤ (2*n) * (finrank ℂ W + 1) ∧
      ∀ v ∈ W, ∀ M, Bnd v M →
        ∀ (x : T ℂ) (r : ℝ), 0 ≤ r →
          (∀ t ∈ s, r ≤ rad (x-(z+t))) →
          sz v x ≤ (2*n : ℝ)^4 * Real.exp (-a * (2*n) * r^2) * M

theorem torsion_size (d : ℕ) (hd : 0 < d) :
    Nat.card (ntors (T ℂ) d) = d ^ 2 :=
  card_fiber d hd (0 : T ℂ)

private theorem eval_exists (n : ℕ) (x : T ℂ) :
    ∃ ev : V ℂ n →ₗ[ℂ] ℂ, ∀ s, ‖ev s‖ = sz s x := by
  obtain ⟨u,r,-,hr,h⟩ := slip x
  let e : V ℂ n →ₗ[ℂ] ℂ := u.read
  refine ⟨Complex.ofReal (r^n) • e, fun s => ?_⟩
  rw [LinearMap.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hr.le _), h, mul_comm]

/-- Metric parallelogram, specializing the shear operation at slope one. -/
private theorem pair (z : T ℂ) (s t : V ℂ 2) :
    ∃ v : V ℂ 4, ∀ x, sz v x = sz s (x-z) * sz t (x+z) := by
  obtain ⟨y, rfl⟩ := expC_surjective z
  obtain ⟨c,-,hs⟩ := tuned.sound
  obtain ⟨F,-,h⟩ := hs 2 2 1 rfl t
  let r := Real.exp (c * ((2+1^2*2 : ℕ) : ℝ) * ‖y‖^2)
  have hr : 0 < r := Real.exp_pos _
  refine ⟨(r : ℂ)⁻¹ • F y s, fun x => ?_⟩
  rw [sz_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, h, one_smul,
    mul_comm r⁻¹, mul_inv_cancel_right₀ hr.ne']

private theorem no_basepoint :
    ∃ (f : Finset (V ℂ 1)) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ ∀ x, ∃ s ∈ f, c ≤ sz s x := by
  classical
  obtain ⟨b,h⟩ := (tuned.tight ℂ).cap
  refine ⟨{θ ℂ, (σ ℂ).pow 1}, b⁻¹, inv_pos.mpr (lt_of_lt_of_le zero_lt_one h.one_le),
    inv_le_one_of_one_le₀ h.one_le, fun x => ?_⟩
  rcases le_max_iff.mp (h.low x) with h|h
  · exact ⟨θ ℂ, by simp, h⟩
  · exact ⟨(σ ℂ).pow 1, by simp, h⟩

private theorem separate_zero (polar : Polar) :
    ∃ (f : Finset (V ℂ 2)) (c : ℝ), 0 < c ∧
      ∀ x, ∃ s ∈ f, sz s 0 = 0 ∧ c * rad x ≤ sz s x := by
  classical
  obtain ⟨f,c,hc,hc',base⟩ := no_basepoint
  obtain ⟨b,hb,h⟩ := polar
  refine ⟨insert (τ ℂ) (f.image fun t => (θ ℂ).gmul t), c/b,
    div_pos hc hb, fun x => ?_⟩
  have e : c/b * rad x ≤ max (g x) (sz (τ ℂ) x) * c := by
    refine (mul_le_mul_of_nonneg_left (h x).2.2 (div_nonneg hc.le hb.le)).trans ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hb.ne', mul_comm c]
  rcases le_total (g x) (sz (τ ℂ) x) with hl|hl
  · rw [max_eq_right hl] at e
    refine ⟨τ ℂ, mem_insert_self .., ?_,
      e.trans (mul_le_of_le_one_right (sz_nonneg ..) hc')⟩
    rw [sz_eq_zero, ← LineBundle.Section.one_le_order_iff, (tuned.rig ℂ).tau]
  · rw [max_eq_left hl] at e
    obtain ⟨t,ht,low⟩ := base x
    refine ⟨_, mem_insert_of_mem (mem_image_of_mem _ ht), ?_, ?_⟩
    · rw [sz_gmul, ← g, g_zero, zero_mul]
    · rw [sz_gmul]
      exact e.trans (mul_le_mul_of_nonneg_left low (g_nonneg _))

private theorem separate (polar : Polar) (z : T ℂ) :
    ∃ (f : Finset (V ℂ 4)) (c : ℝ), 0 < c ∧
      ∀ x, ∃ s ∈ f, sz s z = 0 ∧ c * rad (x-z) ≤ sz s x := by
  classical
  obtain ⟨f,c,hc,sep⟩ := separate_zero polar
  obtain ⟨g,b,hb,-,base⟩ := no_basepoint
  choose P hP using fun st : V ℂ 2 × V ℂ 1 => pair z st.1 (st.2.gmul st.2)
  refine ⟨(f ×ˢ g).image P, c * b^2, by positivity, fun x => ?_⟩
  obtain ⟨s,hs,h0,lo⟩ := sep (x-z)
  obtain ⟨t,ht,lo'⟩ := base (x+z)
  refine ⟨P (s,t), mem_image_of_mem _ (mem_product.mpr ⟨hs, ht⟩), ?_, ?_⟩
  · rw [hP, sub_self, h0, zero_mul]
  · rw [hP, sz_gmul, mul_right_comm c, sq]
    exact mul_le_mul lo (mul_self_le_mul_self hb.le lo') (by positivity) (sz_nonneg ..)

private theorem cont {n : ℕ} (s : V ℂ n) :
    Continuous (fun v : Box => sz s (roll v)) := by
  obtain ⟨c,h,-⟩ := tuned.sound
  obtain ⟨f,hf,on⟩ := h s 0
  simp only [zero_add] at on
  simp only [roll_apply, on]
  have p : Continuous period := period.toContinuousLinearEquiv.continuous
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  exact (fc.comp p).norm.mul ((continuous_const.mul (p.norm.pow 2)).neg.rexp)

theorem peak (polar : Polar) :
    ∃ (z : T ℂ) (q : V ℂ 4) (a : ℝ), 0 < a ∧ sz q z = 1 ∧
      ∀ x, sz q x ≤ Real.exp (-a * rad (x-z)^2) := by
  let S := Metric.closedBall (0 : Box) (1/2)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let r (v : S) := roll v
  have onto : Function.Surjective r := by
    intro x
    obtain ⟨v, h, hv⟩ := exists_small x
    exact ⟨⟨v, by simpa [S] using hv⟩, h⟩
  choose ev hev using fun v : S => eval_exists 4 (r v)
  have ct (s) : Continuous (fun v => ‖ev v s‖) := by
    simp only [hev]
    exact (cont s).comp continuous_subtype_val
  have nz : ∃ v s, ev v s ≠ 0 := by
    obtain ⟨v,hv⟩ := onto 0
    refine ⟨v,(σ ℂ).pow 4, norm_pos_iff.mp ?_⟩
    rw [hev, hv, sz_sigma_pow, stamp_zero, one_pow]
    exact zero_lt_one
  obtain ⟨z,q,a,ha,top,bound⟩ := exists_peak ev ct nz
    (fun x z => rad (r x - r z)) (fun _ _ => rad_nonneg _) (by
      intro z
      obtain ⟨f,c,hc,sep⟩ := separate polar (r z)
      refine ⟨f,c,hc,fun x => ?_⟩
      obtain ⟨s,hs,hz,hx⟩ := sep (r x)
      exact ⟨s,hs,by rwa [← norm_eq_zero, hev], by rwa [hev]⟩)
  simp only [hev] at top bound
  exact ⟨r z,q,a,ha,top,by rintro x; obtain ⟨v,rfl⟩ := onto x; exact bound v⟩

private theorem peak_power (polar : Polar) :
    ∃ (z : T ℂ) (a : ℝ), 0 < a ∧
      ∀ n : ℕ, 4 ∣ n →
        ∃ p : V ℂ n, sz p z = 1 ∧
          ∀ x, sz p x ≤ Real.exp (-a * (2*n) * rad (x-z)^2) := by
  obtain ⟨z,q,c,hc,top,bound⟩ := peak polar
  refine ⟨z,c/8,by positivity,?_⟩
  rintro n ⟨k,rfl⟩
  refine ⟨q.gpow k, by rw [sz_gpow, top, one_pow], fun x => ?_⟩
  rw [sz_gpow]
  refine (pow_le_pow_left₀ (sz_nonneg ..) (bound x) k).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem infinite_point : ∃ x : T ℂ, addOrderOf x = 0 := by
  obtain ⟨x,hx⟩ := exists_point
  exact ⟨_, (addOrderOf_injective _ (liftT_injective (algebraMap ℚ ℂ)) x).trans hx⟩

private theorem lift (n : ℕ) (t : ntors (T ℂ) (2*n)) :
    ∃ A : V ℂ n →ₗ[ℂ] V ℂ n, ∀ x v, sz (A v) x = sz v (x-t) := by
  obtain ⟨e,h⟩ := (tuned.tight ℂ).shift (ntors.smul_val (-t))
  exact ⟨(shiftEquiv e).toLinearMap, fun x v => by rw [sub_eq_add_neg]; exact h v x⟩

/-- The packet principle on Y (degree `D = 2n`), in sup norm. -/
theorem packets (polar : Polar) :
    ∃ z a, 0 < a ∧ Packet z a := by
  obtain ⟨z,a,ha,pow⟩ := peak_power polar
  refine ⟨z,a,ha,fun n hn dvd s => ?_⟩
  obtain ⟨p,top,bound⟩ := pow n dvd
  let D := 2*n
  let H := ntors (T ℂ) D
  have hd : 1 < D := by dsimp [D]; omega
  have deg : (L ℂ ^ n).degree = D := by simp [degree_V, D]
  have size := torsion_size D (by omega)
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [size]; positivity)
  let := Fintype.ofFinite H
  have card : Fintype.card H = D^2 := Nat.card_eq_fintype_card.symm.trans size
  choose ev hev using eval_exists n
  have van (y : T ℂ) (v : V ℂ n) (h : ev y v = 0) : v.app y = 0 := by
    rw [← sz_eq_zero, ← hev, h, norm_zero]
  obtain ⟨y,hy⟩ := infinite_point
  obtain ⟨W,rank,e⟩ := localize (show 0 < D by omega) (finrank_V ℂ hn) card ev z
    (fun t _ => sample_curve (G := (E ℂ).toGS) (by omega) deg ev van y hy _ (ntors.smul_val t))
    (fun v hv => detect_curve deg (fun t : H => z+t)
      (fun _ _ h => Subtype.ext (add_left_cancel h))
      (by rw [card, sq]; exact lt_mul_of_one_lt_right (by omega) hd) v
      (fun t => van _ _ (hv t)))
    (by simp only [hev]; exact lift n)
    p (by rw [hev, top]) s
  refine ⟨W, rank, fun v hv M hM x r r0 far => ?_⟩
  simp only [hev, D, Nat.cast_mul, Nat.cast_ofNat] at e
  apply e v hv M hM x _ (Real.exp_pos _).le
  intro t ht
  refine (bound _).trans ?_
  rw [sub_right_comm, sub_sub, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ r0 (far t ht) _)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Frame
