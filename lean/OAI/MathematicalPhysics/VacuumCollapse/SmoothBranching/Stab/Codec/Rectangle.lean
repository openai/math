module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Fourier estimates on rectangles

The coefficients of a periodic field on a time × space rectangle. Rectangle
regularity uses cube gauges; the sharp encoding estimate costs no derivatives,
even in time. For decoding we only need straightforward ℓ¹ domination.
These estimates serve both the Hilbert codec and finite nets in station
verification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro

/-! ## Frequency weights -/

def rt (k : Wave) : ℝ := max 1 |(k 0 : ℝ)|

def rx (k : Wave) : ℝ := max 1 ‖fun i : Fin 3 => (k i.succ : ℝ)‖

theorem rt_one (k : Wave) : 1 ≤ rt k := le_max_left ..
theorem rx_one (k : Wave) : 1 ≤ rx k := le_max_left ..
theorem rt_pos (k : Wave) : 0 < rt k := lt_of_lt_of_le one_pos (rt_one k)
theorem rx_pos (k : Wave) : 0 < rx k := lt_of_lt_of_le one_pos (rx_one k)

def wt (m j : ℕ) (k : Wave) := rx k ^ m * rt k ^ j

theorem wt_add (a b c d : ℕ) (k : Wave) :
    wt (a+c) (b+d) k = wt a b k * wt c d k := by
  simp only [wt, pow_add]
  exact mul_mul_mul_comm ..

theorem wt_one (m j : ℕ) (k : Wave) : 1 ≤ wt m j k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (rx_one k)) (one_le_pow₀ (rt_one k))

theorem wt_pos (m j : ℕ) (k : Wave) : 0 < wt m j k :=
  lt_of_lt_of_le one_pos (wt_one m j k)

def radius (k : Wave) := max (rt k) (rx k)

theorem radius_one (k : Wave) : 1 ≤ radius k :=
  (rt_one k).trans (le_max_left ..)

theorem radius_pos (k : Wave) : 0 < radius k :=
  lt_of_lt_of_le one_pos (radius_one k)

theorem radius_le {k : Wave} {R : ℝ} :
    radius k ≤ R ↔ 1 ≤ R ∧ ∀ i, |(k i : ℝ)| ≤ R := by
  simp only [radius, rt, rx, max_le_iff]
  constructor
  · rintro ⟨⟨h, h0⟩, _, hx⟩
    refine ⟨h, ?_⟩
    refine Fin.cases h0 ?_
    intro i
    exact (norm_le_pi_norm (fun i : Fin 3 => (k i.succ : ℝ)) i).trans hx
  · rintro ⟨h, hx⟩
    refine ⟨⟨h, hx 0⟩, h, ?_⟩
    exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans h)).mpr (fun i => hx i.succ)

theorem radius_in {k : Wave} {n : ℕ} (h : k ∈ box n) :
    radius k ≤ (n : ℝ) + 1 := by
  have hx := Finset.mem_Icc.mp h
  apply radius_le.mpr
  refine ⟨le_add_of_nonneg_left (Nat.cast_nonneg _), fun i => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  exact_mod_cast show |k i| ≤ (n : ℤ) from abs_le.mpr ⟨hx.1 i, hx.2 i⟩

theorem radius_out {k : Wave} {n : ℕ} (h : k ∉ box n) :
    (n : ℝ) + 1 ≤ radius k := by
  by_contra! hsmall
  have hx (i) : -(n : ℤ) ≤ k i ∧ k i ≤ (n : ℤ) := by
    have hh := (radius_le.mp le_rfl).2 i |>.trans_lt hsmall
    have h' : |k i| < (n : ℤ) + 1 := by exact_mod_cast hh
    exact abs_le.mp (by omega)
  exact h (Finset.mem_Icc.mpr ⟨fun i => (hx i).1, fun i => (hx i).2⟩)

theorem wt_in {k : Wave} {n : ℕ} (h : k ∈ box n) (m j : ℕ) :
    wt m j k ≤ ((n : ℝ) + 1) ^ (m+j) := by
  rw [wt, pow_add]
  exact mul_le_mul
    (pow_le_pow_left₀ (rx_pos k).le ((le_max_right ..).trans (radius_in h)) _)
    (pow_le_pow_left₀ (rt_pos k).le ((le_max_left ..).trans (radius_in h)) _)
    (pow_nonneg (rt_pos k).le _) (by positivity)

open Filter in
private theorem sum_one {a : ℝ} (ha : a < -1) :
    Summable fun z : ℤ => (max 1 |(z : ℝ)|) ^ a := by
  have hs := (Real.summable_one_div_int_add_rpow 0 (-a)).mpr (by linarith only [ha])
  refine (summable_congr_cofinite ?_).mpr hs
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with z hz
  have h : 0 < |z| := abs_pos.mpr hz
  have h1 : 1 ≤ |(z : ℝ)| := by exact_mod_cast show (1 : ℤ) ≤ |z| by omega
  rw [max_eq_right h1, add_zero, Real.rpow_neg (abs_nonneg _), one_div, inv_inv]

private theorem sum_product {a : ℝ} (ha : a < -1) (n : ℕ) :
    Summable fun z : Fin n → ℤ => ∏ i, (max 1 |(z i : ℝ)|) ^ a := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
      have hs := (sum_one ha).mul_of_nonneg ih
        (fun _ => Real.rpow_nonneg ((zero_le_one).trans (le_max_left ..)) _)
        (fun _ => Finset.prod_nonneg fun _ _ =>
          Real.rpow_nonneg ((zero_le_one).trans (le_max_left ..)) _)
      let e := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
      refine (e.symm.summable_iff.mpr hs).congr fun z => ?_
      rw [Fin.prod_univ_succ]
      rfl

theorem summable_decay {a b : ℝ} (ha : a < -3) (hb : b < -1) :
    Summable fun k : Wave => rx k ^ a * rt k ^ b := by
  have hs := (sum_one hb).mul_of_nonneg (sum_product
      (show a / 3 < -1 by linarith only [ha]) 3)
    (fun _ => Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _)
    (fun _ => Finset.prod_nonneg fun _ _ =>
      Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _)
  let e := Fin.consEquiv (fun _ : Fin 4 => ℤ)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg (rx_pos k).le _)
      (Real.rpow_nonneg (rt_pos k).le _)) _ (e.symm.summable_iff.mpr hs)
  intro k
  change _ ≤ rt k ^ b * ∏ i : Fin 3, (max 1 |(k i.succ : ℝ)|) ^ (a / 3)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (rt_pos k).le _)
  have hp : rx k ^ a = ∏ _i : Fin 3, rx k ^ (a / 3) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast (rx_pos k).le]
    congr 1
    push_cast
    ring
  rw [hp]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (rx_pos k).le _) fun i _ => ?_
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith only [ha])
  exact max_le_max le_rfl (norm_le_pi_norm (fun i : Fin 3 => (k i.succ : ℝ)) i)

/-- Weighted absolute summability. -/
def AbsBox (m j : ℕ) (c : Wave → ℂ) (r : ℝ) : Prop :=
  ∀ s : Finset Wave, ∑ k ∈ s, wt m j k * ‖c k‖ ≤ r

theorem AbsBox.nonneg {m j} {c} {r} (h : AbsBox m j c r) : 0 ≤ r := by
  simpa only [Finset.sum_empty] using h ∅

theorem AbsBox.sum {m j} {c} {r} (h : AbsBox m j c r) :
    Summable fun k => ‖c k‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (fun s =>
    (Finset.sum_le_sum (fun k _ => le_mul_of_one_le_left (norm_nonneg _) (wt_one m j k))).trans
      (h s))

/-- Weighted energy. -/
def Energy (m j : ℕ) (c : Wave → ℂ) (r : ℝ) : Prop :=
  ∀ s : Finset Wave, ∑ k ∈ s, (wt m j k * ‖c k‖) ^ 2 ≤ r ^ 2

theorem Energy.one {m j} {c} {r} (h : Energy m j c r) (hr : 0 ≤ r) (k : Wave) :
    wt m j k * ‖c k‖ ≤ r := by
  apply le_of_sq_le_sq _ hr
  simpa only [Finset.sum_singleton] using h {k}

/-! ## Hilbert weights

At decoder regularity `(m,j)`, the encoding takes input at `(m+2,j+1)`.
By Bessel we can afford the `(m+2,j+1)` weights in energy. Spend
`(1/8,1/8)` on compactness of encoding, and again on compactness of decoding.
The ratio left is square-summable.
-/

def margin (k : Wave) := rx k ^ (1 / 8 : ℝ) * rt k ^ (1 / 8 : ℝ)

theorem margin_one (k : Wave) : 1 ≤ margin k :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (rx_one k) (by norm_num))
    (Real.one_le_rpow (rt_one k) (by norm_num))

theorem margin_pos (k : Wave) : 0 < margin k :=
  lt_of_lt_of_le one_pos (margin_one k)

theorem margin_out {k : Wave} {n : ℕ} (h : k ∉ box n) :
    ((n : ℝ) + 1) ^ (1 / 8 : ℝ) ≤ margin k := by
  rw [margin, ← Real.mul_rpow (rx_pos k).le (rt_pos k).le]
  apply Real.rpow_le_rpow (by positivity) ((radius_out h).trans _) (by norm_num)
  exact max_le (le_mul_of_one_le_left (rt_pos k).le (rx_one k))
    (le_mul_of_one_le_right (rx_pos k).le (rt_one k))

/-- Multiplier for reading a Hilbert wire as a Fourier coefficient. -/
def gain (m j : ℕ) (k : Wave) := margin k / wt (m+2) (j+1) k

theorem gain_pos (m j : ℕ) (k : Wave) : 0 < gain m j k :=
  div_pos (margin_pos _) (wt_pos ..)

def saved (k : Wave) := rx k ^ (-7 / 4 : ℝ) * rt k ^ (-3 / 4 : ℝ)

private theorem paid (m j : ℕ) (k : Wave) :
    wt m j k * gain m j k * margin k = saved k := by
  have hx := rx_pos k
  have ht := rt_pos k
  rw [gain, wt_add, mul_div_assoc', mul_div_mul_left _ _ (wt_pos m j k).ne']
  rw [div_mul_eq_mul_div, margin, wt, mul_mul_mul_comm, mul_div_mul_comm,
    ← Real.rpow_add hx, ← Real.rpow_add ht,
    ← Real.rpow_natCast (rx k) 2, ← Real.rpow_natCast (rt k) 1,
    ← Real.rpow_sub hx, ← Real.rpow_sub ht, saved]
  norm_num

private theorem summable_left : Summable fun k => saved k ^ 2 := by
  apply (summable_decay (a := (-7 / 4 : ℝ) * ((2 : ℕ) : ℝ))
    (b := (-3 / 4 : ℝ) * ((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)).congr
  intro k
  rw [saved, mul_pow, Real.rpow_mul_natCast (rx_pos k).le, Real.rpow_mul_natCast (rt_pos k).le]

def price := Real.sqrt (∑' k, saved k ^ 2)

theorem price_nonneg : 0 ≤ price := Real.sqrt_nonneg _

def receive (m j : ℕ) (i : Fin 10) : X →ₗ[ℝ] (Wave → ℂ) where
  toFun x k := gain m j k • wire x (i, k)
  map_add' x y := by ext1 k; rw [map_add, Pi.add_apply, smul_add]; rfl
  map_smul' r x := by ext1 k; rw [map_smul, Pi.smul_apply, smul_comm]; rfl

private theorem receive_mask {m j} {i : Fin 10} {x y : X} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ k, ‖wire x (i, k)‖ ≤ margin k * (‖wire y (i, k)‖ * u)) :
    AbsBox m j (receive m j i x) (price * ‖y‖ * u) := by
  intro s
  have hv : ∑ k ∈ s, saved k * ‖wire y (i, k)‖ ≤ price * ‖y‖ := by
    apply (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
    exact mul_le_mul
      (Real.sqrt_le_sqrt (summable_left.sum_le_tsum _ fun _ _ => sq_nonneg _))
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, wire_slice y i s⟩)
      (Real.sqrt_nonneg _) price_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_right hv hu)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  change _ * ‖gain m j k • wire x _‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gain_pos ..), ← paid m j k]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h k) (gain_pos ..).le) (wt_pos ..).le

theorem receive_ok (m j) (i : Fin 10) (x : X) :
    AbsBox m j (receive m j i x) (price * ‖x‖) := by
  rw [← mul_one (price * ‖x‖)]
  apply receive_mask zero_le_one
  intro k
  rw [mul_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (margin_one k)

theorem receive_tail (m j) (i : Fin 10) (x : X) (n : ℕ) :
    AbsBox m j (receive m j i (x - proj n x))
      (price * ‖x‖ / (((n : ℝ) + 1) ^ (1 / 8 : ℝ))) := by
  rw [div_eq_mul_inv]
  apply receive_mask (by positivity)
  intro k
  rw [map_sub, Pi.sub_apply, wire_proj]
  split
  · rw [sub_self, norm_zero]
    exact mul_nonneg (margin_pos k).le (by positivity)
  rw [sub_zero, mul_left_comm, ← div_eq_mul_inv]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_div
    (by positivity)).mpr (margin_out ‹_›))

theorem receive_box (m j) (i : Fin 10) (x : X) (n a b : ℕ) :
    AbsBox a b (receive m j i (proj n x)) (price * ‖x‖ * (n+1)^(a+b)) := by
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_right (receive_ok m j i x s) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  change wt a b k * ‖gain m j k • wire (proj n x) _‖ ≤ _
  rw [wire_proj]
  split
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((wt_in ‹_› a b).trans (le_mul_of_one_le_left (by positivity) (wt_one ..)))
      (norm_nonneg _)
  rw [smul_zero, norm_zero, mul_zero]
  exact mul_nonneg (mul_nonneg (wt_pos ..).le (norm_nonneg _)) (by positivity)

def send (m j : ℕ) : (Fin 10 → Wave → ℂ) →ₗ[ℝ] X :=
  pack ∘ₗ
    { toFun := fun c p => (gain m j p.2)⁻¹ • c p.1 p.2
      map_add' := fun _ _ => funext fun _ => smul_add ..
      map_smul' := fun r x => funext fun p => smul_comm ((gain m j p.2)⁻¹) r (x p.1 p.2) }

theorem sends {m j} {c : Fin 10 → Wave → ℂ} {r}
    (hc : ∀ i, Energy (m+2) (j+1) (c i) r) (hr : 0 ≤ r) :
    (∀ i, receive m j i (send m j c) = c i) ∧
    ‖send m j c‖ ≤ 4 * r ∧
    ∀ n : ℕ, ‖send m j c - proj n (send m j c)‖ ≤
      4 * r / (((n : ℝ) + 1) ^ (1 / 8 : ℝ)) := by
  let w : Wire → ℂ := fun p => (gain m j p.2)⁻¹ • c p.1 p.2
  have pay (i k) : ‖w (i,k)‖ * margin k = wt (m+2) (j+1) k * ‖c i k‖ := by
    dsimp only [w]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (gain_pos ..),
      gain, inv_div, mul_right_comm, div_mul_cancel₀ _ (margin_pos k).ne']
  have good (i) (s : Finset Wave) : ∑ k ∈ s, ‖w (i,k)‖ ^ 2 ≤ r ^ 2 := by
    apply le_trans _ (hc i s)
    refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← pay]
    exact le_mul_of_one_le_right (norm_nonneg _) (margin_one k)
  have eq : wire (send m j c) = w := wire_pack good
  refine ⟨?_, ?_, ?_⟩
  · intro i
    funext k
    change gain m j k • wire (send m j c) (i,k) = _
    rw [eq]
    exact smul_inv_smul₀ (gain_pos ..).ne' _
  · apply norm_le_slices hr
    rw [eq]
    exact good
  · intro n
    rw [mul_div_assoc]
    apply norm_le_slices (by positivity)
    intro i s
    rw [div_pow, le_div_iff₀ (by positivity), Finset.sum_mul]
    apply le_trans _ (hc i s)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [map_sub, Pi.sub_apply, wire_proj, eq, ← pay]
    split
    · rw [sub_self, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (margin_pos k).le
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (margin_out ‹_›) (norm_nonneg _)

/-! ## Sharp energy upgrade by differences -/

private def slopeAt (i : Fin 4) (f : V 4 → ℂ) (h : ℝ) : V 4 → ℂ :=
  (h : ℂ)⁻¹ • ((fun y => f (y + Pi.single i h)) - f)

open Filter Topology

private theorem slope_analyze {f : V 4 → ℂ} (hf : Continuous f) (hp : TPer f)
    (i : Fin 4) (k : Wave) :
    Tendsto (fun h => ‖analyze (slopeAt i f h) k‖) (𝓝[>] 0)
      (𝓝 (|freq k i| * ‖analyze f k‖)) := by
  have form (h : ℝ) : analyze (slopeAt i f h) k =
      ((h : ℂ)⁻¹ * (cis (freq k i * h) - 1)) * analyze f k := by
    rw [slopeAt, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply,
      hp.analyze_comp_add (integrable_tvol hf),
      smul_eq_mul, osc, dotProduct_single, mul_assoc, sub_mul, one_mul]
  have hc : HasDerivAt (fun h : ℝ => cis (freq k i * h)) (Complex.I * freq k i) 0 := by
    simpa only [id_eq, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one] using!
      ((((hasDerivAt_id (0 : ℝ)).const_mul (freq k i)).ofReal_comp).const_mul Complex.I).cexp
  have cz : cis 0 = 1 := by simp [cis]
  simpa only [form, zero_add, mul_zero, cz, Complex.real_smul, Complex.ofReal_inv, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] using
    (hc.tendsto_slope_zero_right.mul_const (analyze f k)).norm

private theorem energy_step {f : V 4 → ℂ} (hf : Continuous f) (hp : TPer f)
    {ι : Type} [Fintype ι] (d : ι → Fin 4) (hι : Fintype.card ι ≤ 3)
    {m j a b : ℕ} (step : ∀ (k : Wave) t, 1 ≤ t → (∀ i, |(k (d i) : ℝ)| ≤ t) →
      wt a b k ≤ wt m j k * t)
    {r : ℝ} (e : Energy m j (analyze f) r)
    (e' : ∀ i, ∀ᶠ h in 𝓝[>] (0 : ℝ), Energy m j (analyze (slopeAt (d i) f h)) r) :
    Energy a b (analyze f) (2 * r) := by
  intro s
  let B (k : Wave) := wt m j k * ‖analyze f k‖
  let z (k : Wave) (i : ι) := |freq k (d i)|
  have axis (i : ι) : ∑ k ∈ s, (B k * z k i) ^ 2 ≤ r ^ 2 := by
    refine le_of_tendsto (tendsto_finsetSum s ?_) ((e' i).mono fun _ h => h s)
    intro k _
    apply Tendsto.pow
    dsimp only [B, z]
    rw [mul_assoc, mul_comm ‖_‖]
    exact (slope_analyze hf hp _ _).const_mul _
  have pt (k) :
      (wt a b k * ‖analyze f k‖)^2 ≤ B k ^ 2 + ∑ i, (B k * z k i) ^ 2 := by
    let S := 1 + ∑ i, z k i ^ 2
    have s1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ht := step k (Real.sqrt S) (Real.one_le_sqrt.mpr s1) (fun i => by
      have h : |(k (d i) : ℝ)| ≤ z k i := by
        dsimp only [z, freq]
        rw [abs_mul]
        apply le_mul_of_one_le_left (abs_nonneg _)
        exact (by linarith only [Real.two_le_pi] : 1 ≤ 2 * Real.pi).trans (le_abs_self _)
      have hi : z k i ^ 2 ≤ S := (Finset.single_le_sum
        (fun j _ => sq_nonneg (z k j)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_one)
      exact h.trans (Real.le_sqrt_of_sq_le hi))
    calc
      _ ≤ (wt m j k * Real.sqrt S * ‖analyze f k‖)^2 :=
        pow_le_pow_left₀ (mul_nonneg (wt_pos ..).le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) _
      _ = _ := by
        rw [mul_right_comm, mul_pow, Real.sq_sqrt (zero_le_one.trans s1)]
        simp only [S, mul_add, mul_one, Finset.mul_sum, B, mul_pow]
  apply (Finset.sum_le_sum fun _ _ => pt _).trans
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := s)]
  apply (add_le_add (e s) (Finset.sum_le_sum fun _ _ => axis _)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hc : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hι
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg r)]

private theorem space_step (m j : ℕ) (k : Wave) (t : ℝ) (h1 : 1 ≤ t)
    (h : ∀ i : Fin 3, |(k i.succ : ℝ)| ≤ t) :
    wt (m+1) j k ≤ wt m j k * t := by
  have hx : rx k ≤ t := max_le h1
    ((pi_norm_le_iff_of_nonneg (zero_le_one.trans h1)).mpr h)
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (wt_pos m j k).le)
  rw [wt, pow_succ, wt, mul_right_comm]

private theorem time_step (m j : ℕ) (k : Wave) (t : ℝ) (h1 : 1 ≤ t)
    (h : ∀ _ : Unit, |(k 0 : ℝ)| ≤ t) :
    wt m (j+1) k ≤ wt m j k * t := by
  have ht : rt k ≤ t := max_le h1 (h ())
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (wt_pos m j k).le)
  rw [wt, pow_succ, wt, mul_assoc]

/-! ## Oscillations -/

def base := 6 * Real.pi

theorem base_one : 1 ≤ base := by
  unfold base
  linarith only [Real.two_le_pi]

private theorem step_freq (k : Wave) (i) : |freq k i| = 2 * Real.pi * |(k i : ℝ)| := by
  rw [freq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private theorem step_time (k : Wave) (h : ℝ) :
    ‖osc k (tx h 0) - 1‖ ≤ base * rt k * ‖h‖ := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    Real.norm_eq_abs, abs_mul, step_freq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le)
    (le_max_right ..) (abs_nonneg _) (zero_le_one.trans base_one)) (abs_nonneg _)

private theorem step_space (k : Wave) (h : V 3) :
    ‖osc k (tx 0 h) - 1‖ ≤ base * rx k * ‖h‖ := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, mul_zero, zero_add]
  apply (norm_sum_le ..).trans
  have hi (i : Fin 3) : |(k i.succ : ℝ)| ≤ rx k :=
    (norm_le_pi_norm (fun i : Fin 3 => (k i.succ : ℝ)) i).trans (le_max_right ..)
  have hi' (i) : ‖freq k i.succ * h i‖ ≤ 2 * Real.pi * rx k * ‖h‖ := by
    rw [norm_mul, Real.norm_eq_abs, step_freq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hi i) (by positivity))
      (norm_le_pi_norm h i) (norm_nonneg _) (mul_nonneg (by positivity) (rx_pos k).le)
  apply (Finset.sum_le_sum fun i _ => hi' i).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, base]
  exact le_of_eq (by push_cast; ring)

private def tone (k : Wave) (c : ℂ) : Ground ℂ :=
  fun t x => osc k (tx t x) * c

private theorem tone_delta (k : Wave) (c : ℂ) (t s : ℝ) (x y : V 3) :
    tone k c (t+s) (x+y) - tone k c t x =
      tone k ((osc k (tx s y) - 1) * c) t x := by
  have ht : tx (t+s) (x+y) = tx t x + tx s y := map_add (txCLE 3) (t, x) (s, y)
  simp only [tone, ht, osc, dotProduct_add, cis, Complex.ofReal_add, mul_add, Complex.exp_add,
    sub_mul, one_mul, mul_sub, mul_assoc]

private theorem tone_norm (k : Wave) (c : ℂ) (t) (x) :
    ‖tone k c t x‖ = ‖c‖ := by
  simp [tone, osc, cis, Complex.norm_exp]

theorem tper_uncurry {E : Type*} (u : Ground E) :
    TPer u.uncurry ↔ Function.Periodic u 1 ∧ ∀ t, TPer (u t) := by
  constructor
  · intro h
    have η (i : ℤ) (j : Λ 3) (t : ℝ) (x : V 3) :
        u (t + i) (x + grid j) = u t x := by
      have hj : grid (Fin.cons i j) = tx i (grid j) := by
        funext l
        cases l using Fin.cases <;> simp [grid]
      have ht : tx t x + tx i (grid j) = tx (t + i) (x + grid j) :=
        (map_add (txCLE 3) (t, x) (↑i, grid j)).symm
      simpa only [hj, ht, Ground.uncurry_tx] using h (tx t x) (Fin.cons i j)
    refine ⟨fun t => funext fun x => ?_, fun t x j => ?_⟩
    · have hz : grid (0 : Λ 3) = 0 := funext fun _ => Int.cast_zero
      simpa only [Int.cast_one, hz, add_zero] using η 1 0 t x
    · simpa only [Int.cast_zero, add_zero] using η 0 j t x
  · rintro ⟨ht, hx⟩ y k
    change u (y 0 + (k 0 : ℝ)) (sp y + grid (fun i => k i.succ)) = u (y 0) (sp y)
    have h0 : u (y 0 + (k 0 : ℝ)) = u (y 0) := by
      simpa only [zsmul_eq_mul, mul_one] using ht.zsmul (k 0) (y 0)
    rw [h0]
    exact hx _ _ _

private theorem slope_time (f : V 4 → ℂ) (h : ℝ) :
    Ground.curry (slopeAt 0 f h) =
      h⁻¹ • (fun t => Ground.curry f (t+h) - Ground.curry f t) := by
  funext t x
  have ht : tx t x + Pi.single 0 h = tx (t+h) x := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [Pi.single_eq_of_ne]
  change (h : ℂ)⁻¹ * (f _ - f _) = h⁻¹ • (f _ - f _)
  rw [ht, Complex.real_smul, Complex.ofReal_inv]

private theorem slope_space (f : V 4 → ℂ) (h : ℝ) (i : Fin 3) :
    Ground.curry (slopeAt i.succ f h) =
      h⁻¹ • (fun t x => Ground.curry f t (x + Pi.single i h) - Ground.curry f t x) := by
  funext t x
  have ht : tx t x + Pi.single i.succ h = tx t (x + Pi.single i h) := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
        obtain rfl | ne := eq_or_ne j i
        · simp
        · simp [Pi.single_eq_of_ne, ne]
  change (h : ℂ)⁻¹ * (f _ - f _) = h⁻¹ • (f _ - f _)
  rw [ht, Complex.real_smul, Complex.ofReal_inv]

private theorem continuous_slope {f : V 4 → ℂ} (hf : Continuous f) (i h) :
    Continuous (slopeAt i f h) :=
  ((hf.comp (continuous_id.add continuous_const)).sub hf).const_smul _

private theorem tper_slope {f : V 4 → ℂ} (hp : TPer f) (i h) : TPer (slopeAt i f h) := by
  intro x k
  simp only [slopeAt, Pi.smul_apply, Pi.sub_apply]
  rw [add_right_comm, hp, hp]

/-! ## Decoding -/

open Gauge Set

/-- Uniform rectangular gauge. -/
abbrev rect {E : Type*} [SeminormedAddCommGroup E] (m j : ℕ) : Gauge (Ground E) :=
  (ofNorm.cube m univ).cube j univ

theorem rect_valid {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (m j : ℕ) : (rect (E := E) m j).Valid :=
  (ofNorm_valid.cube ..).cube ..

private theorem mod_cube {D E : Type} [SeminormedAddCommGroup D]
    [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    (T : ℂ → D → E) {r : ℝ} (hr : 0 ≤ r) (hT : ∀ c x, p (T c x) (r * ‖c‖))
    {M : ℝ} (hM : 1 ≤ M) (δ : D → ℂ) (hδ : ∀ d, ‖δ d‖ ≤ M * ‖d‖)
    (step : ∀ c d x, T c (x+d) - T c x = T (δ d * c) x) (m : ℕ) (c : ℂ) :
    p.cube m univ (T c) (M^m * (r * ‖c‖)) := by
  induction m generalizing c with
  | zero =>
    rw [pow_zero, one_mul]
    exact cube_zero_iff.mpr ⟨by positivity, fun x _ => hT c x⟩
  | succ m ih =>
    have hm := zero_le_one.trans hM
    refine cube_succ_iff.mpr ⟨⟨by positivity, fun x _ =>
      hp.mono (hT c x) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))⟩,
        fun d t _ hd => ?_⟩
    simp only [step]
    apply cube_mono _ (subset_univ _)
    apply (hp.cube ..).mono (ih _)
    rw [norm_mul, pow_succ]
    have hd' := (hδ d).trans (mul_le_mul_of_nonneg_left hd hm)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd' (norm_nonneg c)) hr) (by positivity))
    exact le_of_eq (by ring)

private theorem rect_tone (m j : ℕ) (k : Wave) (c : ℂ) :
    rect m j (tone k c) (base^(m+j) * (wt m j k * ‖c‖)) := by
  have hx := one_le_mul_of_one_le_of_one_le base_one (rx_one k)
  have ht := one_le_mul_of_one_le_of_one_le base_one (rt_one k)
  have h (a : ℂ) (t : ℝ) :
      ofNorm.cube m univ (tone k a t) ((base * rx k)^m * ‖a‖) := by
    rw [← one_mul ‖a‖]
    apply mod_cube ofNorm_valid (fun z => tone k z t) zero_le_one
      _ hx _ (step_space k)
    · intro z d x
      simpa only [add_zero] using tone_delta k z t 0 x d
    · intro z x
      rw [one_mul]
      exact (tone_norm ..).le
  rw [show base^(m+j) * (wt m j k * ‖c‖) =
    (base * rt k)^j * ((base * rx k)^m * ‖c‖) by rw [wt, pow_add, mul_pow, mul_pow]; ring]
  apply mod_cube (ofNorm_valid.cube ..) (tone k)
    (pow_nonneg (zero_le_one.trans hx) _) h ht _ (step_time k)
  intro a d t
  exact funext fun x => by simpa only [Pi.sub_apply, add_zero] using tone_delta k a t d x 0

theorem AbsBox.rect_synth {m j} {c} {r} (h : AbsBox m j c r) :
    rect m j (Ground.curry (synth c)) (base^(m+j) * r) := by
  have cl : IsClosed {f : Ground ℂ | rect m j f (base^(m+j) * r)} :=
    isClosed_cube fun _ => isClosed_cube fun _ => isClosed_le continuous_norm continuous_const
  have ht : HasSum (fun k => tone k (c k)) (Ground.curry (synth c)) :=
    Pi.hasSum.mpr fun _ => Pi.hasSum.mpr fun _ => hasSum_synth h.sum.of_norm _
  have hb := zero_le_one.trans base_one
  exact cl.mem_of_tendsto ht (.of_forall fun s =>
    (rect_valid ..).mono ((rect_valid ..).sum fun k _ => rect_tone m j k _)
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h s) (by positivity)))

/-! ## Encoding -/

private theorem cube_slope {D E : Type} [SeminormedAddCommGroup D]
    [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {u : D → E} {m : ℕ} {r h : ℝ} {a : D} (hu : p.cube (m+1) univ u r)
    (hh : h ∈ Ioc (0 : ℝ) 1) (ha : ‖a‖ ≤ h) :
    p.cube m univ (h⁻¹ • (fun x => u (x+a) - u x)) r := by
  have he : |h⁻¹| * (r*h) = r := by
    rw [abs_inv, abs_of_pos hh.1, mul_comm r h, inv_mul_cancel_left₀ hh.1.ne']
  rw [← he]
  exact (hp.cube ..).smul _ (cube_mono (cube_delta hu hh.1 hh.2 ha)
    fun _ _ => ⟨mem_univ _, mem_univ _⟩)

private theorem bessel {f : V 4 → ℂ} (hf : Continuous f)
    {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) (s : Finset Wave) :
    ∑ k ∈ s, ‖analyze f k‖ ^ 2 ≤ r ^ 2 := by
  simpa only [Wt.one_apply, one_mul] using (ball_analyze hf h).bound s

theorem rect_energy {f : V 4 → ℂ} (hf : Continuous f) (hp : TPer f) {m j r}
    (h : rect m j (Ground.curry f) r) : Energy m j (analyze f) (2^(m+j) * r) := by
  induction j generalizing f with
  | zero =>
    induction m generalizing f with
    | zero =>
      rw [add_zero, pow_zero, one_mul]
      intro s
      simp only [wt, pow_zero, one_mul]
      apply bessel hf _ s
      intro x
      rw [← tx_sp x]
      exact cube_apply (cube_apply h (mem_univ _)) (mem_univ _)
    | succ m ih =>
      have h0 : rect m 0 (Ground.curry f) r :=
        cube_flip (cube_of_le (cube_flip h) (Nat.le_succ _))
      rw [Nat.succ_add, pow_succ', mul_assoc]
      apply energy_step hf hp Fin.succ (by simp) (space_step m 0) (ih hf hp h0)
      intro i
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
      apply ih (continuous_slope hf ..) (tper_slope hp _ _)
      rw [slope_space]
      have hs := cube_slope (ofNorm_valid.cube ..) (cube_flip h) ha
        (a := Pi.single i a) (by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos ha.1])
      exact cube_flip hs
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    apply energy_step hf hp (fun _ : Unit => 0) (by simp) (time_step m j)
      (ih hf hp (cube_of_le h (Nat.le_succ _)))
    intro i
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
    apply ih (continuous_slope hf ..) (tper_slope hp _ _)
    rw [slope_time]
    exact cube_slope (ofNorm_valid.cube ..) h ha (by rw [Real.norm_eq_abs, abs_of_pos ha.1])

/-! ## Pages in real coordinates -/

variable {m j : ℕ} {r : ℝ}

section

variable {E F : Type*} [SeminormedAddCommGroup E]

theorem rect_down {f : Ground E} (h : rect m j f r) {a b}
    (ha : a ≤ m) (hb : b ≤ j) : rect a b f r :=
  cube_of_le (cube_flip (cube_of_le (cube_flip h) ha)) hb

theorem rect_continuous [NormedSpace ℝ E] {f : Ground E} (h : rect m j f r)
    (hm : 1 ≤ m) (hj : 1 ≤ j) : Continuous f.uncurry := by
  have h0 : ofNorm.cube 1 (univ ×ˢ univ) (Function.uncurry f) (2^1 * r) :=
    ofNorm_valid.cube_uncurry fun a b hab => rect_down h (by omega) (by omega)
  rw [univ_prod_univ, cube_ofNorm_iff] at h0
  exact (continuousOn_univ.mp (h0.2.uniformContinuousOn one_pos one_pos le_rfl).continuousOn).comp
    (txCLE 3).symm.continuous

theorem rect_map [SeminormedAddCommGroup F] (L : E →+ F)
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) {f : Ground E} (h : rect m j f r) :
    rect m j (fun t x => L (f t x)) r := by
  have ho : ofNorm.op ofNorm L 1 :=
    ⟨zero_le_one, fun x r hr => by rw [one_mul]; exact (hL x).trans hr⟩
  let L' : (V 3 → E) →+ (V 3 → F) := {
    toFun := fun g x => L (g x)
    map_zero' := funext fun _ => L.map_zero
    map_add' := fun _ _ => funext fun _ => L.map_add .. }
  rw [← one_mul r]
  exact cube_map L' ⟨zero_le_one, fun _ _ => cube_map L ho⟩ h

theorem rect_collect {ι : Type*} [Fintype ι] {f : Ground (ι → E)} (hr : 0 ≤ r)
    (h : ∀ i, rect m j (fun t x => f t x i) r) : rect m j f r := by
  let L (i : ι) : (V 3 → ι → E) →+ (V 3 → E) :=
    ⟨⟨fun g x => g x i, rfl⟩, fun _ _ => rfl⟩
  have hnorm : ofNorm (E := ι → E) = Gauge.pi (fun _ => ofNorm) :=
    Gauge.ext fun x s =>
      ⟨fun h => ⟨(norm_nonneg x).trans h, fun i => (norm_le_pi_norm x i).trans h⟩,
        fun h => (pi_norm_le_iff_of_nonneg h.1).mpr h.2⟩
  have eq : ofNorm.cube m univ =
      Gauge.all (fun i => (ofNorm.cube m univ).pull (L i)) := by
    rw [hnorm]
    exact Gauge.ext fun _ _ => cube_pi_iff
  rw [rect, eq, cube_all]
  exact ⟨hr, fun i => (cube_pull_iff (L i)).mpr (h i)⟩

end

variable {ι : Type*}

/-- Encode. -/
def lift : Ground (ι → ℝ) →ₗ[ℝ] (ι → Wave → ℂ) :=
  LinearMap.pi fun i => analyze.restrictScalars ℝ ∘ₗ
    { toFun := fun f z => ↑(f.uncurry z i)
      map_add' := fun _ _ => funext fun _ => Complex.ofReal_add ..
      map_smul' := fun r f => funext fun z =>
        show (↑(r * f.uncurry z i) : ℂ) = r • (f.uncurry z i : ℂ) by
          rw [Complex.ofReal_mul, Complex.real_smul] }

/-- Decode. -/
def lower : (ι → Wave → ℂ) →ₗ[ℝ] Ground (ι → ℝ) :=
  LinearMap.pi fun t => LinearMap.pi fun x => LinearMap.pi fun i =>
    Complex.reLm ∘ₗ LinearMap.proj (tx t x) ∘ₗ synth.restrictScalars ℝ ∘ₗ LinearMap.proj i

theorem lower_apply (c : ι → Wave → ℂ) (t x i) :
    lower c t x i = (synth (c i) (tx t x)).re := rfl

theorem lower_per (c : ι → Wave → ℂ) : TPer (lower c).uncurry := by
  intro z k
  funext i
  simp only [Ground.uncurry_apply, lower_apply, tx_sp, tper_synth (c i) z k]

theorem lower_rect [Fintype ι] {c : ι → Wave → ℂ} (hr : 0 ≤ r)
    (h : ∀ i, AbsBox m j (c i) r) : rect m j (lower c) (base^(m+j) * r) := by
  have hb := zero_le_one.trans base_one
  exact rect_collect (by positivity) fun i =>
    rect_map Complex.reLm.toAddMonoidHom Complex.abs_re_le_norm (h i).rect_synth

variable {f : Ground (ι → ℝ)} (hc : Continuous f.uncurry) (hp : TPer f.uncurry)

private theorem coordinate_cont (h : Continuous f.uncurry) (i : ι) :
    Continuous (fun z => (f.uncurry z i : ℂ)) :=
  Complex.continuous_ofReal.comp ((continuous_apply i).comp h)

private theorem coordinate_per (h : TPer f.uncurry) (i : ι) :
    TPer (fun z => (f.uncurry z i : ℂ)) := by
  intro z k; simp only [h z k]

include hc hp in
theorem lift_energy [Fintype ι] (h : rect m j f r) (i : ι) :
    Energy m j (lift f i) (2^(m+j) * r) := by
  apply rect_energy (coordinate_cont hc i) (coordinate_per hp i)
  rw [show Ground.curry (fun z => (f.uncurry z i : ℂ)) = fun t x => (f t x i : ℂ) by
    funext t x; simp only [Ground.curry_apply, Ground.uncurry_tx]]
  exact rect_map Complex.ofRealHom.toAddMonoidHom (fun x => (Complex.norm_real x).le)
    (rect_map (Pi.evalAddMonoidHom (fun _ : ι => ℝ) i) (fun x => norm_le_pi_norm x i) h)

include hc hp in
theorem lower_lift (hs : ∀ i, Summable fun k => ‖lift f i k‖) :
    lower (lift f) = f := by
  funext t x i
  have hi : synth (lift f i) = (fun z => (f.uncurry z i : ℂ)) :=
    synth_analyze (coordinate_per hp i) (coordinate_cont hc i) (hs i).of_norm
  simp only [lower_apply, hi, Ground.uncurry_tx, Complex.ofReal_re]

/-! ## Switching clocks -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Stretch time. -/
def stretch (a : ℝ) : (ℝ → E) →ₗ[ℝ] (ℝ → E) where
  toFun f t := f (t * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stretch_apply (a : ℝ) (u : ℝ → E) (t) : stretch a u t = u (t * a) := rfl

theorem stretch_inv {a : ℝ} (ha : a ≠ 0) (u : ℝ → E) :
    stretch a⁻¹ (stretch a u) = u := by
  funext t
  rw [stretch_apply, stretch_apply, inv_mul_cancel_right₀ ha]

def boost (a : ℝ) (j : ℕ) := (2 * max 1 |a|)^j

theorem boost_one (a : ℝ) (j : ℕ) : 1 ≤ boost a j :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))

theorem stretch_cube {p : Gauge E} (hv : p.Valid) (a : ℝ) {u : ℝ → E}
    (h : p.cube j univ u r) :
    p.cube j univ (stretch a u) (boost a j * r) := by
  induction j generalizing u r with
  | zero =>
    rw [boost, pow_zero, one_mul]
    exact cube_zero_iff.mpr ⟨h.1, fun _ _ => cube_apply h (mem_univ _)⟩
  | succ j ih =>
    have hr := le_mul_of_one_le_left h.1 (boost_one a (j+1))
    refine cube_succ_iff.mpr ⟨⟨h.1.trans hr, fun _ _ =>
      hv.mono (cube_apply h (mem_univ _)) hr⟩, fun d t ht hd => ?_⟩
    let z := t * max 1 |a|
    have hz : 0 < z := mul_pos ht.1 (by positivity)
    have hδ : p.cube j univ (fun x => u (x+d*a) - u x) (2 * (r*z)) := by
      rw [two_mul]
      rcases le_total z 1 with hi|hi
      · have hda : ‖d*a‖ ≤ z := by
          rw [norm_mul]
          exact mul_le_mul hd (le_max_right ..) (norm_nonneg _) ht.1.le
        exact (hv.cube ..).mono (cube_mono (cube_delta h hz hi hda)
          (fun _ _ => ⟨mem_univ _, mem_univ _⟩))
          (le_add_of_nonneg_right (mul_nonneg h.1 hz.le))
      · have h' := (hv.cube ..).mono (cube_of_le h (Nat.le_succ _))
          (le_mul_of_one_le_right h.1 hi)
        exact (hv.cube ..).sub (cube_translate h' fun _ _ => mem_univ _) h'
    have eq : boost a (j+1) * r * t = boost a j * (2 * (r*z)) := by
      dsimp only [boost, z]
      rw [pow_succ]
      ring
    rw [eq]
    refine cube_congr (cube_mono (ih hδ) (subset_univ _)) fun x _ => ?_
    simp only [stretch_apply, add_mul]

theorem stretch_rect {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Ground F} (h : rect m j u r) (a : ℝ) :
    rect m j (stretch a u) (boost a j * r) :=
  stretch_cube (ofNorm_valid.cube ..) a h

/-! ## Array codec

Pointwise bounded arrays on the entire frequency lattice. Encode to such
arrays; decode the cut using only a box. All bounded arrays decode to
regular fields (not just cuts of good encodings). At lower levels, a high
power accuracy.
-/

namespace Arrays

variable {p q : ℕ}

/-- Wire weights for isotropic regularity `p`, additional spatial regularity `q`. -/
def cost (p q : ℕ) (k : Wave) := max (rx k ^ q) (rt k ^ p)

theorem cost_pos (p q : ℕ) (k : Wave) : 0 < cost p q k :=
  (pow_pos (rx_pos k) q).trans_le (le_max_left ..)

def record (p q : ℕ) : Ground (ι → ℝ) →ₗ[ℝ] (ι → Wave → ℂ) where
  toFun u i k := cost p q k • lift u i k
  map_add' u v := by funext i k; simp only [map_add, Pi.add_apply, smul_add]
  map_smul' r u := by funext i k; rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_comm]; rfl

def small (a : ι → Wave → ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ i k, ‖a i k‖ ≤ r

include hc hp in
theorem record_small [Fintype ι] (hle : p ≤ q)
    (hx : rect q 0 f r) (ht : rect 0 p f r) :
    small (record p q f) (2^q * r) := by
  have hr := hx.1
  refine ⟨by positivity, fun i k => ?_⟩
  change ‖cost p q k • lift f i k‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (cost_pos ..), cost]
  rcases le_total (rt k ^ p) (rx k ^ q) with h|h
  · rw [max_eq_left h]
    simpa only [wt, pow_zero, mul_one, add_zero] using
      (lift_energy hc hp hx i).one (by positivity) k
  rw [max_eq_right h]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) hr)
  simpa only [wt, pow_zero, one_mul, zero_add] using
    (lift_energy hc hp ht i).one (by positivity) k

def coef (p q : ℕ) : (ι → Wave → ℂ) →ₗ[ℝ] (ι → Wave → ℂ) where
  toFun a i k := (cost p q k)⁻¹ • a i k
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' r a := funext fun i => funext fun k => smul_comm (cost p q k)⁻¹ r (a i k)

theorem coef_record : coef p q (record p q f) = lift f :=
  funext fun i => funext fun k => inv_smul_smul₀ (cost_pos p q k).ne' (lift f i k)

def cut (n : ℕ) : (ι → Wave → ℂ) →ₗ[ℝ] (ι → Wave → ℂ) where
  toFun a i k := if k ∈ box n then a i k else 0
  map_add' _ _ := by funext i k; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext i k; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

theorem cut_apply (n : ℕ) (a : ι → Wave → ℂ) (i k) :
    cut n a i k = if k ∈ box n then a i k else 0 := rfl

def play (p q n : ℕ) : (ι → Wave → ℂ) →ₗ[ℝ] Ground (ι → ℝ) :=
  lower ∘ₗ coef p q ∘ₗ cut n

theorem play_per (p q n : ℕ) (a : ι → Wave → ℂ) :
    TPer (play p q n a).uncurry := lower_per _

theorem play_apply (p q n : ℕ) (a : ι → Wave → ℂ) (t x i) :
    play p q n a t x i =
      (∑ k ∈ box n, osc k (tx t x) * ((cost p q k)⁻¹ • a i k)).re := by
  let c := coef p q (cut n a) i
  have hz {k} (hk : k ∉ box n) : c k = 0 := by
    change (cost p q k)⁻¹ • cut n a i k = _
    rw [cut_apply, ite_eq_right hk, smul_zero]
  have hs : Summable fun k => ‖c k‖ :=
    (hasSum_sum_of_ne_finset_zero (s := box n) fun k hk => by rw [hz hk, norm_zero]).summable
  change (synth c (tx t x)).re = _
  apply congrArg Complex.re
  rw [(hasSum_synth hs.of_norm _).unique (hasSum_sum_of_ne_finset_zero
    (s := box n) fun k hk => by rw [hz hk, mul_zero])]
  refine Finset.sum_congr rfl fun k hk => ?_
  change _ * ((cost p q k)⁻¹ • cut n a i k) = _
  rw [cut_apply, ite_eq_left hk]

def left (k : Wave) := (wt 4 2 k)⁻¹

private theorem sum_left : Summable left := by
  apply (summable_decay (a := -((4 : ℕ) : ℝ)) (b := -((2 : ℕ) : ℝ))
    (by norm_num) (by norm_num)).congr
  intro k
  rw [Real.rpow_neg (rx_pos k).le, Real.rpow_neg (rt_pos k).le,
    Real.rpow_natCast, Real.rpow_natCast, ← mul_inv]
  rfl

def fee := ∑' k, left k

theorem fee_nonneg : 0 ≤ fee := tsum_nonneg fun _ => inv_nonneg.mpr (wt_pos ..).le

def Paid (p q m j : ℕ) := ∀ k, wt (m+4) (j+2) k ≤ cost p q k

private theorem radius_wt (m j : ℕ) (k : Wave) :
    wt m j k ≤ radius k ^ (m+j) := by
  rw [pow_add]
  exact mul_le_mul
    (pow_le_pow_left₀ (rx_pos k).le (le_max_right ..) _)
    (pow_le_pow_left₀ (rt_pos k).le (le_max_left ..) _)
    (pow_nonneg (rt_pos k).le _) (pow_nonneg (radius_pos k).le _)

private theorem budget {d : ℕ} (hle : p ≤ q) (h : m+j+d+6 ≤ p) (k : Wave) :
    wt (m+4) (j+2) k * radius k ^ d ≤ cost p q k := by
  apply (mul_le_mul_of_nonneg_right (radius_wt ..)
    (pow_nonneg (radius_pos k).le _)).trans
  rw [← pow_add]
  apply (pow_le_pow_right₀ (radius_one k) (show m+4+(j+2)+d ≤ p by omega)).trans
  rcases le_total (rt k) (rx k) with hi|hi
  · rw [radius, max_eq_right hi]
    exact (pow_le_pow_right₀ (rx_one k) hle).trans (le_max_left ..)
  rw [radius, max_eq_left hi]
  exact le_max_right ..

theorem paid (hle : p ≤ q) (h : m+j+6 ≤ p) : Paid p q m j := by
  intro k
  simpa only [pow_zero, mul_one] using budget (d := 0) hle h k

theorem paid_extra (hle : q ≤ 2*p) (h : m+2*j+8 ≤ q) : Paid p q m j := by
  intro k
  have hx := (rx_pos k).le
  have ht := (rt_pos k).le
  rw [wt]
  rcases le_total (rt k) (rx k ^ 2) with hi|hi
  · apply le_trans _ (le_max_left ..)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hi _)
      (pow_nonneg hx _)).trans
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (rx_one k) (by omega)
  apply le_trans _ (le_max_right ..)
  apply le_of_sq_le_sq _ (pow_nonneg ht _)
  rw [mul_pow, pow_right_comm (rx k)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hi _)
    (sq_nonneg _)).trans
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ (rt_one k) (by omega)

variable {a : ι → Wave → ℂ}

private theorem abs {i : ι} (hr : 0 ≤ r)
    (h : ∀ k, wt (m+4) (j+2) k * ‖a i k‖ ≤ cost p q k * r) :
    AbsBox m j (coef p q a i) (fee * r) := by
  intro s
  have hs : ∑ k ∈ s, left k ≤ fee :=
    sum_left.sum_le_tsum _ fun _ _ => inv_nonneg.mpr (wt_pos ..).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hs hr)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  change wt m j k * ‖(cost p q k)⁻¹ • a i k‖ ≤ _
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (cost_pos ..), left,
    le_inv_mul_iff₀ (wt_pos ..), mul_left_comm (wt m j k), mul_left_comm,
    inv_mul_le_iff₀ (cost_pos ..), mul_left_comm (wt 4 2 k),
    ← mul_assoc, ← wt_add]
  exact h k

theorem coef_abs (ha : small a r) (paid : Paid p q m j) (i : ι) :
    AbsBox m j (coef p q a i) (fee * r) :=
  abs ha.1 fun k => mul_le_mul (paid k) (ha.2 i k) (norm_nonneg _) (cost_pos ..).le

theorem play_rect [Fintype ι] (ha : small a r) (paid : Paid p q m j) (n : ℕ) :
    rect m j (play p q n a) (base^(m+j) * (fee * r)) := by
  have hc : small (cut n a) r := by
    refine ⟨ha.1, fun i k => ?_⟩
    rw [cut_apply]
    split
    · exact ha.2 i k
    · rw [norm_zero]
      exact ha.1
  exact lower_rect (mul_nonneg fee_nonneg ha.1) (coef_abs hc paid)

include hc hp in
theorem play_error [Fintype ι] (ha : small (record p q f) r)
    (hle : p ≤ q) {d : ℕ} (h : m+j+d+6 ≤ p) (n : ℕ) :
    rect m j (play p q n (record p q f) - f)
      (base^(m+j) * (fee * (r / ((n:ℝ)+1)^d))) := by
  have paid0 := paid hle (show m+j+6 ≤ p by omega)
  let b := record p q f
  have hs (i) : Summable fun k => ‖lift f i k‖ := by
    rw [← coef_record (p := p) (q := q)]
    exact (coef_abs ha paid0 i).sum
  have eq : play p q n b - f = lower (coef p q (cut n b - b)) := by
    rw [map_sub, map_sub, show coef p q b = lift f from coef_record, lower_lift hc hp hs]
    rfl
  rw [eq]
  have hr := ha.1
  apply lower_rect (mul_nonneg fee_nonneg (by positivity))
  intro i
  apply abs (by positivity)
  intro k
  rw [Pi.sub_apply, Pi.sub_apply, cut_apply, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_right_comm]
  have hcost := (cost_pos p q k).le
  split
  · rw [sub_self, norm_zero, mul_zero]
    exact mul_nonneg hcost hr
  rw [zero_sub, norm_neg]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (radius_out ‹_›) d) (wt_pos ..).le).trans
      (budget hle h k)) (ha.2 i k) (norm_nonneg _) hcost

end Arrays

end -- noncomputable section

end -- exposed public

public section
noncomputable section
section

/-! ## Implementation of the Hilbert lens -/

open Ground Micro Set

def decoder (D : Lens) : X →ₗ[ℝ] Lens.TenSheet :=
  stretch D.P⁻¹ ∘ₗ lower ∘ₗ LinearMap.pi (receive D.k D.j)

def encoder (D : Lens) : Lens.TenSheet →ₗ[ℝ] X :=
  send D.k D.j ∘ₗ lift ∘ₗ stretch D.P

@[expose, instance_reducible]
def makeRadio : Radio :=
  ⟨decoder, encoder, price⟩

attribute [local instance] makeRadio

private theorem decoding (D : Lens) (x : X) :
    Per (decoder D x) univ ∧ Function.Periodic (decoder D x) D.P := by
  let u := lower (fun i => receive D.k D.j i x)
  have hu := (tper_uncurry u).mp (lower_per _)
  refine ⟨fun t _ => hu.2 _, fun t => ?_⟩
  change u ((t + D.P) * D.P⁻¹) = _
  by_cases h : D.P = 0
  · rw [show t + D.P = t by rw [h, add_zero]]
    rfl
  · rw [add_mul, mul_inv_cancel₀ h, hu.1]
    rfl

private theorem decode (D : Lens) {a b} {r} {x}
    (h : ∀ i, AbsBox a b (receive D.k D.j i x) (price * r)) :
    Rg a b univ (decoder D x) (D.readFee a b * r) := by
  change Rg _ _ _ _ ((boost D.P⁻¹ b * (base ^ (a+b) * price)) * r)
  rw [mul_assoc, mul_assoc]
  exact stretch_rect (lower_rect (h 0).nonneg h) _

private theorem receive_proj_le {m j : ℕ} {x : X} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, Energy 0 0 (receive m j i x) s)
    (n : ℕ) :
    ‖proj n x‖ ≤ 4 * s * (n+1)^(m+2+(j+1)) := by
  let t := (n+1 : ℝ) ^ (m+2+(j+1))
  have ht : 0 < t := by unfold t; positivity
  rw [mul_assoc]
  apply norm_le_slices (r := s * t) (mul_nonneg hs ht.le)
  intro i f
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i f) (sq_nonneg t))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [wire_proj, wt, pow_zero, pow_zero, one_mul, one_mul]
  split
  · change _ ≤ ‖gain m j k • wire x (i,k)‖ * t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gain_pos ..), mul_right_comm]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [gain, div_mul_eq_mul_div, one_le_div (wt_pos ..)]
    exact (wt_in ‹_› _ _).trans (le_mul_of_one_le_left ht.le (margin_one k))
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) ht.le

private theorem encode (D : Lens) {f r} (hf : D.Good f r) :
    ‖encoder D f‖ ≤ D.writeCost * r ∧
    (∀ n : ℕ, ‖encoder D f - proj n (encoder D f)‖ ≤ D.writeCost * r / Lens.saving n) ∧
    (∀ s, Rg 0 0 univ f s → ∀ n : ℕ,
      ‖proj n (encoder D f)‖ ≤ 4 * s * (n+1)^(D.k+2+(D.j+1))) ∧
    (D.P ≠ 0 → decoder D (encoder D f) = f) := by
  let u : Lens.TenSheet := stretch D.P f
  have per : TPer u.uncurry := by
    refine (tper_uncurry _).mpr ⟨fun t => ?_, fun t => hf.per _ (mem_univ _)⟩
    unfold u
    rw [stretch_apply, add_mul, one_mul, hf.periodic]
    rfl
  have b := stretch_rect hf.rg D.P
  have cont : Continuous u.uncurry := rect_continuous b (by omega) (by omega)
  obtain ⟨eq, le, tail⟩ := sends (lift_energy cont per b) (mul_nonneg (by positivity) b.1)
  have key : (fun i => receive D.k D.j i (encoder D f)) = lift u := funext eq
  rw [Lens.writeCost, mul_assoc, mul_assoc]
  refine ⟨le, tail, fun s hs n => receive_proj_le hs.1 ?_ n, fun hP => ?_⟩
  · intro i
    rw [congrFun key i]
    simpa only [boost, pow_zero, zero_add, one_mul] using
      lift_energy cont per (stretch_rect hs D.P) i
  · have summ (i) : Summable fun k => ‖lift u i k‖ := by
      rw [← key]
      exact (receive_ok _ _ _ _).sum
    change stretch D.P⁻¹ (lower (fun i => receive D.k D.j i (encoder D f))) = f
    rw [key, lower_lift cont per summ]
    exact stretch_inv hP _

theorem makeRadioOK : @RadioOK makeRadio where
  price_nonneg := price_nonneg
  read_per D x := (decoding D x).1
  read_periodic D x := (decoding D x).2
  read_low D x := decode D fun _ => receive_ok _ _ _ _
  read_tail D x n := by
    rw [mul_div_assoc]
    refine decode D fun i => ?_
    rw [← mul_div_assoc]
    exact receive_tail _ _ _ _ _
  read_proj D x n a b := by
    rw [mul_assoc]
    refine decode D fun i => ?_
    rw [← mul_assoc]
    exact receive_box _ _ _ _ _ _ _
  write_le D _ _ hf := (encode D hf).1
  write_tail D _ _ hf := (encode D hf).2.1
  proj_write D _ _ _ hf hs := (encode D hf).2.2.1 _ hs
  read_write D hP _ _ hf := (encode D hf).2.2.2 hP

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Codec.makeRadio SmoothBranching.Stab.Codec.makeRadioOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec
