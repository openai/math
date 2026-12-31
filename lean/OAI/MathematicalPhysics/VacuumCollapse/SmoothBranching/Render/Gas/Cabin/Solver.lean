module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin.Norms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc

/-!
# Characteristics and solution of the brightness transport equation

We use the paced flow on punctured phase space given by
`Damping.GasAPI`, preserving momentum radius.
First part:

* elementary properties including long-time decay `long`;
* comparison for bounded fields (`Barrier`), also on read-out zones;
* characteristic flow calculus and a gluing lemma for constructing
  forced solutions (`patch`).

In the second part we estimate the characteristic flow germs in cylinder
charts, using the flow estimates for the driver. Then carry fields and
forces, including through Duhamel integration. We do this simultaneously
in position, momentum and flow time; thus we can also treat our variable-time
solution in the launch collar. These are tame/weighted ultrapower estimates
(`Band`, `Cost` from `Norms`).

Also prove that on a side-supported subspace, contraction is achieved
for a suitable long time when we use finer resolution in the chart norms.
This permits the fixed-point construction of the solution by the gluing
method. Final conclusions: `Air.solve`, `Air.estimate`, `barrier`.

Part of the treatment of gas transport in V.C1.4–1.5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Damping.Driver (Pt domain)
local notation "Φ" => driver.flow
local notation "J" => driver.J
local notation "pace" => driver.pace
local notation "τ" => driver.w
local notation "belt" => driver.band

section Characteristics
open Real

variable {g : Tensor} {z : Pt} {x : V 4} {p : V 3}
  {U W F : Light} {B : Launch} {t s C D T : ℝ} {k : ℕ}

/-- Evaluate a light field at a point in phase space. -/
abbrev val (U : Light) (z : Pt) : ℝ := U z.1 z.2

/-! ## Section -/

def slice : V 3 →L[ℝ] V 4 :=
  (txCLE 3 : (ℝ × V 3) →L[ℝ] V 4).comp (ContinuousLinearMap.inr ℝ ℝ (V 3))

def spatial : V 4 →L[ℝ] V 3 :=
  (ContinuousLinearMap.snd ℝ ℝ (V 3)).comp (txCLE 3).symm.toContinuousLinearMap

variable {y : V 3}

theorem slice_apply : slice y = tx 0 y := rfl
theorem spatial_apply : spatial x = sp x := rfl

@[simp] theorem slice_time (y) : slice y 0 = 0 := rfl
@[simp] theorem spatial_slice (y) : spatial (slice y) = y := sp_tx 0 y

theorem slice_spatial (h : x 0 = 0) : slice (spatial x) = x := by
  rw [slice_apply, spatial_apply, ← h, tx_sp]

@[simp] theorem slice_rad (y) : rad (slice y) = rad y := by
  rw [slice_apply, rad_tx, zero_pow (by decide), zero_add, Real.sqrt_sq (rad_nonneg _)]

theorem slice_ne : slice y ≠ 0 ↔ y ≠ 0 := by
  rw [← rad_pos_iff, slice_rad, rad_pos_iff]

@[simp] theorem slice_wt (L y) : wt L (slice y) = wt L y := by simp [wt, ell]

/-! ## Flow and decay -/

theorem open_domain : IsOpen domain :=
  isOpen_compl_singleton.prod isOpen_compl_singleton

theorem wide_shell (hx : z.1 ≠ 0) (hp : z.2 ∈ shell) : z ∈ Driver.shell :=
  ⟨hx, le_trans (by norm_num) hp.1, hp.2.trans (by norm_num)⟩

theorem wide_domain (h : z ∈ Driver.shell) : z ∈ domain :=
  ⟨h.1, rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.2.1)⟩

theorem flow_shell (r : driver.Ready g) (hz : z ∈ Driver.shell) (t) :
    Φ g t z ∈ Driver.shell :=
  ⟨(r.flow_mem (wide_domain hz) t).1, by
    rw [mem_ofPred, r.flow_rad (wide_domain hz) t]; exact hz.2⟩

theorem J_back (r : driver.Ready g) (hz : z ∈ domain) (t) :
    (J g t z)⁻¹ = J g (-t) (Φ g t z) :=
  inv_eq_of_mul_eq_one_left (by rw [← r.J_add hz, neg_add_cancel, r.J_zero hz])

theorem J_short (r : driver.Ready g) (c : driver.Control g C)
    (hC : 0 ≤ C) (hz : z ∈ domain) (ht : |t| ≤ T) :
    J g t z ∈ Icc (Real.exp (-(C * T))) (Real.exp (C * T)) := by
  obtain ⟨h, h'⟩ := abs_le.mp ((c.J hz t).trans (mul_le_mul_of_nonneg_left ht hC))
  rw [← exp_le_exp, exp_log (r.J_pos hz t)] at h h'
  exact ⟨h, h'⟩

theorem invJ_short (r : driver.Ready g) (c : driver.Control g C)
    (hC : 0 ≤ C) (hz : z ∈ domain) (ht : |t| ≤ T) :
    (J g t z)⁻¹ ∈ Icc (Real.exp (-(C * T))) (Real.exp (C * T)) := by
  rw [J_back r hz t]
  exact J_short r c hC (r.flow_mem hz t) (by rwa [abs_neg])

variable {L : ℝ}

theorem wt_short (c : driver.Control g C) (hC : 0 ≤ C) (hz : z ∈ domain) (ht : |t| ≤ T) :
    wt L (Φ g t z).1 ≤ wt L z.1 * (1 + C * T) :=
  wt_move L ((c.radial hz t).trans (mul_le_mul_of_nonneg_left ht hC))

def shortLoss (C T : ℝ) : ℝ := Real.exp (C * T) * (1 + C * T)

theorem shortLoss_pos (hC : 0 ≤ C) (hT : 0 ≤ T) : 0 < shortLoss C T := by
  unfold shortLoss; positivity

theorem short (r : driver.Ready g) (c : driver.Control g C) (hC : 0 ≤ C)
    (hz : z ∈ domain) (ht : |t| ≤ T) :
    (J g t z)⁻¹ * wt L (Φ g t z).1 ≤ shortLoss C T * wt L z.1 :=
  (mul_le_mul (invJ_short r c hC hz ht).2 (wt_short c hC hz ht)
    (wt_pos ..).le (exp_pos _).le).trans_eq (by unfold shortLoss; ac_rfl)

def growth (k : ℕ) (D T : ℝ) : ℝ := Real.exp (D + T / (k + 5))

theorem growth_ge (k) (hD : 0 ≤ D) (hT : 0 ≤ T) : 1 ≤ growth k D T :=
  one_le_exp_iff.mpr (by positivity)

/-- Long-step estimate, including the losses at order `k`. -/
def Decay (k : ℕ) (D T : ℝ) (g : Tensor) : Prop :=
  ∀ ⦃z : Pt⦄, z ∈ Driver.shell → ∀ ⦃t : ℝ⦄, |t| = T → 0 ≤ -t * (Φ g t z).1 0 → ∀ L,
    (2 ^ k * k.factorial * growth k D T ^ k) *
      (J g t z)⁻¹ * wt L (Φ g t z).1 ≤ (1 / 2) * wt L z.1

private theorem exponent (r : driver.Ready g) (c : driver.Control g C)
    (s : driver.Slow g k D) (hz : z ∈ Driver.shell) (ht : |t| = T)
    (ho : 0 ≤ -t * (Φ g t z).1 0) :
    growth k D T ^ k * (J g t z)⁻¹ ≤ Real.exp (k * D + D + 2 * C) * Real.exp (-T) := by
  rw [J_back r (wide_domain hz)]
  have hy := flow_shell r hz t
  have hj := (abs_le.mp (s.J hy (-t))).2
  have hc := (abs_le.mp (c.outward (wide_domain hy) (-t) ho)).1
  rw [abs_neg, ht] at hj hc
  rw [growth, ← exp_nat_mul, ← exp_log (r.J_pos (wide_domain hy) (-t)),
    ← exp_add, ← exp_add, exp_le_exp]
  have hT : 0 ≤ T := ht ▸ abs_nonneg _
  have hq : (k + 5) * (T / (k + 5 : ℝ)) = T := mul_div_cancel₀ T (by positivity)
  have hp : 0 ≤ T / (k + 5 : ℝ) := by positivity
  rw [mul_div_assoc] at hj
  linarith only [hj, hc, hq, hp]

theorem long (k : ℕ) (hC : 0 ≤ C) (D : ℝ) :
    ∃ T > 0, ∀ g, driver.Ready g → driver.Control g C → driver.Slow g k D →
      Decay k D T g := by
  let A : ℝ := 2 ^ k * k.factorial
  let E := Real.exp (k * D + D + 2 * C)
  have ht : Tendsto (fun t => (A * E) * ((1 + C * t) * Real.exp (-t))) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, pow_one, mul_assoc, mul_zero, add_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.add
        ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C)).const_mul (A*E)
  obtain ⟨T, hT, hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨T, hT, fun g r c s z hz t ht ho L => ?_⟩
  rw [mul_assoc _ _ (J g t z)⁻¹]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (exponent r c s hz ht ho) (by positivity))
    (wt_short c hC (wide_domain hz) ht.le) (wt_pos ..).le (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv.le (wt_pos ..).le)
  exact le_of_eq (by dsimp only [A, E]; ac_rfl)

/-! ## Carrying a field along the flow

Time `t` here is in the pullback direction: positive `t` looks at the
field in the future. The derivative gives transport.
-/

open Classical in
def clip (f : Pt → ℝ) : Light :=
  fun x p => if (x, p) ∈ domain then f (x, p) else 0

theorem val_clip (hz : z ∈ domain) (f) : val (clip f) z = f z := ite_eq_left hz

theorem no_clip (hz : z ∉ domain) (f) : val (clip f) z = 0 := ite_eq_right hz

def carry (g : Tensor) (t : ℝ) (U : Light) : Light :=
  clip fun z => (J g t z)⁻¹ * val U (Φ g t z)

theorem carry_at (hz : z ∈ domain) :
    val (carry g t U) z = (J g t z)⁻¹ * val U (Φ g t z) := val_clip hz _

theorem carry_start (r : driver.Ready g) (hz : z ∈ domain) :
    val (carry g 0 U) z = val U z := by
  rw [carry_at hz, r.J_zero hz, r.flow_zero hz, inv_one, one_mul]

/-- Paced transport. -/
def adv (g : Tensor) (U : Light) (z : Pt) : ℝ :=
  pace g z * transport (met g) U z.1 z.2

theorem adv_eq :
    adv g U z = fderiv ℝ (val U) z (driver.field g z) -
      pace g z * Driver.rate g z * val U z := by
  rw [Driver.field, map_smul, smul_eq_mul, adv, transport, mul_sub, ← mul_assoc]
  rfl

theorem deriv_carry (r : driver.Ready g) (hz : z ∈ domain)
    (hu : DifferentiableAt ℝ (val U) (Φ g t z)) :
    HasDerivAt (fun s => val (carry g s U) z) ((J g t z)⁻¹ * adv g U (Φ g t z)) t := by
  simp_rw [carry_at hz]
  have hj := (r.J_pos hz t).ne'
  have du := hu.hasFDerivAt.comp_hasDerivAt t (r.flow_deriv hz t)
  have dj := (r.J_deriv hz t).inv hj
  suffices (J g t z)⁻¹ * adv g U (Φ g t z) =
      (-(pace g (Φ g t z) * Driver.rate g (Φ g t z) * J g t z) / (J g t z)^2)
        * val U (Φ g t z)
        + (J g t z)⁻¹ * fderiv ℝ (val U) (Φ g t z) (driver.field g (Φ g t z)) by
    rw [this]
    exact dj.mul du
  rw [adv_eq]
  field_simp
  ring

/-! ## Reading in a zone -/

variable {S : Set (V 4)}

def Deck (S : Set (V 4)) (z : Pt) : Prop := z.1 ∈ S ∧ rad z.2 = 1

theorem Deck.wide (h : Deck S z) (hS : S ⊆ X) : z ∈ Driver.shell :=
  ⟨hS h.1, by rw [mem_ofPred, h.2]; constructor <;> norm_num⟩

private theorem back (r : driver.Ready g) (h : ReadZone g S)
    (hz : Deck S z) (ht : t ≤ 0) : (Φ g t z).1 ∈ S := by
  have hd := wide_domain (hz.wide h.subset)
  rcases h with rfl | ⟨a, rfl, -, h⟩
  · exact (r.flow_mem hd t).1
  refine ⟨(r.flow_mem hd t).1, lt_of_not_ge fun he => hz.1.2.not_ge ?_⟩
  rw [← r.flow_zero hd]
  refine image_le_of_deriv_right_lt_deriv_boundary (B := fun s => lat (Φ g s z).1)
    (B' := fun s => fderiv ℝ lat (Φ g s z).1 (driver.field g (Φ g s z)).1)
    continuousOn_const (fun s _ => (hasDerivAt_const s a).hasDerivWithinAt)
    he (fun s => ?_) (fun s _ e => ?_) (right_mem_Icc.mpr ht)
  · exact ((contDiffAt_lat (k := 1) (r.flow_mem hd s).1).differentiableAt (by simp)
      ).hasFDerivAt.comp_hasDerivAt s (hasFDerivAt_fst.comp_hasDerivAt s (r.flow_deriv hd s))
  · rw [Driver.field, Prod.smul_fst, map_smul, smul_eq_mul]
    refine mul_pos (r.pace_pos (r.flow_mem hd s)) ?_
    simp only [Driver.raw, map_smul, smul_eq_mul]
    exact mul_pos (rad_pos_iff.mpr (r.flow_mem hd s).1)
      (h _ (r.flow_mem hd s).1 e.symm _ ((r.flow_rad hd s).trans hz.2))

theorem nonpos_iff [GasAPI] (hx : x ∈ X) : τ x ≤ 0 ↔ x 0 ≤ 0 := by
  rw [← not_lt, driver_sound.w_pos hx, not_lt]

theorem nonneg_iff [GasAPI] (hx : x ∈ X) : 0 ≤ τ x ↔ 0 ≤ x 0 := by
  simp only [le_iff_lt_or_eq, driver_sound.w_pos hx, eq_comm (a := (0 : ℝ)), driver_sound.w_zero hx]

private theorem in_zone (h : ReadZone g S) (hx : x ∈ X) (ht : x 0 ≤ 0) : x ∈ S := by
  rcases h with rfl | ⟨a, rfl, ha, -⟩
  · exact hx
  · exact ⟨hx, (div_nonpos_of_nonpos_of_nonneg ht (rad_nonneg x)).trans_lt ha⟩

/-- Follow the characteristic in the direction towards the launch section. -/
theorem leg [GasAPI] (r : driver.Ready g) (h : ReadZone g S)
    (hz : Deck S z) (hT : 0 ≤ T) :
    ∃ t, |t| ≤ T ∧ (∀ s ∈ uIcc 0 t, Deck S (Φ g s z)) ∧
      ((Φ g t z).1 0 = 0 ∨ |t| = T ∧ 0 ≤ -t * (Φ g t z).1 0) := by
  have hd := wide_domain (hz.wide h.subset)
  let f s := (Φ g s z).1 0
  have c : Continuous f :=
    (continuous_apply 0).comp (continuous_iff_continuousAt.mpr fun s =>
      (r.flow_deriv hd s).continuousAt.fst)
  rcases le_total 0 (f 0) with h₀ | h₀
  · have hT' := neg_nonpos.mpr hT
    have hb (t) (ht : t ≤ 0) : ∀ s ∈ uIcc 0 t, Deck S (Φ g s z) := by
      rw [uIcc_of_ge ht]
      exact fun s hs => ⟨back r h hz hs.2, (r.flow_rad hd s).trans hz.2⟩
    rcases le_total 0 (f (-T)) with h₁ | h₁
    · have e : |-T| = T := by rw [abs_neg, abs_of_nonneg hT]
      exact ⟨_, e.le, hb _ hT', .inr ⟨e, mul_nonneg (neg_nonneg.mpr hT') h₁⟩⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT' c.continuousOn ⟨h₁, h₀⟩
    exact ⟨t, abs_le.mpr ⟨ht.1, ht.2.trans hT⟩, hb _ ht.2, .inl he⟩
  · have hb (t) (ht : 0 ≤ t) (hf : f t ≤ 0) : ∀ s ∈ uIcc 0 t, Deck S (Φ g s z) := by
      rw [uIcc_of_le ht]
      intro s hs
      refine ⟨in_zone h (r.flow_mem hd s).1 ?_, (r.flow_rad hd s).trans hz.2⟩
      exact (nonpos_iff (r.flow_mem hd s).1).mp ((driver_sound.mono_w r hd hs.2).trans
        ((nonpos_iff (r.flow_mem hd t).1).mpr hf))
    rcases le_total (f T) 0 with h₁ | h₁
    · exact ⟨_, (abs_of_nonneg hT).le, hb _ hT h₁, .inr ⟨abs_of_nonneg hT,
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hT) h₁⟩⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT c.continuousOn ⟨h₀, h₁⟩
    exact ⟨t, (abs_of_nonneg ht.1).trans_le ht.2, hb _ ht.1 he.le, .inl he⟩

/-! ## Comparison -/

/-- Comparison estimate for bounded solutions, including with weights.
Only consults a read-out zone and unit momenta. -/
structure Barrier (g : Tensor) (A : ℝ) : Prop where
  pos : 0 < A
  compare ⦃S B B' F F' U W⦄ : ReadZone g S → SolOn g S B F U → SolOn g S B' F' W →
    ∀ (L : ℝ) ⦃ε : ℝ⦄, 0 ≤ ε →
    (∀ y, y ≠ 0 → ∀ p, rad p = 1 → B y p - B' y p ≤ ε * wt L y) →
    (∀ x ∈ S, ∀ p, rad p = 1 → |F x p - F' x p| ≤ ε * wt L x) →
    ∀ x ∈ S, ∀ p, rad p = 1 → U x p - W x p ≤ A * ε * wt L x

variable {ε : ℝ} {B' : Launch} {F' : Light}

private theorem absorb {ι : Type} {P : ι → Prop} {u w : ι → ℝ} {a : ℝ}
    (hw : ∀ i, 1 ≤ w i) (ha : 0 ≤ a) (hu : ∃ R, ∀ i, P i → u i ≤ R)
    (h : ∀ R, 0 ≤ R → (∀ i, P i → u i ≤ R * w i) →
      ∀ i, P i → u i ≤ (a + R * (1/2)) * w i) :
    ∀ i, P i → u i ≤ (2*a) * w i := by
  let s := {R : ℝ | 0 ≤ R ∧ ∀ i, P i → u i ≤ R * w i}
  have sn : s.Nonempty :=
    let ⟨R, hR⟩ := hu
    ⟨max R 0, le_max_right .., fun i hi => (hR _ hi).trans ((le_max_left ..).trans
      (le_mul_of_one_le_right (le_max_right ..) (hw i)))⟩
  have wp (i) := zero_lt_one.trans_le (hw i)
  have hm : sInf s ∈ s :=
    ⟨le_csInf sn (fun _ hr => hr.1), fun i hi =>
      (div_le_iff₀ (wp i)).mp (le_csInf sn (fun _ hr => (div_le_iff₀ (wp i)).mpr (hr.2 i hi)))⟩
  have hb : sInf s ≤ a + sInf s * (1/2) :=
    csInf_le ⟨0, fun _ hr => hr.1⟩
      ⟨add_nonneg ha (mul_nonneg hm.1 (by norm_num)), h _ hm.1 hm.2⟩
  exact fun i hi => (hm.2 i hi).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb]) (wp i).le)

private theorem mvt {f d : ℝ → ℝ} (ht : |t| ≤ T) (hC : 0 ≤ C)
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt f (d s) s)
    (hb : ∀ s ∈ uIcc 0 t, |d s| ≤ C) : f 0 ≤ C * T + f t := by
  have h := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) hb right_mem_uIcc left_mem_uIcc
  rw [zero_sub, norm_neg, norm_eq_abs, norm_eq_abs] at h
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    (h.trans (mul_le_mul_of_nonneg_left ht hC)))

private theorem leg_compare (r : driver.Ready g) (c : driver.Control g C) (hC : 0 ≤ C)
    (hu : SolOn g S B F U) (hw : SolOn g S B' F' W) (he : 0 ≤ ε)
    (hf : ∀ x ∈ S, ∀ p, rad p = 1 → |F x p - F' x p| ≤ ε * wt L x)
    (hz : z ∈ domain) (ht : |t| ≤ T) (hs : ∀ s ∈ uIcc 0 t, Deck S (Φ g s z)) :
    val U z - val W z ≤ C * ε * (shortLoss C T * wt L z.1) * T +
      (J g t z)⁻¹ * (val U (Φ g t z) - val W (Φ g t z)) := by
  let d s := (J g s z)⁻¹ * (pace g (Φ g s z) * (val F (Φ g s z) - val F' (Φ g s z)))
  have hT := (abs_nonneg _).trans ht
  rw [← carry_start r hz (U := U), ← carry_start r hz (U := W),
    mul_sub, ← carry_at hz, ← carry_at hz]
  refine mvt (f := fun s => val (carry g s U) z - val (carry g s W) z) (d := d) ht
    (mul_nonneg (mul_nonneg hC he) (mul_nonneg (shortLoss_pos hC hT).le (wt_pos ..).le)) ?_ ?_
  · intro s hm
    obtain ⟨hx, hp⟩ := hs s hm
    have a := deriv_carry r hz (hu.diff _ hx _ hp)
    have b := deriv_carry r hz (hw.diff _ hx _ hp)
    rw [adv, hu.forced _ _ hx hp] at a
    rw [adv, hw.forced _ _ hx hp] at b
    unfold d
    rw [mul_sub, mul_sub]
    exact a.sub b
  · intro s hm
    obtain ⟨hx, hp⟩ := hs s hm
    have hy := r.flow_mem hz s
    have hj := (inv_pos.mpr (r.J_pos hz s))
    have ht' : |s| ≤ T := abs_le.mpr
      (uIcc_subset_Icc ⟨neg_nonpos.mpr hT, hT⟩ (abs_le.mp ht) hm)
    unfold d
    rw [abs_mul, abs_mul, abs_of_pos hj, abs_of_pos (r.pace_pos hy)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (c.pace hy).2 (hf _ hx _ hp)
      (abs_nonneg _) hC) hj.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (short r c hC hz ht') (mul_nonneg hC he))
    exact le_of_eq (by ac_rfl)

private theorem trace_le (hu : SolOn g S B F U) (hw : SolOn g S B' F' W)
    (hb : ∀ y, y ≠ 0 → ∀ p, rad p = 1 → B y p - B' y p ≤ ε * wt L y)
    (hz : Deck S z) (hx : z.1 ≠ 0) (hs : z.1 0 = 0) :
    val U z - val W z ≤ ε * wt L z.1 := by
  have e := slice_spatial hs
  have h : tx 0 (spatial z.1) ∈ S := (e.symm ▸ hz.1 : slice _ ∈ S)
  rw [val, val, ← e, slice_wt, slice_apply, hu.trace _ _ h hz.2, hw.trace _ _ h hz.2]
  exact hb _ (slice_ne.mp (by rwa [e])) _ hz.2

private theorem end_bound {w v j d q R : ℝ}
    (hw : 0 < w) (hj : 0 < j) (hq : 0 < q) (he : 0 ≤ ε) (hR : 0 ≤ R)
    (hs : j * v ≤ q * w) (hd : d ≤ R * v)
    (h : d ≤ ε * v ∨ j * v ≤ 1/2 * w) :
    C * ε * (q * w) * T + j * d ≤
      ((q * (C * T + 1)) * ε + R * (1/2)) * w := by
  suffices j * d ≤ ε * (q * w) + R * (1/2 * w) by
    rw [add_mul, mul_add, add_mul, add_mul, add_assoc]
    exact add_le_add (le_of_eq (by ac_rfl)) (this.trans_eq (by rw [mul_one]; ac_rfl))
  rcases h with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left h hj.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs he
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul_of_nonneg_left hd hj.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hR

private theorem comparison [GasAPI] (r : driver.Ready g) (c : driver.Control g C)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hd : Decay 0 D T g) :
    Barrier g (2 * (shortLoss C T * (C*T + 1))) := by
  have hq := shortLoss_pos hC hT
  refine ⟨by positivity, ?_⟩
  intro S B B' F F' U W h hu hw L ε he hb hf x hx p hp
  rw [mul_assoc 2]
  refine absorb (P := Deck S) (u := fun z => val U z - val W z)
    (fun z => wt_ge L z.1) (by positivity) ?_ ?_ (x, p) ⟨hx, hp⟩
  · obtain ⟨r, hr⟩ := hu.bounded
    obtain ⟨s, hs⟩ := hw.bounded
    exact ⟨r+s, fun z hz => (le_abs_self _).trans ((abs_sub _ _).trans
      (add_le_add (hr _ hz.1 _ hz.2) (hs _ hz.1 _ hz.2)))⟩
  intro R hR hu' z hz
  have hz' := wide_domain (hz.wide h.subset)
  obtain ⟨t, ht, hs, he'⟩ := leg r h hz hT
  have hy := hs t right_mem_uIcc
  refine (leg_compare r c hC hu hw he hf hz' ht hs).trans (end_bound
    (wt_pos ..) (inv_pos.mpr (r.J_pos hz' t)) hq he hR (short r c hC hz' ht) (hu' _ hy) ?_)
  rcases he' with hl | ⟨ht', ho⟩
  · exact .inl (trace_le hu hw hb hy (h.subset hy.1) hl)
  · exact .inr (by simpa using hd (hz.wide h.subset) ht' ho L)

theorem barrier [GasAPI] {g : Hy Tensor} (hm : Modeled (Gentle k) g) :
    ∃ A : ℝ, Ev (Barrier g A) := by
  have hb := modeled_base hm
  obtain ⟨C, hC, c⟩ := driver_sound.control hb
  obtain ⟨D, -, d⟩ := driver_sound.slow (lower_modeled hm (Nat.zero_le _))
  obtain ⟨T, hT, t⟩ := long 0 hC.le D
  have r := driver_sound.ready hb
  exact ⟨_, filter_all _ => comparison ¡r ¡c hC.le hT.le (t _ ¡r ¡c ¡d)⟩

/-! ### Consequences of comparison -/

theorem profile_le {u : V 3 → ℝ} (h : Profile 2 u) (hC : 0 ≤ C)
    (hb : ∀ p, rad p = 1 → |u p| ≤ C) (p) : |u p| ≤ C := by
  by_cases hp : p = 0
  · rwa [hp, h.apply_zero (by decide), abs_zero]
  rw [h p, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (chi_nonneg _) (chi_le_one _))
    ).trans (hb _ (rad_dir hp))

namespace Barrier
variable {A : ℝ} (h : Barrier g A)
include h

theorem estimate (hs : ReadZone g S) (hu : SolOn g S B F U) (hw : SolOn g S B' F' W)
    (L) (he : 0 ≤ ε)
    (hb : ∀ y, y ≠ 0 → ∀ p, rad p = 1 → |B y p - B' y p| ≤ ε * wt L y)
    (hf : ∀ x ∈ S, ∀ p, rad p = 1 → |F x p - F' x p| ≤ ε * wt L x) :
    ∀ x ∈ S, ∀ p, rad p = 1 → |U x p - W x p| ≤ A * ε * wt L x := by
  intro x hx p hp
  rw [abs_sub_le_iff]
  refine ⟨h.compare hs hu hw L he (fun y hy q hq => (le_abs_self _).trans (hb y hy q hq))
      hf x hx p hp,
    h.compare hs hw hu L he ?_ ?_ x hx p hp⟩
  all_goals intro y hy q hq
  · exact (abs_sub_le_iff.mp (hb y hy q hq)).2
  · rw [abs_sub_comm]; exact hf _ hy _ hq

theorem unique_zone (hs : ReadZone g S) (hu : SolOn g S B F U) (hw : SolOn g S B F W) :
    ∀ x ∈ S, ∀ p, rad p = 1 → U x p = W x p := by
  intro x hx p hp
  apply sub_eq_zero.mp
  simpa using h.estimate hs hu hw 0 (ε := 0) le_rfl
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) x hx p hp

theorem unique (hu : SolWith g B F U) (hw : SolWith g B F W) : U = W := by
  funext x
  by_cases hx : x = 0
  · rw [hx, hu.phase.at_zero, hw.phase.at_zero]
  exact (hu.phase.profile x).ext (hw.phase.profile x) (by decide) (h.unique_zone (.inl rfl)
    (hu.solOn le_rfl) (hw.solOn le_rfl) x hx)

theorem forced (hu : SolWith g B F U) (L) (he : 0 ≤ ε)
    (hb : ∀ y, y ≠ 0 → ∀ p, rad p = 1 → |B y p| ≤ ε * wt L y)
    (hf : ∀ x ∈ X, ∀ p, rad p = 1 → |F x p| ≤ ε * wt L x) :
    ∀ x ∈ X, ∀ p, |U x p| ≤ A * ε * wt L x := by
  intro x hx
  apply profile_le (hu.phase.profile x) (mul_nonneg (mul_nonneg h.pos.le he) (wt_pos ..).le)
  have q := h.estimate (.inl rfl) (hu.solOn le_rfl) ((SolWith.zero g).solOn le_rfl) L he
  simp only [Pi.zero_apply, sub_zero] at q
  exact q hb hf x hx

theorem nonneg (hu : Sol g B U) (hb : ∀ y p, 0 ≤ B y p) (x p) : 0 ≤ U x p := by
  by_cases hx : x = 0
  · rw [hx, hu.phase.at_zero]; exact le_rfl
  by_cases hp : p = 0
  · rw [hp, (hu.phase.profile x).apply_zero (by decide)]
  rw [hu.phase.profile x p]
  refine mul_nonneg (sq_nonneg _) ?_
  simpa using h.compare (.inl rfl) ((SolWith.zero g).solOn le_rfl) (hu.solOn le_rfl) 0
    (ε := 0) le_rfl (fun y _ q _ => by simpa using hb y q) (fun _ _ _ _ => by simp)
    x hx _ (rad_dir hp)

theorem stable (hu : Sol g B U) (hw : Approx g B W ε) (hx : x ≠ 0) :
    ∀ p, |W x p - U x p| ≤ A * ε := by
  apply profile_le ((hw.profile _ hx).sub (hu.phase.profile x)) (mul_nonneg h.pos.le hw.nonneg)
  have hs : SolOn g X (fun y => W (slice y)) (transport (met g) W) W :=
    ⟨fun _ hx _ => hw.diff _ _ hx, hw.bounded, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  simpa using h.estimate (.inl rfl) hs (hu.solOn le_rfl) 0 hw.nonneg
    (fun _ hy _ hp => by rw [wt_zero, mul_one]; exact hw.trace _ _ hy hp)
    (fun x hx p hp => by simpa using hw.transport x p hx hp) x hx

end Barrier

/-! ## The affine action -/

open MeasureTheory

/-- Duhamel flow. -/
def ride (g : Tensor) (F : Light) (t : ℝ) (U : Light) : Light :=
  fun x p => carry g t U x p - ∫ s in 0..t, carry g s F x p

theorem ride_val : val (ride g F t U) z =
    val (carry g t U) z - ∫ s in 0..t, val (carry g s F) z := rfl

theorem ride_frac : val (ride g F t U) z =
    val (carry g t U) z - t * ∫ r in Icc (0 : ℝ) 1, val (carry g (t*r) F) z := by
  rw [ride_val, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left (fun s => val (carry g s F) z),
    mul_zero, mul_one]

theorem ride_out (hz : z ∉ domain) : val (ride g F t U) z = 0 := by
  simp [ride_val, carry, no_clip hz]

theorem ride_sub : ride g F t U - ride g F t W = carry g t (U - W) := by
  funext x p
  change val (ride g F t U) (x, p) - val (ride g F t W) (x, p) = val _ (x, p)
  rw [ride_val, ride_val, sub_sub_sub_cancel_right]
  by_cases h : (x, p) ∈ domain
  · rw [carry_at h, carry_at h, carry_at h, ← mul_sub]; rfl
  · simp [carry, no_clip h]

theorem ride_start (r : driver.Ready g) (hz : z ∈ domain) :
    val (ride g F 0 U) z = val U z := by simp [ride_val, carry_start r hz]

def Audible (F : Light) : Prop := ∀ z ∈ domain, ContinuousAt (val F) z

theorem audible (h : (phaseGauge 2 k).mem F) : Audible F :=
  let ⟨_, h⟩ := h
  fun _ hz => (h.1.contDiffAt hz.1).continuousAt

theorem carry_cont (r : driver.Ready g) (hz : z ∈ domain) (hf : Audible F) :
    Continuous (fun t => val (carry g t F) z) := by
  simp_rw [carry_at hz]
  exact continuous_iff_continuousAt.mpr fun t =>
    ((r.J_deriv hz t).continuousAt.inv₀ (r.J_pos hz t).ne').mul
      ((hf _ (r.flow_mem hz t)).comp (f := fun t => Φ g t z)
        (r.flow_deriv hz t).continuousAt)

theorem carry_add (r : driver.Ready g) (hz : z ∈ domain) :
    val (carry g (t+s) U) z = (J g t z)⁻¹ * val (carry g s U) (Φ g t z) := by
  rw [add_comm t s, carry_at hz, carry_at (r.flow_mem hz t), r.J_add hz, r.flow_add hz,
    mul_inv_rev, mul_assoc]

/-- Composition, pointwise form allowing variable inner time. -/
theorem ride_again (r : driver.Ready g) (hz : z ∈ domain) (hf : Audible F)
    (hw : val W (Φ g t z) = val (ride g F s U) (Φ g t z)) :
    val (ride g F t W) z = val (ride g F (t+s) U) z := by
  have hc := carry_cont r hz hf
  have he := intervalIntegral.integral_comp_add_left (a := 0) (b := s)
    (fun v => val (carry g v F) z) t
  simp_rw [carry_add r hz] at he
  rw [intervalIntegral.integral_const_mul, add_zero] at he
  rw [ride_val, ride_val, carry_at hz, carry_add r hz, hw, ride_val, mul_sub, he,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t (t+s)), sub_sub, add_comm]

theorem ride_add (r : driver.Ready g) (hf : Audible F) :
    ride g F t (ride g F s U) = ride g F (t+s) U := by
  funext x p
  change val _ (x, p) = val _ (x, p)
  by_cases h : (x, p) ∈ domain
  · exact ride_again r h hf rfl
  · rw [ride_out h, ride_out h]

theorem ride_comm (r : driver.Ready g) (hf : Audible F) :
    ride g F t (ride g F s U) = ride g F s (ride g F t U) := by
  rw [ride_add r hf, ride_add r hf, add_comm]

def Emits (g : Tensor) (U : Light) (z : Pt) (d : ℝ) : Prop :=
  HasDerivAt (fun t => val (carry g t U) z) d 0

theorem emit_of_local (r : driver.Ready g) (hz : z ∈ domain) (hf : Audible F)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), val (ride g F t U) z = val U z) :
    Emits g U z (val F z) := by
  have hc := carry_cont r hz hf
  have di := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [carry_start r hz] at di
  exact (di.const_add (val U z)).congr_of_eventuallyEq (he.mono fun _ h => sub_eq_iff_eq_add.mp h)

def Advances (g : Tensor) (F U : Light) : Prop :=
  ∀ z ∈ domain, Emits g U z (val F z)

theorem phase_diff (hk : 1 ≤ k) (hu : (phaseGauge 2 k).mem U) (hz : z ∈ domain) :
    DifferentiableAt ℝ (val U) z :=
  let ⟨_, hu⟩ := phase_mem_lower hu hk
  (hu.1.contDiffAt hz.1).differentiableAt (by simp)

variable {σ : ℝ}

/-- A unique fixed point of the affine action for one time gives
a solution, provided the space condition also holds after applying
the action for short times in one direction. -/
theorem adv_of_fixed (r : driver.Ready g) (hf : Audible F) (he : ride g F T U = U)
    (hq : ∀ W, PhaseSpace k S W → ride g F T W = W → W = U)
    (hs : ∀ t : ℝ, |t| ≤ 1 → σ * t ≤ 0 → PhaseSpace k S (ride g F t U)) :
    Advances g F U := by
  have h (t) (ht : |t| ≤ 1) (hn : σ*t ≤ 0) : ride g F t U = U :=
    hq _ (hs _ ht hn) (by rw [ride_comm r hf, he])
  intro z hz
  apply emit_of_local r hz hf
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos zero_lt_one) zero_lt_one] with t ht
  rcases le_total (σ*t) 0 with hn|hn
  · rw [h _ (abs_le.mpr ht) hn]
  · rw [← ride_start (F := F) (U := U) r hz, ← add_neg_cancel t, ← ride_add r hf,
      h (-t) (by rw [abs_neg]; exact abs_le.mpr ht) (by rwa [mul_neg, neg_nonpos])]

/-! ### Preservation of profile -/

def paced (g : Tensor) (F : Light) : Light :=
  clip fun z => pace g z * val F z

def facing (z : Pt) : Pt := (z.1, dir z.2)

theorem facing_domain (hz : z ∈ domain) : facing z ∈ domain :=
  ⟨hz.1, dir_eq_zero.not.mpr hz.2⟩

theorem Shape.out (h : Shape 2 U) (hz : z ∉ domain) : val U z = 0 := by
  unfold val
  by_cases hx : z.1 = 0
  · rw [hx, h.at_zero]; rfl
  rw [show z.2 = 0 from not_ne_iff.mp fun hp => hz ⟨hx, hp⟩]
  exact (h.profile _).apply_zero (by decide)

theorem Shape.in_dir (h : Shape 2 U) (z) :
    val U z = chi (rad z.2)^2 * val U (facing z) := h.profile _ _

theorem shape_in_dir (h : ∀ z ∈ domain, val U z = chi (rad z.2)^2 * val U (facing z))
    (hz : ∀ z, z ∉ domain → val U z = 0) : Shape 2 U := by
  refine .mk' (funext fun p => hz (0, p) (fun h => h.1 rfl)) (fun x hx p => ?_)
  by_cases hp : p = 0
  · subst p
    simpa [val] using hz (x, 0) (fun h => h.2 rfl)
  · exact h (x, p) ⟨hx, hp⟩

theorem facing_eq : facing z = Driver.scaleP (rad z.2)⁻¹ z := rfl

theorem shape_paced (r : driver.Ready g) (hf : Shape 2 F) : Shape 2 (paced g F) := by
  refine shape_in_dir (fun z hz => ?_) (fun _ hz => no_clip hz _)
  rw [paced, val_clip hz, val_clip (facing_domain hz), hf.in_dir z, mul_left_comm, facing_eq,
    r.pace_scaleP hz (inv_pos.mpr (rad_pos_iff.mpr hz.2))]

theorem shape_carry (r : driver.Ready g) (hu : Shape 2 U) (t) :
    Shape 2 (carry g t U) := by
  refine shape_in_dir (fun z hz => ?_) (fun _ hz => no_clip hz _)
  have hp := inv_pos.mpr (rad_pos_iff.mpr hz.2)
  rw [carry_at hz, carry_at (facing_domain hz), facing_eq, r.flow_scaleP hz hp,
    r.J_scaleP hz hp, hu.in_dir (Φ g t z), facing_eq, r.flow_rad hz t, mul_left_comm]

theorem shape_ride (r : driver.Ready g) (hf : Shape 2 F) (hu : Shape 2 U) (t) :
    Shape 2 (ride g F t U) := by
  refine shape_in_dir (fun z _ => ?_) (fun _ hz => ride_out hz)
  rw [ride_val, ride_val, mul_sub, ← (shape_carry r hu t).in_dir z,
    ← intervalIntegral.integral_const_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun s _ => (shape_carry r hf s).in_dir z)

/-! ### Side support -/

def Side (σ : ℝ) := σ = 1 ∨ σ = -1

theorem Side.abs (h : Side σ) : |σ| = 1 := by rcases h with rfl|rfl <;> simp

/-- Opposite half, where a side-supported field is zero. -/
def opp (σ : ℝ) : Set (V 4) := {x | σ * x 0 ≤ 0}

theorem opp_iff [GasAPI] (h : Side σ) (hx : x ∈ X) : x ∈ opp σ ↔ σ * τ x ≤ 0 := by
  rcases h with rfl|rfl
  · simpa [opp] using (nonpos_iff hx).symm
  · simpa [opp] using (nonneg_iff hx).symm

theorem opp_flow [GasAPI] (r : driver.Ready g) (h : Side σ) (ht : σ * t ≤ 0)
    (hz : z ∈ domain) (hx : z.1 ∈ opp σ) : (Φ g t z).1 ∈ opp σ := by
  rw [opp_iff h hz.1, ← r.flow_zero hz] at hx
  rw [opp_iff h (r.flow_mem hz t).1]
  rcases h with rfl|rfl
  · rw [one_mul] at ht hx ⊢
    exact (driver_sound.mono_w r hz ht).trans hx
  · rw [neg_one_mul, neg_nonpos] at ht hx ⊢
    exact hx.trans (driver_sound.mono_w r hz ht)

theorem dead_carry [GasAPI] (r : driver.Ready g) (h : Side σ)
    (hu : Dead (opp σ) U) (ht : σ * t ≤ 0) :
    Dead (opp σ) (carry g t U) := by
  intro x hx p
  by_cases hz : (x, p) ∈ domain
  · change val _ (x, p) = 0
    rw [carry_at hz, val, hu _ (opp_flow r h ht hz hx), mul_zero]
  · exact no_clip hz _

theorem dead_ride [GasAPI] (r : driver.Ready g) (h : Side σ)
    (hf : Dead (opp σ) F) (hu : Dead (opp σ) U) (ht : σ * t ≤ 0) :
    Dead (opp σ) (ride g F t U) := by
  intro x hx p
  have he : EqOn (fun s => carry g s F x p) (fun _ => 0) (uIcc 0 t) := by
    intro s hs
    refine dead_carry r h hf ?_ x hx p
    rcases h with rfl|rfl
    · rw [one_mul] at ht ⊢
      exact ((uIcc_of_ge ht) ▸ hs : s ∈ Icc t 0).2
    · rw [neg_one_mul, neg_nonpos] at ht ⊢
      exact ((uIcc_of_le ht) ▸ hs : s ∈ Icc 0 t).1
  rw [ride, dead_carry r h hu ht _ hx, intervalIntegral.integral_congr he,
    intervalIntegral.integral_zero, sub_zero]

theorem Dead.germ (hu : Dead (opp σ) U) (hz : σ * z.1 0 < 0) :
    val U =ᶠ[𝓝 z] 0 :=
  ((continuous_const.mul ((continuous_apply 0).comp continuous_fst)).continuousAt.eventually
    (gt_mem_nhds hz)).mono fun _ hy => hu _ hy.le _

/-! ## Collar and gluing

First solve the paced equation near launch, by a variable-time
Duhamel formula. Then glue with a partition depending on the driver
clock; the new forcing is supported away from launch, so will be
handled separately by the affine action on each side.
-/

def shutter (σ t : ℝ) := smoothTransition ((4 * (σ * t) - belt) / belt)

def aperture (t : ℝ) := 1 - shutter 1 t - shutter (-1) t

theorem shutter_cd : ContDiff ℝ ∞ (shutter σ) :=
  smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)

theorem aperture_cd : ContDiff ℝ ∞ aperture :=
  (contDiff_const.sub shutter_cd).sub shutter_cd

theorem dshutter_cd : ContDiff ℝ ∞ (deriv (shutter σ)) :=
  (contDiff_infty_iff_deriv.mp shutter_cd).2

theorem aperture_deriv : HasDerivAt aperture
    (0 - deriv (shutter 1) t - deriv (shutter (-1)) t) t := by
  have h (σ) := ((contDiff_infty_iff_deriv.mp (shutter_cd (σ := σ))).1 t).hasDerivAt
  exact ((hasDerivAt_const _ 1).sub (h 1)).sub (h (-1))

section Shutter
variable [GasAPI]

theorem shutter_zero (h : σ*t ≤ 0) : shutter σ t = 0 ∧ deriv (shutter σ) t = 0 := by
  have b := driver_sound.band_pos
  have hz : shutter σ =ᶠ[𝓝 t] (fun _ => 0) :=
    ((continuous_const.mul continuous_id').continuousAt.eventually
      (gt_mem_nhds (h.trans_lt (show 0 < belt/4 by positivity)))).mono fun u (hu : σ*u < _) =>
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith only [hu]) b.le)
  exact ⟨hz.self_of_nhds, hz.deriv_eq.trans (deriv_const ..)⟩

theorem shutter_one (h : belt/2 < σ*t) : shutter σ t = 1 ∧ deriv (shutter σ) t = 0 := by
  have hz : shutter σ =ᶠ[𝓝 t] (fun _ => 1) :=
    ((continuous_const.mul continuous_id').continuousAt.eventually
      (lt_mem_nhds h)).mono fun u (hu : _ < σ*u) =>
        smoothTransition.one_of_one_le ((one_le_div driver_sound.band_pos).mpr
          (by linarith only [hu]))
  exact ⟨hz.self_of_nhds, hz.deriv_eq.trans (deriv_const ..)⟩

theorem aperture_start : aperture 0 = 1 := by
  have h (σ) := (shutter_zero (σ := σ) (t := 0) (by simp)).1
  simp [aperture, h]

theorem aperture_end (ht : belt/2 < |t|) : aperture t = 0 := by
  have b := half_pos driver_sound.band_pos
  rw [aperture]
  rcases lt_abs.mp ht with hp|hn
  · rw [(shutter_one (by simpa using hp)).1,
      (shutter_zero (by simpa using (b.trans hp).le)).1, sub_self, sub_self]
  · rw [(shutter_zero (by simpa using (b.trans hn).le)).1,
      (shutter_one (by simpa using hn)).1, sub_zero, sub_self]

theorem dshutter_end (h : Side σ) (ht : belt/2 < |t|) : deriv (shutter σ) t = 0 := by
  rcases le_total (σ*t) 0 with hn | hn
  · exact (shutter_zero hn).2
  · exact (shutter_one (by rwa [← abs_of_nonneg hn, abs_mul, h.abs, one_mul])).2

theorem eventual_end (ht : belt ≤ |t|) : ∀ᶠ s in 𝓝 t, belt/2 < |s| :=
  continuous_abs.continuousAt.eventually
    (lt_mem_nhds ((half_lt_self driver_sound.band_pos).trans_le ht))

end Shutter

def extend (B : Launch) : Light := fun x => B (spatial x)

/-- Raw collar solution, used only where the endpoint is on launch. -/
def collar (g : Tensor) (B : Launch) (F : Light) : Light :=
  fun x => ride g F (-τ x) (extend B) x

theorem shape_extend (hb : Shape 2 B) : Shape 2 (extend B) :=
  ⟨by rw [extend, map_zero, hb.at_zero], fun _ => hb.profile _⟩

theorem shape_collar (r : driver.Ready g) (hb : Shape 2 B) (hf : Shape 2 F) :
    Shape 2 (collar g B F) :=
  let h := shape_ride r hf (shape_extend hb)
  ⟨(h _).at_zero, fun x => (h _).profile x⟩

def shade (f : ℝ → ℝ) (U : Light) : Light :=
  fun x => (f (τ x)) • U x

theorem shape_shade {f : ℝ → ℝ} (hu : Shape 2 U) : Shape 2 (shade f U) :=
  ⟨by rw [shade, hu.at_zero, smul_zero], fun x => (hu.profile x).smul _⟩

theorem shade_val (f : ℝ → ℝ) : val (shade f U) z = f (τ z.1) * val U z := rfl

def center (g : Tensor) (B : Launch) (F : Light) : Light :=
  shade aperture (collar g B F)

/-- Source correction on one side. -/
def beam (σ : ℝ) (g : Tensor) (B : Launch) (F : Light) : Light :=
  shade (shutter σ) F + shade (deriv (shutter σ)) (collar g B F)

theorem shape_center (r : driver.Ready g) (hb : Shape 2 B) (hf : Shape 2 F) :
    Shape 2 (center g B F) :=
  shape_shade (shape_collar r hb hf)

theorem shape_beam (r : driver.Ready g) (hb : Shape 2 B) (hf : Shape 2 F) :
    Shape 2 (beam σ g B F) :=
  (shape_shade hf).add (shape_shade (shape_collar r hb hf))

theorem beam_val : val (beam σ g B F) z =
    shutter σ (τ z.1) * val F z +
      deriv (shutter σ) (τ z.1) * val (collar g B F) z := rfl

theorem Emits.add {d e : ℝ} (hu : Emits g U z d) (hw : Emits g W z e) (hz : z ∈ domain) :
    Emits g (U + W) z (d + e) := by
  have he (t) : val (carry g t (U + W)) z = val (carry g t U) z + val (carry g t W) z := by
    rw [carry_at hz, carry_at hz, carry_at hz, ← mul_add]; rfl
  exact (HasDerivAt.add hu hw).congr_of_eventuallyEq (.of_forall he)

section Glue
variable [GasAPI]

theorem dead_beam (h : Side σ) (hu : Shape 2 (beam σ g B F)) :
    Dead (opp σ) (beam σ g B F) := by
  intro x hx p
  by_cases hz : x = 0
  · rw [hz, hu.at_zero]; rfl
  obtain ⟨a, b⟩ := shutter_zero ((opp_iff h hz).mp hx)
  simp [beam, shade, a, b]

theorem center_start (r : driver.Ready g) (hb : Shape 2 B) (y) :
    center g B F (slice y) = B y := by
  funext p
  change val _ (slice y, p) = _
  rw [center, shade_val]
  by_cases hz : (slice y, p) ∈ domain
  · change aperture (τ (slice y)) * val (ride g F (-τ (slice y)) (extend B)) _ = _
    rw [(driver_sound.w_zero hz.1).mpr (slice_time y), aperture_start, one_mul, neg_zero,
      ride_start r hz]
    simp [val, extend]
  · have h : val (collar g B F) (slice y, p) = 0 := ride_out hz
    rw [h, mul_zero]
    simpa [val, extend] using ((shape_extend hb).out hz).symm

private theorem clock_local (r : driver.Ready g) (hz : z ∈ domain)
    (hb : |τ z.1| < belt) :
    ∀ᶠ t in 𝓝 (0:ℝ), τ (Φ g t z).1 = τ z.1 + t :=
  (((continuous_const.add continuous_id').abs.continuousAt).eventually
    (gt_mem_nhds (show |τ z.1 + 0| < belt by simpa using hb))).mono fun _ ht =>
      driver_sound.collar_w r hz hb.le ht.le

theorem collar_emit (r : driver.Ready g) (hz : z ∈ domain) (hb : |τ z.1| < belt)
    (hf : Audible F) :
    Emits g (collar g B F) z (val F z) := by
  apply emit_of_local r hz hf
  filter_upwards [clock_local r hz hb] with t ht
  rw [ride_again (W := collar g B F) (t := t)
    (s := -τ (Φ g t z).1) (U := extend B) r hz hf rfl, ht,
    neg_add_rev, add_neg_cancel_left]
  rfl

private theorem center_emit (r : driver.Ready g) (hz : z ∈ domain) (hf : Audible F) :
    Emits g (center g B F) z
      ((0 - deriv (shutter 1) (τ z.1) - deriv (shutter (-1)) (τ z.1)) *
        val (collar g B F) z + aperture (τ z.1) * val F z) := by
  have he (t) : val (carry g t (center g B F)) z =
      aperture (τ (Φ g t z).1) * val (carry g t (collar g B F)) z := by
    rw [carry_at hz, carry_at hz, center, shade_val, mul_left_comm]
  by_cases hb : |τ z.1| < belt
  · have dt := (hasDerivAt_id' (0 : ℝ)).const_add (τ z.1)
    have d := (aperture_deriv.comp _ dt).mul (collar_emit (B := B) r hz hb hf)
    simp only [add_zero, mul_one, carry_start r hz, Function.comp_apply] at d
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [clock_local r hz hb] with t ht
    rw [he, ht]; rfl
  · have hc : Tendsto (fun t => τ (Φ g t z).1) (𝓝 0) (𝓝 (τ z.1)) :=
      (driver_sound.cd_w _ hz.1).continuousAt.tendsto.comp (by
        simpa only [r.flow_zero hz] using (r.flow_deriv hz 0).continuousAt.fst.tendsto)
    have hend := eventual_end (not_lt.mp hb)
    have ht := hend.self_of_nhds
    rw [aperture_end ht, dshutter_end (.inl rfl) ht, dshutter_end (.inr rfl) ht,
      sub_zero, sub_zero, zero_mul, zero_mul, add_zero]
    exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      ((hc.eventually hend).mono fun _ hu => by simp only [he, aperture_end hu, zero_mul])

/-- Glue side solutions (for the residual sources) to the collar. -/
theorem adv_glue (r : driver.Ready g) (hf : Audible F)
    (hu : Advances g (beam 1 g B F) U)
    (hw : Advances g (beam (-1) g B F) W) :
    Advances g F (center g B F + U + W) := by
  intro z hz
  have d := ((center_emit (B := B) r hz hf).add (hu z hz) hz).add (hw z hz) hz
  apply Eq.mp _ d
  congr 1
  rw [beam_val, beam_val, aperture]
  ring

end Glue

theorem Dead.slice_zero (h : Dead (opp σ) U) (y) : U (slice y) = 0 := by
  funext p
  exact h _ (show σ * slice y 0 ≤ 0 by simp) p

theorem Advances.eq (h : Advances g (paced g F) U) (r : driver.Ready g)
    (hz : z ∈ domain) (hu : DifferentiableAt ℝ (val U) z) :
    transport (met g) U z.1 z.2 = val F z := by
  have d := deriv_carry (t := 0) (U := U) r hz (by rwa [r.flow_zero hz])
  have e := d.unique (h z hz)
  rw [r.J_zero hz, inv_one, one_mul, r.flow_zero hz, adv, paced, val_clip hz] at e
  exact mul_left_cancel₀ (r.pace_pos hz).ne' e

theorem patch [GasAPI] (r : driver.Ready g) (hb : Shape 2 B) (hf : Audible (paced g F))
    (hu : Advances g (beam 1 g B (paced g F)) U) (du : Dead (opp 1) U)
    (hw : Advances g (beam (-1) g B (paced g F)) W) (dw : Dead (opp (-1)) W)
    (hr : (phaseGauge 2 1).mem (center g B (paced g F) + U + W)) :
    SolWith g B F (center g B (paced g F) + U + W) where
  reg := hr
  trace y := by
    rw [← slice_apply, Pi.add_apply, Pi.add_apply, du.slice_zero, dw.slice_zero, add_zero,
      add_zero, center_start r hb]
  forced x p hx hp :=
    (adv_glue r hf hu hw).eq r (z := (x, p)) ⟨hx, hp⟩ (phase_diff le_rfl hr ⟨hx, hp⟩)

end Characteristics

open Damping.Driver (scale atUnit)

variable {k : ℕ}

/-! ## Characteristic maps in charts -/

abbrev Window := ℝ × Pt

section Travel
variable {g : Tensor} {z y : Pt} {B t : ℝ}

theorem pc_scaled (B : ℝ) (z v : Pt) :
    scale (rad z.1) (step B (atUnit z) v) = pc B z v := rfl

theorem scale_at (z : Pt) : scale (rad z.1) (atUnit z) = z := by
  simpa using pc_scaled 1 z 0

theorem scale_scale (a b : ℝ) (z : Pt) : scale a (scale b z) = scale (a*b) z :=
  Prod.ext (smul_smul a b z.1) rfl

theorem scale_one (z : Pt) : scale 1 z = z :=
  Prod.ext (one_smul ℝ _) rfl

theorem pc_affine : pc B z = fun v => z + B⁻¹ • scale (rad z.1) v := by
  funext v
  rw [← pc_scaled, step, map_add, map_smul, scale_at]

theorem pc_deriv (v) : HasFDerivAt (pc B z) (B⁻¹ • scale (rad z.1)) v := by
  rw [pc_affine]
  exact (B⁻¹ • scale (rad z.1)).hasFDerivAt.const_add _

def backmap (B : ℝ) (y z : Pt) : Pt :=
  B • scale (rad y.1)⁻¹ (z - y)

@[simp] theorem backmap_self : backmap B y y = 0 := by simp [backmap]

theorem forward_backmap (hB : B ≠ 0) (hy : y.1 ≠ 0) (z : Pt) :
    pc B y (backmap B y z) = z := by
  simp only [pc_affine, backmap]
  rw [map_smul, inv_smul_smul₀ hB, scale_scale,
    mul_inv_cancel₀ (rad_eq_zero.not.mpr hy), scale_one, add_sub_cancel]

theorem backmap_deriv (z) : HasFDerivAt (backmap B y) (B • scale (rad y.1)⁻¹) z := by
  let L := B • scale (rad y.1)⁻¹
  rw [show backmap B y = fun v => L v - L y from funext fun v => map_sub L v y]
  exact L.hasFDerivAt.sub_const _

/-- Multiplier. -/
def tag (g : Tensor) (B t : ℝ) (z : Pt) (q : Window) : ℝ :=
  (J g (step B t q.1) (pc B z q.2))⁻¹

/-- Travel in phase charts (and also varying time). -/
def travel (g : Tensor) (B t : ℝ) (z : Pt) (q : Window) : Pt :=
  backmap B (Φ g t z) (Φ g (step B t q.1) (pc B z q.2))

@[simp] theorem tag_zero : tag g B t z 0 = (J g t z)⁻¹ := by simp [tag]

@[simp] theorem travel_zero : travel g B t z 0 = 0 := by simp [travel]

theorem travel_deriv (hB : B ≠ 0) (hd : DifferentiableAt ℝ (Φ g t) z) :
    fderiv ℝ (fun v => travel g B t z (0, v)) 0 = driver.cylD g t z := by
  have h : DifferentiableAt ℝ (Φ g t) (pc B z 0) := by simpa
  have d := (backmap_deriv (B := B) (y := Φ g t z) _).comp (0:Pt)
    (h.hasFDerivAt.comp _ (pc_deriv _))
  simp only [travel, step_zero]
  refine d.fderiv.trans ?_
  rw [pc_zero]
  apply ContinuousLinearMap.ext; intro v
  simp only [Driver.cylD, ContinuousLinearMap.comp_apply, smul_apply]
  simp only [map_smul, smul_inv_smul₀ hB]

theorem tag_eq (q : Window) :
    tag g B t z q = driver.JScaled g (-1) (rad z.1) (step B (t, atUnit z) q) := by
  rw [Driver.JScaled, Real.rpow_neg_one]; rfl

def ratio (g : Tensor) (t : ℝ) (z : Pt) : ℝ := (rad (Φ g t z).1)⁻¹ * rad z.1

theorem travel_eq (hz : z.1 ≠ 0) (q : Window) :
    travel g B t z q = scale (ratio g t z)
      (B • (driver.flowScaled g (rad z.1) (step B (t, atUnit z) q) -
        driver.flowScaled g (rad z.1) (t, atUnit z))) := by
  unfold travel backmap ratio Driver.flowScaled
  rw [map_smul, ← map_sub, scale_scale, mul_assoc, mul_inv_cancel₀ (rad_eq_zero.not.mpr hz),
    mul_one, scale_at]
  rfl

theorem carry_formula {U : Light} (hB : B ≠ 0) (hy : (Φ g t z).1 ≠ 0)
    (q : Window) (hq : pc B z q.2 ∈ domain) :
    val (carry g (step B t q.1) U) (pc B z q.2) =
      tag g B t z q * val U (pc B (Φ g t z) (travel g B t z q)) := by
  rw [carry_at hq, tag, travel, forward_backmap hB hy]

variable (r : driver.Ready g) (hg : IsCd (k+1) g) (hz : z ∈ domain)
include r hg hz

private theorem cd_pace :
    ContDiffAt ℝ k (driver.paceScaled g (rad z.1)) (atUnit z) :=
  ContDiffAt.comp _ (r.cd_pace (fun _ hx => (hg.contDiffAt hx).of_le (by simp)) _
    (by rwa [scale_at])) (scale _).contDiff.contDiffAt

private theorem cd_flow :
    ContDiffAt ℝ k (driver.flowScaled g (rad z.1)) (t, atUnit z) :=
  (scale _).contDiff.contDiffAt.comp _
    (ContDiffAt.comp (f := fun p : Window => (p.1, scale (rad z.1) p.2)) _
      (r.cd_flow (fun _ hx => hg.contDiffAt hx) _ (by rwa [scale_at]) _)
      (contDiffAt_fst.prodMk (((scale _).contDiff.comp contDiff_snd).contDiffAt)))

private theorem cd_J :
    ContDiffAt ℝ k (driver.JScaled g (-1) (rad z.1)) (t, atUnit z) := by
  unfold Driver.JScaled
  simp only [Real.rpow_neg_one]
  exact (ContDiffAt.comp (f := fun p : Window => (p.1, scale (rad z.1) p.2)) _
    (r.cd_J (fun _ hx => hg.contDiffAt hx) _ (by rwa [scale_at]) _)
    (contDiffAt_fst.prodMk (((scale _).contDiff.comp contDiff_snd).contDiffAt))).inv
      (by simpa [scale_at] using (r.J_pos hz t).ne')

omit hg in
theorem diff_flow : DifferentiableAt ℝ (Φ g t) z :=
  ((r.cd_flow (k := 1) r.cd _ hz t).comp _ (contDiffAt_const.prodMk contDiffAt_id)
    ).differentiableAt (by simp)

end Travel

variable {a : Band} {b : Budget} {c : Cost}

/-! ## Jet rules -/

section Jet
open scoped FastInstances.Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {r s B : Hy ℝ} {x : Hy E} {f : Hy (E → F)}

theorem jet_smul {g : Hy (E → ℝ)} (hg : JetAt b k 1 g x) (hf : JetAt b k r f x) :
    JetAt b k r (fun v => g v • f v) x :=
  (hg.smul hf (.const k)).mono (.mul_left .rfl .rfl)

theorem jet_const (h : s ≲[b] r) : JetAt b k r (fun _ => s) x :=
  .const h.abs

theorem jet_amplify (hB : Ev (0 < B)) (hf : JetAt b k B⁻¹ f x) :
    JetAt b k 1 (fun v => B • f v) x :=
  (hf.const_smul .rfl).mono (.of_ev_eq (hB.mono fun h => mul_inv_cancel₀ h.ne'))

theorem jet_scale {f : Hy (E → Pt)} (hs : s ≲[b] 1) (hf : JetAt b k r f x) :
    JetAt b k r (fun v => scale s (f v)) x :=
  (jet_smul (jet_const hs) hf.fst).prodMk hf.snd

theorem jet_step_real (hB : Ev (1 ≤ B)) (hs : s ≲[b] 1) :
    JetAt b k 1 (step B s) 0 :=
  jet_step (f := fun v => v) (.id hs.abs) hB

variable {C : ℝ}

private theorem expensive (h : Ev (jnorm k f x ≤ C * r)) :
    jnorm k f x ≲[b] r :=
  .trans (.of_le (.of_forall (jnorm_nonneg ..)) h) (.mul_left (.const C) .rfl)

/-- Fold the driver-style tame estimates into a jet estimate. -/
private theorem fold_jet (hB : Ev (1 ≤ B)) (hf : Ev (ContDiffAt ℝ k f x))
    (h : ∀ i ≤ k, Ev (jnorm i f x ≤ C * B ^ (i - 1))) :
    JetAt b k 1 (fun v => f (step B x v)) 0 := by
  refine (jet_step_iff hB).mpr ⟨hf, fun i hi => .trans (expensive (h i hi)) ?_⟩
  exact .of_le (hB.mono fun h => pow_nonneg (zero_le_one.trans h) _)
    (hB.mono fun h => by rw [one_mul]; exact pow_le_pow_right₀ h (Nat.sub_le ..))

end Jet

/-- Uniformize a family of absolute bounds. -/
theorem absolute {E : Type*} [Nonempty E] (p : Hy (E → Prop)) (f g : Hy (E → ℝ))
    (h : ∀ x : Hy E, Ev (p x) → f x ≲[Budget.base] g x) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x, p x → f x ≤ C * |g x|) := by
  obtain ⟨c, hc, _, h⟩ := Budget.base.uniform p f g h
  obtain ⟨C, hC⟩ := bound_one_iff.mp hc
  refine ⟨max C 1, by positivity, ?_⟩
  filter_upwards [h, hC] with i h hc x hx
  exact (le_abs_self _).trans ((h _ hx).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hc.trans (le_max_left ..))) (abs_nonneg _)))

/-! ## Driver estimates -/

namespace Air

variable {g : Hy Tensor} (h : Air a k g)
include h

theorem data : ∃ C : ℝ, Ev (Driver.TameData g k a.B C) := by
  obtain ⟨C, _, hc⟩ := absolute (fun q : ℕ × V 4 => q.1 ≤ k+1 ∧ q.2 ≠ 0)
    (fun q => cnorm q.1 g q.2) (fun q => a.B ^ (q.1 - 2)) (by
      intro q hq
      obtain ⟨hi, hx⟩ := ev_and.mp hq
      obtain ⟨j, hj, he⟩ := pin_nat hi
      refine .trans (.of_ev_eq ?_) (((cnorm_bound_iff.mp (h.tame _ hj)).2 _ hx).trans
        (.of_ev_eq ?_))
      · filter_upwards [he] with i hi; rw [hi]
      · filter_upwards [he] with i hi; rw [hi])
  use C
  filter_upwards [hc, h.isCd, a.pos] with m hc hg ha
  refine ⟨fun _ hx => hg.contDiffAt hx, fun i hi x hx => ?_⟩
  simpa [abs_pow, abs_of_pos ha] using hc (i, x) ⟨hi, hx⟩

variable [GasAPI]

theorem ready : Ev (driver.Ready g) :=
  driver_sound.ready (modeled_base h.modeled)

private theorem costs (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Ev (driver.Tame g k a.B T (-1) C) :=
  let ⟨_, hd⟩ := h.data
  driver_sound.tame (modeled_base h.modeled) a.ge_one hd T (-1)

variable {z : Hy Pt} {t : Hy ℝ}

private theorem change (hz : Ev (z ∈ domain)) (ht : t ≲ 1) :
    driver.radialChange g t z ≲ 1 := by
  obtain ⟨C, hp, hc⟩ := driver_sound.control (modeled_base h.modeled)
  obtain ⟨T, ht⟩ := bound_one_iff.mp ht
  exact bound_one_iff.mpr ⟨C * T, filter_all _ => ((¡hc).radial ¡hz t).trans
    (mul_le_mul_of_nonneg_left ¡ht hp.le)⟩

theorem move (hz : Ev (z ∈ domain)) (ht : t ≲ 1) :
    c.val (Φ g t z).1 ≲[b] c.val z.1 :=
  c.move (b.of_bound (h.change hz ht))

private theorem ratio_bound (hz : Ev (z ∈ domain)) (ht : t ≲ 1) :
    ratio g t z ≲[b] 1 := by
  obtain ⟨C, hc⟩ := bound_one_iff.mp (h.change hz ht)
  refine b.of_bound (bound_one_iff.mpr ⟨Real.exp C, ?_⟩)
  filter_upwards [hz, hc, h.ready] with i hz hc hr
  have hx := rad_pos_iff.mpr hz.1
  have hy := rad_pos_iff.mpr (hr.flow_mem hz t).1
  rw [ratio, abs_of_pos (by positivity), ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul (by positivity) hx.ne', Real.log_inv, Real.log_exp, add_comm, ← sub_eq_add_neg,
    ← neg_sub]
  exact neg_le.mp (abs_le.mp hc).1

theorem jet_pace (hz : Ev (z ∈ Driver.shell)) :
    JetAt b k 1 (fun v => pace g (pc a.B z v)) 0 := by
  obtain ⟨C, _, hc⟩ := h.costs 0
  exact fold_jet a.ge_one
    (filter_all _ => cd_pace ¡h.ready ¡h.isCd (wide_domain ¡hz))
    (fun i hi => filter_all _ => (¡hc).pace i hi _ ¡hz)

theorem jet_tag (hz : Ev (z ∈ Driver.shell)) (ht : t ≲ 1) :
    JetAt b k 1 (tag g a.B t z) 0 := by
  obtain ⟨T, ht⟩ := bound_one_iff.mp ht
  obtain ⟨C, _, hc⟩ := h.costs T
  exact (fold_jet a.ge_one
    (filter_all _ => cd_J ¡h.ready ¡h.isCd (wide_domain ¡hz))
    (fun i hi => filter_all _ => (¡hc).J i hi _ ¡hz t ¡ht)).congr
      (.of_forall (Eventually.of_forall tag_eq))

theorem jet_travel (hz : Ev (z ∈ Driver.shell)) (ht : t ≲ 1) :
    JetAt b k 1 (travel g a.B t z) 0 := by
  have hd := hz.mono wide_domain
  obtain ⟨T, ht'⟩ := bound_one_iff.mp ht
  obtain ⟨C, _, hc⟩ := h.costs T
  exact (jet_scale (h.ratio_bound hd ht) (jet_amplify a.pos (jet_step_center
    (filter_all _ => cd_flow ¡h.ready ¡h.isCd ¡hd) a.ge_one
    (fun i hi => expensive (filter_all _ => (¡hc).flow i hi _ ¡hz t ¡ht'))))).congr
      (filter_all _ => Eventually.of_forall (travel_eq (¡hd).1))

end Air

/-! ## Integration in time

To estimate the joint jet (with time) of a time integral, we integrate
the integrand over fractions of the interval. Hold the fraction fixed for
the bounds, but check joint qualitative smoothness also in this parameter.
-/

section Fraction
open MeasureTheory

private theorem frac_cd {f : ℝ → Pt → ℝ} {B t r : ℝ} (hB : B ≠ 0)
    (hc : ContDiffAt ℝ k (fun q : Window => f (step B (t*r) q.1) q.2) 0) :
    ContDiffAt ℝ k (Function.uncurry (fun (q : Window) u => f (step B t q.1 * u) q.2)) (0, r) := by
  let v (p : Window × ℝ) : Window :=
    (B * (step B t p.1.1 * p.2 - t*r), p.1.2)
  have hv : ContDiff ℝ k v :=
    ((contDiff_const.mul (((step_cd.comp contDiff_fst.fst).mul contDiff_snd).sub
      contDiff_const))).prodMk contDiff_fst.snd
  have he : v (0, r) = 0 := by simp [v]
  rw [← he] at hc
  simpa [Function.comp_def, v, step, smul_eq_mul, inv_mul_cancel_left₀ hB]
    using! hc.comp _ hv.contDiffAt

variable {f : Hy (ℝ → Pt → ℝ)} {t B M r : Hy ℝ}

private theorem frac_jet (hr : r ≲[b] 1)
    (hf : JetAt b k M (fun q : Window => f (step B (t*r) q.1) q.2) 0) :
    JetAt b k M (fun q : Window => f (step B t q.1 * r) q.2) 0 := by
  refine (bend hf ((jet_smul (jet_const hr) jet_id_zero.fst).prodMk jet_id_zero.snd)
    (.of_forall (by simp))).congr ?_
  apply Ev.of_forall
  intro
  refine Eventually.of_forall fun q => ?_
  simp only [step, smul_eq_mul, add_mul, mul_assoc, mul_comm r]

theorem time_integral (ht : t ≲ 1) (hB : Ev (1 ≤ B))
    (h : ∀ s : Hy ℝ, s ≲ 1 → JetAt b k M (fun q : Window => f (step B s q.1) q.2) 0) :
    JetAt b k M (fun q : Window => step B t q.1 *
      ∫ r in Icc (0 : ℝ) 1, f (step B t q.1 * r) q.2) 0 := by
  have small (r : Hy ℝ) (hr : Ev (r ∈ Icc (0:ℝ) 1)) : r ≲ 1 :=
    .of_le (hr.mono (·.1)) (hr.mono (·.2))
  have hh (r : Hy ℝ) (hr : Ev (r ∈ Icc (0:ℝ) 1)) :=
    h (t*r) (by simpa only [one_mul] using ht.mul (small _ hr))
  refine jet_smul (jet_fst (jet_step_real hB (b.of_bound ht))) ?_
  refine (JetAt.setIntegral_compact' (A := M) (.of_forall (by intro; exact isCompact_Icc))
    (hc := ?_) (hf := ?_)).mono (.mul_right .rfl (.const _))
  · exact fun _ hr => filter_all _ => frac_cd (zero_lt_one.trans_le ¡hB).ne' ¡((hh _ hr).cd)
  · exact fun _ hr => frac_jet (b.of_bound (small _ hr)) (hh _ hr)

end Fraction

/-! ## Carry jets -/

structure Lamp (a : Band) (k : ℕ) (c : Cost) {n : ℕ} (u : Hy (Phase n)) : Prop where
  shape : Ev (Shape 2 u)
  bound : PBound a k c u

/-- Cost bound at a single point. -/
abbrev Ink (a : Band) (k : ℕ) (c : Cost) (U : Hy Light) (z : Hy Pt) : Prop :=
  JetAt a.b k (c.val z.1) (fun v => val U (pc a.B z v)) 0

section Carry
variable {g : Hy Tensor} {U W F : Hy Light} {t : Hy ℝ} {z : Hy Pt}
  {n : ℕ} {u v : Hy (Phase n)}

theorem Lamp.mem (hu : Lamp a k c u) : Ev ((phaseGauge 2 k).mem u) :=
  hu.bound.mem hu.shape

protected theorem Lamp.zero : Lamp a k c (n := n) 0 :=
  ⟨.of_forall .zero, .zero⟩

protected theorem Lamp.add (hu : Lamp a k c u) (hv : Lamp a k c v) :
    Lamp a k c (u+v) :=
  ⟨filter_all _ => (¡hu.shape).add ¡hv.shape, hu.bound.add hv.bound⟩

theorem Lamp.mk_ink (hu : Ev (Shape 2 U))
    (h : ∀ z : Hy Pt, Ev (z ∈ Driver.shell) → Ink a k c U z) :
    Lamp a k c U :=
  ⟨hu, .of_shell (by decide) hu (fun z hx hp => h z (filter_all _ => wide_shell ¡hx ¡hp))⟩

theorem joint_carry {g : Tensor} (r : driver.Ready g) (U : Light) {z : Pt} {B : ℝ}
    (hz : z ∈ domain) (hB : B ≠ 0) (t : ℝ) :
    (fun q : Window => val (carry g (step B t q.1) U) (pc B z q.2)) =ᶠ[𝓝 0]
    (fun q => tag g B t z q * val U (pc B (Φ g t z) (travel g B t z q))) :=
  ((pc_tendsto.comp (continuous_snd.tendsto (0:Window))).eventually
    (open_domain.eventually_mem hz)).mono fun q hq =>
      carry_formula hB (r.flow_mem hz t).1 q hq

variable [GasAPI]

theorem Air.lamp_paced (h : Air a k g) (hf : Lamp a k c F) :
    Lamp a k c (paced g F) := by
  refine .mk_ink (filter_all _ => shape_paced ¡h.ready ¡hf.shape) (fun z hz => ?_)
  have hd := hz.mono wide_domain
  refine (jet_smul (h.jet_pace hz) (hf.bound z (hd.mono (·.1)))).congr ?_
  exact filter_all _ => (pc_tendsto.eventually (open_domain.eventually_mem ¡hd)).mono
    fun _ he => val_clip he _

theorem Air.jet_carry (h : Air a k g) (hz : Ev (z ∈ Driver.shell)) (ht : t ≲ 1)
    (hu : Ink a k c U (Φ g t z)) :
    JetAt a.b k (c.val z.1)
      (fun q : Window => val (carry g (step a.B t q.1) U) (pc a.B z q.2)) 0 := by
  have hd := hz.mono wide_domain
  exact (jet_smul (h.jet_tag hz ht) (bend (hu.mono (h.move hd ht)) (h.jet_travel hz ht)
    (.of_forall travel_zero))).congr
      (filter_all _ => joint_carry ¡h.ready _ ¡hd (¡a.pos).ne' _)

theorem Air.ink_target (h : Air a k g) (hz : Ev (z ∈ Driver.shell))
    (hu : Lamp a k c U) (t : Hy ℝ) :
    Ink a k c U (Φ g t z) :=
  hu.bound _ (filter_all _ => ((¡h.ready).flow_mem (wide_domain ¡hz) _).1)

theorem Air.jet_ride (h : Air a k g) (hz : Ev (z ∈ Driver.shell)) (ht : t ≲ 1)
    (hf : Lamp a k c F) (hu : Ink a k c U (Φ g t z)) :
    JetAt a.b k (c.val z.1)
      (fun q : Window => val (ride g F (step a.B t q.1) U) (pc a.B z q.2)) 0 :=
  ((h.jet_carry hz ht hu).sub
    (time_integral (f := fun s v => val (carry g s F) (pc a.B z v)) ht a.ge_one
      (fun s hs => h.jet_carry hz hs (h.ink_target hz hf s)))).congr
        (.of_forall (Eventually.of_forall fun _ => ride_frac))

theorem Air.lamp_ride (h : Air a k g) (ht : t ≲ 1)
    (hf : Lamp a k c F) (hu : Lamp a k c U) :
    Lamp a k c (ride g F t U) := by
  refine .mk_ink (filter_all _ => shape_ride ¡h.ready ¡hf.shape ¡hu.shape _) (fun z hz => ?_)
  refine (jet_pull_zero (h.jet_ride hz ht hf (h.ink_target hz hu t))
    (ContinuousLinearMap.inr ℝ ℝ Pt)).congr ?_
  apply Ev.of_forall
  intro
  refine Eventually.of_forall fun v => ?_
  change _ = val (ride g F (step a.B t 0) U) (pc a.B z v)
  rw [step_zero]

end Carry

/-! ## Collar -/

section Section
variable {n m : ℕ}

/-- Linear map on position that preserves the radius at a point:
its phase-chart expression is just linear. -/
theorem map_pc (L : V n →L[ℝ] V m) {z : Pair n} (hr : rad (L z.1) = rad z.1)
    (B : ℝ) (v : Pair n) :
    (L (pc B z v).1, (pc B z v).2) = pc B (L z.1, z.2) (L v.1, v.2) := by
  simp [pc, xc, step, dir, hr, map_add, map_smul]

theorem cost_map {x : Hy (V m)} {y : Hy (V n)} (hr : Ev (rad x = rad y)) :
    c.val x ≲[b] c.val y := by
  apply Budget.Bound.of_ev_eq
  filter_upwards [hr] with i hi
  rw [c.spec, c.spec, wt, wt, ell, ell, hi]

variable {b₀ : Hy Launch} {z : Hy Pt}

theorem ink_extend (hb : Lamp a k c b₀) (hx : Ev (z.1 ≠ 0)) (hz : Ev (z.1 0 = 0)) :
    Ink a k c (extend b₀) z := by
  have hr : Ev (rad (spatial z.1) = rad z.1) :=
    filter_all _ => (slice_rad _).symm.trans (congrArg rad (slice_spatial ¡hz))
  have hp : Ev (spatial z.1 ≠ 0) := by
    filter_upwards [hr, hx] with i hi hx
    rwa [← rad_pos_iff, hi, rad_pos_iff]
  let L := spatial.prodMap (ContinuousLinearMap.id ℝ (V 3))
  exact ((jet_pull_zero (hb.bound (spatial z.1, z.2) hp) L).mono (cost_map hr)).congr
    (filter_all _ => Eventually.of_forall fun v =>
      congrArg (Function.uncurry b₀) (map_pc _ ¡hr _ v))

variable [GasAPI] {g : Hy Tensor} {F : Hy Light}

private theorem clock_cd (x : V 4) (hx : x ≠ 0) : ContDiffAt ℝ k τ x :=
  (driver_sound.cd_w _ hx).of_le (WithTop.coe_le_coe.mpr le_top)

private theorem jet_clock (hx : Ev (z.1 ≠ 0)) :
    JetAt b k 1 (fun v => τ (pc a.B z v).1) 0 :=
  jet_fst (jet_angular clock_cd (fun _ _ => driver_sound.scale_w _) hx a.ge_one)

private theorem jet_clock_diff (hx : Ev (z.1 ≠ 0)) :
    JetAt b k 1 (fun v => -(a.B * (τ (pc a.B z v).1 - τ z.1))) 0 :=
  (jet_amplify a.pos (jet_fst (jet_angular_shift clock_cd
    (fun _ _ => driver_sound.scale_w _) hx a.ge_one))).neg

theorem Air.ink_collar (h : Air a k g) (hb : Lamp a k c b₀) (hf : Lamp a k c F)
    (hz : Ev (z ∈ Driver.shell)) (ht : Ev (|τ z.1| ≤ belt)) :
    Ink a k c (collar g b₀ F) z := by
  have ht' : -τ z.1 ≲ 1 := bound_one_iff.mpr ⟨belt, by simpa using ht⟩
  have hd := hz.mono wide_domain
  have hx : Ev (z.1 ≠ 0) := hd.mono (·.1)
  have hr := h.jet_ride hz ht' hf (ink_extend hb
    (filter_all _ => ((¡h.ready).flow_mem ¡hd _).1)
    (filter_all _ => driver_sound.launch ¡h.ready ¡hd ¡ht))
  refine (bend hr ((jet_clock_diff (a := a) hx).prodMk jet_id_zero) (.of_forall (by simp))).congr ?_
  filter_upwards [a.pos] with i hi
  refine Eventually.of_forall fun v => ?_
  beta_reduce
  simp only [step, smul_eq_mul, mul_neg, inv_mul_cancel_left₀ hi.ne', ← neg_add, add_sub_cancel]
  rfl

variable {s : ℝ → ℝ}

private theorem ink_shade (hs : ContDiff ℝ ∞ s) (hx : Ev (z.1 ≠ 0))
    (hf : Ink a k c F z) : Ink a k c (shade s F) z :=
  let hc := jet_clock (b := Budget.base) (a := a) (k := k) hx
  jet_smul (jet_up (jet_after hs hc (Budget.bound_base.mp hc.val))) hf

theorem Lamp.shade (hf : Lamp a k c F) (hs : ContDiff ℝ ∞ s) :
    Lamp a k c (shade s F) :=
  ⟨filter_all _ => shape_shade ¡hf.shape,
   fun _ hx => ink_shade hs hx (hf.bound _ hx)⟩

private theorem lamp_shade_collar (h : Air a k g) (hb : Lamp a k c b₀) (hf : Lamp a k c F)
    (hs : ContDiff ℝ ∞ s) (hend : ∀ t, belt/2 < |t| → s t = 0) :
    Lamp a k c (shade s (collar g b₀ F)) := by
  refine .mk_ink (filter_all _ => shape_shade (shape_collar ¡h.ready ¡hb.shape ¡hf.shape))
    (fun z hz => ?_)
  have hx : Ev (z.1 ≠ 0) := hz.mono (·.1)
  by_cases ht : Ev (|τ z.1| ≤ belt)
  · exact ink_shade hs hx (h.ink_collar hb hf hz ht)
  refine JetAt.zero.congr ?_
  filter_upwards [hx, ev_not.mpr ht] with i hx ht
  have hc : Tendsto (fun v => τ (pc a.B z v).1) (𝓝 0) (𝓝 (τ z.1)) :=
    (driver_sound.cd_w _ hx).continuousAt.tendsto.comp ((continuous_fst.tendsto z).comp pc_tendsto)
  exact (hc.eventually (eventual_end (not_le.mp ht).le)).mono fun _ he => by
    simp only [shade_val, hend _ he, zero_mul]

theorem Air.lamp_center (h : Air a k g) (hb : Lamp a k c b₀) (hf : Lamp a k c F) :
    Lamp a k c (center g b₀ F) :=
  lamp_shade_collar h hb hf aperture_cd (fun _ => aperture_end)

theorem Air.lamp_beam (h : Air a k g) (hb : Lamp a k c b₀) (hf : Lamp a k c F)
    {σ : ℝ} (hs : Side σ) : Lamp a k c (beam σ g b₀ F) :=
  (hf.shade shutter_cd).add (lamp_shade_collar h hb hf dshutter_cd
    (fun _ => dshutter_end hs))

end Section

/-! ## Long-step contraction in a refined gauge

Consider the field in the chart at the evaluation point `z`. Its transport
by pullback involves:

* composition with the phase travel map, between charts. Its differential
  has a long-time bound. We can ensure the *whole* jet obeys this bound for
  the time step of interest: we have crude bounds (using tame estimates)
  then can refine the chart by a standard factor.
* multiplication by the tag; likewise refine so the jet is dominated by
  the value.

When we arrange directions of travel to exploit the long-time decay, the
product of the two effects is contraction. -/

def Size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : Pt → E) (R : ℝ) : Prop :=
  ContDiffAt ℝ k f 0 ∧ jnorm k f 0 ≤ R

section Size
variable {f g : Pt → ℝ} {A B : ℝ}

theorem Size.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pt → E}
    (hf : Size k f A) (h : A ≤ B) : Size k f B :=
  ⟨hf.1, hf.2.trans h⟩

theorem Size.congr (hf : Size k f A) (h : g =ᶠ[𝓝 0] f) : Size k g A :=
  ⟨hf.1.congr_of_eventuallyEq h, (jnorm_congr h).trans_le hf.2⟩

theorem Size.of_zero (hA : 0 ≤ A) (h : f =ᶠ[𝓝 0] 0) : Size k f A :=
  Size.congr ⟨contDiffAt_const, jnorm_zero_fun.trans_le hA⟩ h

theorem Size.mul (hf : Size k f A) (hg : Size k g B) :
    Size k (fun v => f v * g v) (2^k * A * B) :=
  ⟨hf.1.mul hg.1, (jnorm_fun_mul hf.1 hg.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hf.2 (by positivity)) hg.2 (jnorm_nonneg ..)
      (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans hf.2)))⟩

theorem Size.comp {v : Pt → Pt} (hf : Size k f A) (hv : Size k v B) (hB : 1 ≤ B)
    (hz : v 0 = 0) :
    Size k (fun x => f (v x)) (k.factorial * A * B^k) := by
  have hc : ContDiffAt ℝ k f (v 0) := hz.symm ▸ hf.1
  refine ⟨hc.comp _ hv.1, (jnorm_comp hc hv.1).trans ?_⟩
  rw [hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hf.2 (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le hB hv.2) _) (by positivity)
    (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans hf.2))

variable {S : Set (V 4)} {U : Light} {L r : ℝ}

theorem FineBall.size (hu : FineBall k S B L U r) {z : Pt} (hz : z.1 ≠ 0) :
    Size k (fun v => val U (pc B z v)) (r * wt L z.1) :=
  ⟨cd_pc (hu.phase.contDiffAt hz), hu.jet z hz⟩

theorem fine_of_size (hB : B ≠ 0) (hu : Shape 2 U) (hd : Dead S U) (hr : 0 ≤ r)
    (h : ∀ z ∈ Driver.shell, Size k (fun v => val U (pc B z v)) (r * wt L z.1)) :
    FineBall k S B L U r := by
  have h' (z : Pt) (hz : z.1 ≠ 0) :
      Size k (fun v => val U (pc B z v)) (r * wt L z.1) := by
    by_cases hp : z.2 ∈ shell
    · exact h z (wide_shell hz hp)
    · exact .of_zero (mul_nonneg hr (wt_pos ..).le) (germ_zero_shell (by decide) hu hp)
  exact ⟨⟨hu.at_zero, hu.profile, fun hx => (cd_pc_iff hx hB).mp (h' (_, _) hx).1⟩,
    hd, hr, fun z hz => (h' z hz).2⟩

end Size

def Sharp (k : ℕ) (g : Tensor) (B t : ℝ) (z : Pt) (M N : ℝ) : Prop :=
  Size k (fun v => tag g B t z (0, v)) M ∧
  Size k (fun v => travel g B t z (0, v)) N

def Contracts (k : ℕ) (g : Tensor) (B σ t : ℝ) : Prop :=
  ∀ ⦃L U r⦄, FineBall k (opp σ) B L U r →
    FineBall k (opp σ) B L (carry g t U) ((1/2) * r)

section Contract
variable {g : Tensor} {z : Pt} {U : Light} {t B L r T σ D M N : ℝ}

private theorem carry_size (R : driver.Ready g) (hz : z ∈ domain) (hB : B ≠ 0)
    (h : Sharp k g B t z M N) (hN : 1 ≤ N)
    (hu : Size k (fun v => val U (pc B (Φ g t z) v)) r) :
    Size k (fun v => val (carry g t U) (pc B z v))
      (2^k * M * (k.factorial * r * N^k)) := by
  refine (h.1.mul (hu.comp h.2 hN travel_zero)).congr ?_
  filter_upwards [pc_tendsto.eventually (open_domain.eventually_mem hz)] with v hv
  simpa only [step_zero] using carry_formula (U := U) hB (R.flow_mem hz t).1 (0, v) hv

private theorem contract [GasAPI] (R : driver.Ready g) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hs : Side σ) (ht : t = -(σ*T)) (hd : Decay k D T g) (hB : B ≠ 0)
    (h : ∀ z ∈ Driver.shell, Sharp k g B t z (J g t z)⁻¹ (growth k D T)) :
    Contracts k g B σ t := by
  intro L U r hu
  have ht0 : σ * t ≤ 0 := by rw [ht]; rcases hs with rfl|rfl <;> simpa using hT
  have hr : 0 ≤ (1/2)*r := mul_nonneg (by positivity) hu.nonneg
  have hm := growth_ge k hD hT
  refine fine_of_size hB (shape_carry R (.of_phase hu.phase) t)
    (dead_carry R hs hu.dead ht0) hr (fun z hz => ?_)
  have hz' := wide_domain hz
  rcases lt_or_ge (σ * (Φ g t z).1 0) 0 with hn|hn
  · refine (carry_size R hz' hB (h z hz) hm (.of_zero le_rfl
      (pc_tendsto.eventually (hu.dead.germ hn)))).mono ?_
    simpa using (mul_nonneg hr (wt_pos L z.1).le)
  · have ht' : |t| = T := by rw [ht, abs_neg, abs_mul, hs.abs, abs_of_nonneg hT, one_mul]
    have hp : 0 ≤ -t * (Φ g t z).1 0 := by
      conv_rhs => lhs; rw [ht, neg_neg]
      rw [mul_comm σ T, mul_assoc]
      exact mul_nonneg hT hn
    refine (carry_size R hz' hB (h z hz) hm (hu.size (R.flow_mem hz' t).1)).mono ?_
    rw [mul_right_comm ((1:ℝ)/2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd hz ht' hp L) hu.nonneg)
    exact le_of_eq (by ac_rfl)

variable {L' : ℝ}

private theorem Size.tag_refine {f : Pt → ℝ} (h : Size k f (M * L')) (hl : 1 ≤ L')
    (hv : ‖f 0‖ ≤ M) : Size k (fun v => f (step L' 0 v)) M :=
  ⟨cd_step h.1, finer h.1 hl hv h.2⟩

private theorem Size.travel_refine {f : Pt → Pt} (h : Size k f (N * L')) (hl : 1 ≤ L')
    (hz : f 0 = 0) (hv : ‖fderiv ℝ f 0‖ ≤ N) :
    Size k (fun v => L' • f (step L' 0 v)) N :=
  ⟨(cd_step h.1).const_smul _, finer_lin h.1 hl hz hv h.2⟩

/-- Refine by `L'` to reach the crucial sharp bounds, charging
the travel just its first-order cost. -/
private theorem refine_sharp (R : driver.Ready g) (hz : z ∈ domain)
    (hB : B ≠ 0) (hl : 1 ≤ L') (hn : ‖driver.cylD g t z‖ ≤ N)
    (h : Sharp k g B t z ((J g t z)⁻¹ * L') (N * L')) :
    Sharp k g (B * L') t z (J g t z)⁻¹ N := by
  constructor
  · rw [show (fun v => tag g (B*L') t z (0, v)) =
        (fun v => tag g B t z (0, step L' 0 v)) by
      simp [tag, pc_finer]]
    refine h.1.tag_refine hl ?_
    change ‖tag _ _ _ _ 0‖ ≤ _
    rw [tag_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (R.J_pos hz t))]
  · rw [show (fun v => travel g (B*L') t z (0, v)) =
        (fun v => L' • travel g B t z (0, step L' 0 v)) by
      funext v
      simp only [travel, backmap, pc_finer, step_zero, smul_smul, mul_comm B L']]
    refine h.2.travel_refine hl travel_zero ?_
    rwa [travel_deriv hB (diff_flow R hz)]

end Contract

private theorem uniform_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (Pt → Pt → E)) (h : ∀ z : Hy Pt, Ev (z ∈ Driver.shell) →
      JetAt Budget.base k 1 (f z) 0) :
    ∃ A : ℝ, Ev (∀ z ∈ Driver.shell, Size k (f z) A) := by
  obtain ⟨c, hc, _, ht⟩ := jetAt_uniform .base (· ∈ Driver.shell) (fun _ => k)
    (fun _ => 1) f (fun _ => 0) h
  obtain ⟨A, ha⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
  use A
  filter_upwards [ht, ha] with i ht ha z hz
  refine ⟨(ht z hz).1, (ht z hz).2.trans ?_⟩
  simpa using (le_abs_self _).trans ha

section AirShape
variable [GasAPI] {g : Hy Tensor} (h : Air a k g)
include h

private theorem early_sharp (t : ℝ) :
    ∃ A B : ℝ, Ev (∀ z ∈ Driver.shell, Sharp k g a.B t z A B) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Pt
  obtain ⟨A, ha⟩ := uniform_size (fun z v => tag g a.B t z (0, v)) (fun _ hz =>
    jet_pull_zero (h.jet_tag hz (.const t)) L)
  obtain ⟨B, hb⟩ := uniform_size (fun z v => travel g a.B t z (0, v)) (fun _ hz =>
    jet_pull_zero (h.jet_travel hz (.const t)) L)
  exact ⟨A, B, filter_all _ => fun z hz => ⟨(¡ha) _ hz, (¡hb) _ hz⟩⟩

/-- A macroscopic refinement of the gauge, and a contracting time step. -/
theorem Air.step {σ : ℝ} (hs : Side σ) :
    ∃ (t : ℝ) (B : Hy ℝ), σ * t ≤ 0 ∧ Ev (1 ≤ B) ∧ B ≲ a.B ∧ a.B ≲ B ∧
      Ev (Contracts k g B σ t) := by
  obtain ⟨C, hC, c⟩ := driver_sound.control (modeled_base h.modeled)
  obtain ⟨D, hD, d⟩ := driver_sound.slow h.modeled
  obtain ⟨T, hT, hd⟩ := long k hC.le D
  let t := -(σ*T)
  obtain ⟨M, N, hm⟩ := early_sharp h t
  let q := Real.exp (-(C*T))
  let L := max 1 (max (M/q) N)
  have hL : 1 ≤ L := le_max_left ..
  refine ⟨t, a.B * L, ?_, filter_all _ => one_le_mul_of_one_le_of_one_le ¡a.ge_one hL,
    ?_, ?_, ?_⟩
  · dsimp [t]
    rcases hs with rfl|rfl <;> simpa using hT.le
  · simpa only [mul_one] using (Bound.refl a.B).mul (.const L)
  · exact .of_le (a.pos.mono (·.le)) (a.pos.mono fun hp => le_mul_of_one_le_right hp.le hL)
  filter_upwards [a.pos, h.ready, c, d, hm] with i hp R c d hm
  refine contract R hT.le hD.le hs rfl (hd _ R c d) (by positivity) (fun z hz => ?_)
  have ht : |t| = T := by rw [show t = _ by rfl, abs_neg, abs_mul, hs.abs,
    abs_of_pos hT, one_mul]
  refine refine_sharp R (wide_domain hz) hp.ne' hL ?_
    ⟨(hm z hz).1.mono ?_, (hm z hz).2.mono ?_⟩
  · simpa only [growth, ht] using d.flow hz t
  · have hl : M ≤ q * L :=
      (div_le_iff₀' (Real.exp_pos _)).mp ((le_max_left ..).trans (le_max_right ..))
    exact hl.trans (mul_le_mul_of_nonneg_right
      (invJ_short R c hC.le (wide_domain hz) ht.le).1 (by positivity))
  · have hl : N ≤ L := (le_max_right ..).trans (le_max_right ..)
    exact hl.trans (le_mul_of_one_le_left (by positivity) (growth_ge k hD.le hT.le))

end AirShape

/-! ## Solution by contraction -/

private theorem complete : (phaseGauge (n := 4) 2 k).Complete :=
  phaseGauge_complete (by decide) Cyc.cdGauge_complete

private def UniqueFix (k : ℕ) (g : Tensor) (σ t : ℝ) (F U : Light) : Prop :=
  ride g F t U = U ∧ ∀ W, PhaseSpace k (opp σ) W → ride g F t W = W → W = U

private theorem Contracts.fix {g : Tensor} {B σ t L r : ℝ} {F : Light}
    (h : Contracts k g B σ t) (hb : 1 ≤ B)
    (hz : fine k (opp σ) B L (ride g F t 0) r) :
    ∃ U, fine k (opp σ) B L U (2*r) ∧ UniqueFix k g σ t F U :=
  fine_fixed complete hb hz (fun _ _ _ hu => by rw [ride_sub]; exact h hu)

variable {g : Hy Tensor} {B : Hy Launch} {F U : Hy Light}

section Fixed
variable [GasAPI] (h : Air a k g)
include h

private theorem solve_side {σ : ℝ} (hs : Side σ)
    (hf : Lamp a k c F) (hd : Ev (Dead (opp σ) F)) :
    ∃ U : Hy Light, Lamp a k c U ∧ Ev (Dead (opp σ) U) ∧ Ev (Advances g F U) := by
  obtain ⟨t, B, ht, hB, h₁, h₂, hc⟩ := h.step hs
  have h0 := h.lamp_ride (.const t) hf .zero
  have hz : ride g F t 0 ≲g[a.b, fine k (opp σ) B c.L] c.r :=
    (fine_iff hB h₁ h₂).mpr ⟨h0.shape,
      filter_all _ => dead_ride ¡h.ready hs ¡hd (fun _ _ _ => rfl) ht, h0.bound⟩
  obtain ⟨r, hz, hr⟩ := hz
  obtain ⟨U, hu⟩ := ev_exists.mp (filter_all _ => (¡hc).fix ¡hB ¡hz)
  have hg : U ≲g[a.b, fine k (opp σ) B c.L] c.r :=
    ⟨2*r, hu.mono (·.1), .mul_left (.const 2) hr⟩
  obtain ⟨hus, hud, hub⟩ := (fine_iff hB h₁ h₂).mp hg
  have hul : Lamp a k c U := ⟨hus, hub⟩
  refine ⟨U, hul, hud, ?_⟩
  have hw : Ev (∀ s : ℝ, |s| ≤ 1 → σ*s ≤ 0 → PhaseSpace k (opp σ) (ride g F s U)) := by
    refine ev_forall.mpr (fun s => ev_imp.mpr fun hs₁ => ev_imp.mpr fun hs₂ => ?_)
    exact ev_and.mpr ⟨(h.lamp_ride (bound_one_iff.mpr ⟨1, hs₁⟩) hf hul).mem,
      filter_all _ => dead_ride ¡h.ready hs ¡hd ¡hud ¡hs₂⟩
  exact filter_all _ => adv_of_fixed ¡h.ready (audible ¡hf.mem) (¡hu).2.1 (¡hu).2.2 ¡hw

/-- Construct a controlled solution by gluing. -/
theorem Air.construct (hk : 1 ≤ k) (hb : Lamp a k c B) (hf : Lamp a k c F) :
    ∃ U : Hy Light, Lamp a k c U ∧ Ev (SolWith g B F U) := by
  have hp := h.lamp_paced hf
  have hx {σ} (hs : Side σ) :=
    solve_side h hs (h.lamp_beam hb hp hs) (filter_all _ =>
      dead_beam hs (shape_beam ¡h.ready ¡hb.shape ¡hp.shape))
  obtain ⟨U, hu, hu', hu''⟩ := hx (.inl rfl)
  obtain ⟨W, hw, hw', hw''⟩ := hx (.inr rfl)
  have hr := ((h.lamp_center hb hp).add hu).add hw
  exact ⟨_, hr, filter_all _ => patch ¡h.ready ¡hb.shape (audible ¡hp.mem) ¡hu'' ¡hu'
    ¡hw'' ¡hw' (phase_mem_lower ¡hr.mem hk)⟩

end Fixed

theorem lamp_of_gauge {n : ℕ} {f : Hy (Phase n)} {r : Hy ℝ}
    (hf : f ≲g[a.b, phaseGauge 2 k] r) : Lamp a k (flat r) f :=
  ⟨hf.mem.mono Shape.of_mem, PBound.of_gauge hf⟩

/-- Existence in the basic class. -/
theorem Air.solve [GasAPI] (h : Air a 1 g)
    (hb : Ev ((phaseGauge 2 1).mem B)) (hf : Ev ((phaseGauge 2 1).mem F)) :
    Ev (SolWith g B F (solveWith g B F)) := by
  obtain ⟨r, hr⟩ := ev_exists.mp hb
  obtain ⟨s, hs⟩ := ev_exists.mp hf
  obtain ⟨U, _, hu⟩ := h.construct le_rfl (c := flat (max r s)) (B := B) (F := F)
    (lamp_of_gauge ⟨_, filter_all _ => phaseGauge_valid.mono ¡hr (le_max_left _ s), .rfl⟩)
    (lamp_of_gauge ⟨_, filter_all _ => phaseGauge_valid.mono ¡hs (le_max_right r _), .rfl⟩)
  exact hu.mono fun h => solveWith_spec ⟨_, h⟩

/-! ### A priori estimates -/

private theorem pbound_radius {n : ℕ} {f : Hy (Phase n)} (hf : PBound a k c f) :
    ∃ r : Hy ℝ, r ≲[a.b] c.r ∧ Ev (0 ≤ r ∧ ∀ x, x ≠ 0 → ∀ p, |f x p| ≤ r * wt c.L x) := by
  obtain ⟨A, ha, hp, hh⟩ := a.b.uniform (fun z : Pair n => z.1 ≠ 0)
    (fun z => ‖f z.1 z.2‖) (fun z => c.val z.1) (fun z hz => by
      simpa only [pc_zero] using! (hf z hz).val)
  refine ⟨A * |c.r|, .mul_left (a.b.bound_one.mpr ha) (.abs .rfl), ?_⟩
  filter_upwards [hp, hh] with i hp hh
  refine ⟨by positivity, fun x hx p => ?_⟩
  simpa only [Real.norm_eq_abs, c.spec, abs_mul, abs_of_pos (wt_pos ..), abs_abs, mul_assoc]
    using hh (x, p) hx

theorem order_zero {A : ℝ} (h : Ev (Barrier g A)) (hu : Ev (SolWith g B F U))
    (hb : PBound a k c B) (hf : PBound a k c F) :
    PBound a 0 c U := by
  obtain ⟨r, hr, hr'⟩ := pbound_radius hb
  obtain ⟨s, hs, hs'⟩ := pbound_radius hf
  intro z hz
  refine JetAt.of_order_zero (filter_all _ => cd_pc
    (((¡hu).phase.contDiffAt ¡hz).of_le (by simp))) ?_
  simp only [pc_zero, @Cost.spec c]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.mul
    (.mul_left (.const A) (hr.max hs)) .rfl)
  filter_upwards [hr', hs', h, hu, hz] with i hr hs h hu hz
  refine h.forced hu c.L (hr.1.trans (le_max_left _ s)) (fun x hx p _ => ?_) (fun x hx p _ => ?_)
    _ hz _
  · exact (hr.2 x hx p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (wt_pos ..).le)
  · exact (hs.2 x hx p).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (wt_pos ..).le)

/-- Full transport estimate. -/
theorem Air.estimate [GasAPI] (h : Air a k g) (hu : Ev (SolWith g B F U))
    (hb : Lamp a k c B) (hf : Lamp a k c F) :
    PBound a k c U := by
  obtain ⟨_, ha⟩ := barrier h.modeled
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact order_zero ha hu hb.bound hf.bound
  · obtain ⟨W, hw, hw'⟩ := h.construct hk hb hf
    exact hw.bound.congr (filter_all _ => (¡ha).unique ¡hw' ¡hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin
