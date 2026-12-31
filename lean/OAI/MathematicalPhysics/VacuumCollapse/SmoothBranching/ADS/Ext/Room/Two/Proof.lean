module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two.Synthesis

/-!
# Two moments: application of ray synthesis

This closes the `Theory` contract of `Core`, using `Synthesis`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZRead

/-!
# Geometry and regularity in the gnomonic chart
-/

section
open ZoomCalc
open scoped Matrix
open Set Filter

variable [Zoom] {T k : ℝ}

/-! ## Disk and germs -/

theorem disk_mono {r s : K} (hr : 0 ≤ r) (hs : r ≤ s) : disk r ⊆ disk s :=
  fun _ h => le_trans h (pow_le_pow_left₀ hr hs _)

theorem limited_disk {r : K} (hr : 0 ≤ r) (hl : Limited r)
    {q} (hq : q ∈ disk r) : Limited q :=
  limited_pi_iff.mpr fun i => hl.of_abs_le ((coord_disk hr hq i).trans (le_abs_self _))

theorem disk_near {r s : K} (hr : 0 ≤ r) (hs : r < s)
    {q} (hq : q ∈ disk r) : ∀ᶠ y in nhdsZ q, y ∈ disk s := by
  have h : 0 < s^2 - q ⬝ᵥ q :=
    sub_pos.mpr (lt_of_le_of_lt hq (pow_lt_pow_left₀ hs hr (by decide)))
  obtain ⟨p, hp⟩ := exists_low h.ne'
  have lim : LimZ (nhdsZ q) (fun y => y ⬝ᵥ y) (q ⬝ᵥ q) :=
    .sum (fun i _ => (LimZ.id.apply i).mul (LimZ.id.apply i))
  filter_upwards [lim.tendsto.eventually (eventually_high_nhdsZ p)] with y hy
  have hle := (abs_lt.mp (hy.abs_lt hp)).2
  rw [abs_of_pos h] at hle
  exact (sub_lt_sub_iff_right _ |>.mp hle).le

/-- A small-radius hypothesis. -/
def Local (r : K) := 0 ≤ r ∧ r ≤ 1 / 64

theorem Local.limited {r} (hr : Local r) {q} (hq : q ∈ disk r) : Limited q :=
  limited_disk hr.1 (Limited.one.of_le hr.1 (hr.2.trans (by norm_num))) hq

theorem Local.tile [TransferTheory] {r} (hr : Local r) {q} (hq : q ∈ disk r) :
    ∀ᶠ y in nhdsZ q, tile y = y := by
  filter_upwards [disk_near hr.1 (hr.2.trans_lt (show _ < 1 / 32 by norm_num)) hq] with y hy
  exact tile_eq (fun i => (coord_disk (by norm_num) hy i).trans_lt (by norm_num))

/-! ## Coefficient identities -/

theorem den_one_le (q) : 1 ≤ den q :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem den_pos (q) : 0 < den q := zero_lt_one.trans_le (den_one_le _)

theorem low_one {x : K} (hx : 1 ≤ x) : Low 0 x :=
  (show Low 0 (1 : K) by zprice []).of_abs_le ((abs_one).trans_le (hx.trans (le_abs_self _)))

theorem low_den (q) : Low 0 (den q) := low_one (den_one_le q)

theorem sq_factor (t) : factor t ^ 2 = 1 + t ^ 2 := K.sq_sqrt (by positivity)

theorem factor_pos (t) : 0 < factor t := by
  have h : 0 ≤ factor t := K.sqrt_nonneg _
  nlinarith [sq_factor t]

theorem low_factor (t) : Low 0 (factor t) :=
  low_one ((sq_le_sq₀ zero_le_one (factor_pos t).le).mp (by rw [sq_factor]; nlinarith))

theorem factor_neg (t) : factor (-t) = factor t := by simp only [factor, neg_sq]

theorem sigma_pos (q θ) : 0 < sigma q θ := div_pos (den_pos _) (factor_pos _)

theorem ray_pyth (q θ) :
    (q ⬝ᵥ omega θ)^2 + (impact q θ)^2 = q ⬝ᵥ q := by
  simp [impact, dotProduct, Fin.sum_univ_two, omega, normal]
  linear_combination ((q 0)^2 + (q 1)^2) * K.sin_sq_add_cos_sq θ

theorem Local.impact {r} (hr : Local r) {q} (hq : q ∈ disk r) (θ) :
    |impact q θ| < 1 / 16 := by
  refine lt_of_le_of_lt ?_ (hr.2.trans_lt (by norm_num))
  rw [← sq_le_sq₀ (abs_nonneg _) hr.1, sq_abs]
  exact le_trans ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (ray_pyth q θ)) hq

theorem gamma_tt (q) : gamma q 0 0 = -1 := rfl

theorem gamma_tx (q) (i : Fin 2) : gamma q 0 i.succ = 0 := by
  simp [gamma]

theorem gamma_xt (q) (i : Fin 2) : gamma q i.succ 0 = 0 := by
  simp [gamma]

theorem gamma_xx (q) (i j : Fin 2) :
    gamma q i.succ j.succ = ((if i = j then 1 else 0) - q i * q j / den q) / den q := by
  simp [gamma]

theorem gamma_symm (q) : (gamma q).IsSymm := by
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [gamma_tx, gamma_xt, gamma_xx, mul_comm, eq_comm]

theorem photon_symm (q θ) : (photon q θ).IsSymm := by
  ext a b; simp [photon, Matrix.vecMulVec, mul_comm]

theorem photon_tt (q θ) : photon q θ 0 0 = (sigma q θ)⁻¹ := by
  simp [photon, Matrix.vecMulVec, velocity]

theorem photon_xt (q θ) (i : Fin 2) : photon q θ i.succ 0 = omega θ i := by
  simp [photon, Matrix.vecMulVec, velocity, inv_mul_cancel_left₀ (sigma_pos q θ).ne']

theorem photon_xx (q θ) (i j : Fin 2) :
    photon q θ i.succ j.succ = sigma q θ * (omega θ i * omega θ j) := by
  have := sigma_pos q θ
  simp [photon, Matrix.vecMulVec, velocity]
  field_simp

def trL (q : KV 2) : KMat 3 3 →ₗ[K] K where
  toFun := tr q
  map_add' := by simp [tr, mul_add]
  map_smul' := by simp [tr]

theorem tr_eq (q M) :
    tr q M = -M 0 0 + ∑ i : Fin 2, ∑ j : Fin 2,
      gamma q i.succ j.succ * M j.succ i.succ := by
  simp only [tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 2),
    gamma_tt, gamma_tx, gamma_xt]
  simp

/-- Nullity, using the gnomonic metric. -/
theorem tr_photon (q θ) : tr q (photon q θ) = 0 := by
  rw [tr_eq, photon_tt]
  simp only [gamma_xx, photon_xx]
  let w := omega θ
  have alg (s d : K) :
      (∑ i : Fin 2, ∑ j : Fin 2,
        (((if i = j then 1 else 0) - q i * q j / d) / d) * (s * (w j * w i))) =
        s * (((w ⬝ᵥ w) - (q ⬝ᵥ w)^2 / d) / d) := by
    simp [Fin.sum_univ_two, dotProduct]
    ring
  rw [alg, show w ⬝ᵥ w = 1 from omega_unit θ, sigma]
  have := den_pos q
  have := factor_pos (impact q θ)
  field_simp
  rw [sq_factor, den]
  unfold w
  linarith [ray_pyth q θ]

def lowerL (q : KV 2) : KMat 3 3 →ₗ[K] KMat 3 3 where
  toFun := lower q
  map_add' := by simp [lower, mul_add, add_mul, smul_add]
  map_smul' := by intro c M; simp [lower]; exact smul_comm ..

theorem lower_symm (q) {M : KMat 3 3} (h : M.IsSymm) : (lower q M).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, gamma_symm, h, mul_assoc]

/-! ## Moment identities -/

theorem entry_integral (F : K → KMat 3 3) (i j) :
    integralZ circle F i j = ∫ᶻ θ, F θ i j ∂circle :=
  map_integralZ circle F (Matrix.entryLinearMap K K i j)

theorem symm_integral (F : K → KMat 3 3) (h : ∀ θ, (F θ).IsSymm) :
    (integralZ circle F).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [entry_integral, entry_integral]
  exact integralZ_congr fun θ _ => (h θ).apply i j

theorem zero_symm (u q) : (zeroMoment u q).IsSymm :=
  symm_integral _ (fun θ => (photon_symm q θ).smul _)

theorem first_symm (u q) : (firstMoment u q).IsSymm :=
  symm_integral _ (fun θ => (photon_symm q θ).smul _)

theorem tr_zeroMoment (u q) : tr q (zeroMoment u q) = 0 := by
  refine (map_integralZ _ _ (trL q)).trans ((integralZ_congr ?_).trans (integralZ_zero _))
  intro θ _
  dsimp only
  rw [map_smul, show trL q (photon q θ) = 0 from tr_photon .., smul_zero]

theorem zero_xt (u q) (i : Fin 2) :
    zeroMoment u q i.succ 0 = ∫ᶻ θ, u (θ, impact q θ) * omega θ i ∂circle := by
  rw [zeroMoment, entry_integral]
  simp only [Matrix.smul_apply, photon_xt, smul_eq_mul]

theorem zero_xx (u q) (i j : Fin 2) :
    (den q)⁻¹ * zeroMoment u q i.succ j.succ =
      ∫ᶻ θ, u (θ, impact q θ) * ((factor (impact q θ))⁻¹ * (omega θ i * omega θ j)) ∂circle := by
  rw [zeroMoment, entry_integral, ← integralZ_const_mul]
  refine integralZ_congr fun θ _ => ?_
  simp only [Matrix.smul_apply, photon_xx, smul_eq_mul, sigma]
  have := den_pos q
  field_simp

/-! ## Regularity -/

theorem Profile.reg {u} (hu : Profile T k u) : Reg T k univ u := hu.toRegular.reg

theorem Profile.mono {u} (hu : Profile T k u) {p : ℝ} (h : p ≤ k) : Profile T p u :=
  ⟨(hu.reg.mono h).regular, hu.periodic⟩

theorem reg_den : Reg 0 0 mild den :=
  Reg.one.add (.sum fun i _ => (Reg.mildId.apply i).mull (Reg.mildId.apply i))

variable [ArcTheory]

theorem reg_den_inv : Reg 0 0 mild (fun q => (den q)⁻¹) :=
  reg_den.inv0 (fun _ _ => low_den _)

theorem reg_gamma : Reg 0 0 mild gamma := by
  apply Reg.matrix; intro a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp only [gamma_tt, gamma_tx, gamma_xt, gamma_xx]
  · exact Reg.one.neg
  · exact .zero
  · exact .zero
  · rename_i i j
    simp only [div_eq_mul_inv]
    refine (Reg.sub ?_ (((Reg.mildId.apply i).mull (Reg.mildId.apply j)).mull
      reg_den_inv)).mull reg_den_inv
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact .one
    · simp only [ite_eq_right h]; exact .zero

variable [ElemTheory]

theorem reg_vol_inv : Reg 0 0 mild (fun q => (vol q)⁻¹) := by
  have h := reg_den.sqrt0 (fun _ _ => low_den _)
  simp only [vol, inv_pow, inv_inv]
  simp only [pow_succ, pow_zero, one_mul]
  exact (h.mull h).mull h

theorem reg_lower {M : KV 2 → KMat 3 3} (hM : Reg T k mild M) (hT : 0 ≤ T) :
    Reg T k mild (fun q => lower q (M q)) := by
  have hg := reg_gamma.thin hT
  refine (reg_vol_inv.thin hT).smull (Reg.matrix fun a b => ?_)
  simp only [Matrix.mul_apply]
  exact Reg.sum fun i _ => (Reg.sum fun j _ => (hg.entry a j).mull (hM.entry j i)).mulr
    (hg.entry i b)

theorem reg_factor : Reg 0 0 mild factor := by
  unfold factor
  simp only [sq]
  exact (Reg.one.add (Reg.mildId.mull Reg.mildId)).sqrt0
    (fun _ _ => low_one (le_add_of_nonneg_right (mul_self_nonneg _)))

theorem reg_factor_inv : Reg 0 0 mild (fun t => (factor t)⁻¹) :=
  reg_factor.inv0 (fun _ _ => low_factor _)

theorem reg_omega_joint : Reg 0 0 mild (fun z : KV 2 × K => omega z.2) :=
  reg_omega.thru Reg.mildId.snd

theorem reg_impact : Reg 0 0 mild (fun z : KV 2 × K => impact z.1 z.2) := by
  have h : Reg 0 0 mild (fun z : KV 2 × K => normal z.2) :=
    (reg_omega_joint.apply 1).neg.vec (reg_omega_joint.apply 0)
  unfold impact dotProduct
  exact Reg.sum fun i _ => (Reg.mildId.fst.apply i).mull (h.apply i)

theorem reg_line {u : Weight} (hu : Reg T k univ u) (hT : 0 ≤ T) :
    Reg T k mild (fun z : KV 2 × K => u (z.2, impact z.1 z.2)) :=
  hu.global_comp (Reg.mildId.snd.pair reg_impact) hT

theorem reg_sigma : Reg 0 0 mild (fun z : KV 2 × K => sigma z.1 z.2) := by
  simp only [sigma, div_eq_mul_inv]
  exact (reg_den.mild_comp Reg.mildId.fst le_rfl).mull (reg_factor_inv.mild_comp reg_impact le_rfl)

theorem reg_sigma_inv : Reg 0 0 mild (fun z : KV 2 × K => (sigma z.1 z.2)⁻¹) := by
  simp only [sigma, inv_div]
  simp only [div_eq_mul_inv]
  exact (reg_factor.mild_comp reg_impact le_rfl).mull (reg_den_inv.mild_comp Reg.mildId.fst le_rfl)

theorem reg_photon : Reg 0 0 mild (fun z : KV 2 × K => photon z.1 z.2) := by
  have hv : Reg 0 0 mild (fun z : KV 2 × K => velocity z.1 z.2) := by
    refine Reg.pi fun a => ?_
    cases a using Fin.cases with
    | zero => exact Reg.one
    | succ i =>
      simp only [velocity, ktx_succ, Pi.smul_apply, smul_eq_mul]
      exact reg_sigma.mull (reg_omega_joint.apply i)
  exact reg_sigma_inv.smull (Reg.matrix fun a b => (hv.apply a).mull (hv.apply b))

theorem reg_zero [GenericTheory] [IntegrationTheory]
    {u} (hu : Reg T k univ u) (hT : 0 ≤ T) :
    Reg T k mild (zeroMoment u) :=
  ((reg_line hu hT).smulr (reg_photon.thin hT)).int_mild hT circle_price circle_mild

end

/-!
# Current and shear potentials

Elementary rectangular primitives give stream functions for divergence-free
fields. For fields divergence-free to a price in a disk, we still get
streams to that price. We choose the order of primitives to recover
off-diagonal components exactly; then symmetric stress columns have
stream functions forming an exactly divergence-free field, so we can
take a double potential.

Estimates are implemented by integration in the zoom field.
-/

section
open ZoomCalc
open scoped Matrix
open Set Filter

variable [Zoom]

def ax (i : Fin 2) : KV 2 := Pi.single i 1

def perp (i : Fin 2) : KV 2 := rot (ax i)

@[simp] theorem ax_same (i) : ax i i = 1 := Pi.single_eq_same ..

theorem ax_ne {i j} (h : i ≠ j) : ax i j = 0 := Pi.single_eq_of_ne h.symm 1

theorem perp_zero : perp 0 = ax 1 := by
  funext i; fin_cases i <;> simp [perp, rot, ax]

theorem perp_one : perp 1 = -ax 0 := by
  funext i; fin_cases i <;> simp [perp, rot, ax]

theorem price_ax (i) : Price 0 (ax i) := by
  intro j
  by_cases h : i = j
  · rw [h, ax_same]; exact .one
  · rw [ax_ne h]; exact .zero

namespace Stream

def pinch (i : Fin 2) (q : KV 2) (t : K) :=
  q + ((t - 1) * q i) • ax i

theorem pinch_one (i q) : pinch i q 1 = q := by simp [pinch]

theorem reg_pinch (i) : Reg 0 0 mild (fun z : KV 2 × K => pinch i z.1 z.2) :=
  Reg.mildId.fst.add (((Reg.mildId.snd.sub Reg.one).mull (Reg.mildId.fst.apply i)).smull
    (Reg.const (price_ax i)))

theorem price_pinch (i) {q t} (hq : Price 0 q) (ht : Price 0 t) :
    Price 0 (pinch i q t) :=
  (reg_pinch i).price (x := (q, t)) ⟨hq, ht⟩

theorem pinch_disk (i) {r q} (hq : q ∈ disk r) {t} (ht : t ∈ Icc 0 1) :
    pinch i q t ∈ disk r := by
  apply le_trans _ hq
  apply Finset.sum_le_sum
  intro j _
  rw [pinch, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [ax_same, mul_one, sub_mul, one_mul, add_sub_cancel,
      ← sq, mul_pow, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
  · rw [ax_ne h, mul_zero, add_zero]

theorem pinch_same (i q t) (s : K) :
    pinch i (q + s • ax i) t = pinch i q t + s • t • ax i := by
  simp [pinch]; module

theorem pinch_ne {i j} (h : i ≠ j) (q t) (s : K) :
    pinch i (q + s • ax j) t = pinch i q t + s • ax j := by
  simp [pinch, ax_ne h.symm]; abel

theorem pinch_add (i q t) (s : K) :
    pinch i q (t + s) = pinch i q t + s • q i • ax i := by
  unfold pinch; module

abbrev Scalar := KV 2 → K

def d (i : Fin 2) (f : Scalar) (q) := difZ f q (ax i)

abbrev unit : MeasureZ K := boxZ 0 1

theorem unit_mass : unit.mass = 1 := (boxZ_mass_k ..).trans (sub_zero _)

theorem unit_set : unit.set = Icc 0 1 := (boxZ_set_k ..).trans (uIcc_of_le zero_le_one)

theorem unit_mild : unit.set ⊆ mild := by
  rw [unit_set]
  exact fun _ h => Price.one.of_le h.1 h.2

def core (i) (f : Scalar) (q : KV 2) (t : K) :=
  q i * f (pinch i q t)

def prim (i) (f : Scalar) (q) := integralZ unit (core i f q)

theorem prim_add (i f g q) : prim i (fun x => f x + g x) q = prim i f q + prim i g q := by
  unfold prim core; simp only [mul_add, integralZ_add]

variable {T k : ℝ} {q : KV 2} {f : Scalar}

theorem prim_zero (hq : Price 0 q) (hf : ∀ x, Price 0 x → f x = 0) (i) :
    prim i f q = 0 := by
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  intro t ht
  rw [core, hf _ (price_pinch i hq (unit_mild ht)), mul_zero]

theorem fiber {g : KV 2 → K → K} (hr : Reg T k mild (fun z : KV 2 × K => g z.1 z.2))
    (hq : Price 0 q) : LiftsOn (g q) unit.set :=
  hr.lifts.comp ((LiftsOn.const q).pair .id) (fun _ h => ⟨hq, unit_mild h⟩)

theorem hs_d [ArcTheory] (hf : Reg T k mild f) (hq : Price 0 q) (i) :
    HasDifZ f q (ax i) (d i f q) := (hf.atZ hq).hasDifZ _

section
variable [ArcTheory] (hT : 0 ≤ T)
include hT

theorem reg_d (hf : Reg T k mild f) (i) : Reg T (k - T) mild (d i f) :=
  hf.dif (stable_mild hT) (price_ax i)

theorem reg_core (hf : Reg T k mild f) (i) :
    Reg T k mild (fun z : KV 2 × K => core i f z.1 z.2) :=
  ((Reg.mildId.fst.apply i).thin hT).mull (hf.mild_comp (reg_pinch i) hT)

variable [IntegrationTheory]

theorem reg_prim [GenericTheory] (hf : Reg T k mild f) (i) :
    Reg T k mild (prim i f) :=
  (reg_core hT hf i).int_mild hT (unit_mass.symm ▸ Price.one) unit_mild

theorem price_prim [GenericTheory] (hf : Reg T k mild f)
    {r : K} {k' : ℝ} (hp : ∀ x ∈ disk r, Price k' (f x))
    (hq : Price 0 q) (hqr : q ∈ disk r) (i) :
    Price k' (prim i f q) := by
  refine (price_integralZ_finite (unit_mass.symm ▸ Price.one)
    (fiber (g := core i f) (reg_core hT hf i) hq) (q := k') ?_).mono (by simp)
  rw [unit_set]
  exact fun _ ht => ((hq.apply i).mul (hp _ (pinch_disk i hqr ht))).mono (by simp)

omit [ArcTheory] hT in
theorem ftc {g h : K → K} (hg : LiftsOn g unit.set) (hh : LiftsOn h unit.set)
    (hd : ∀ t, Price 0 t → HasDifZ g t 1 (h t)) :
    integralZ unit h = g 1 - g 0 := by
  have hus : unit.set = uIcc 0 1 := boxZ_set_k ..
  refine integralZ_eq_sub (hus ▸ hg) (hus ▸ hh)
    (fun _ ht => hd _ (unit_mild (hus.symm ▸ uIoo_subset_uIcc_self ht)))

omit [IntegrationTheory] hT in
theorem dif_pinch (hf : Reg T k mild f) (hq : Price 0 q)
    {t} (ht : Price 0 t) (i) :
    HasDifZ (fun s => f (pinch i q s)) t 1 (core i (d i f) q t) := by
  refine ((hs_d hf (price_pinch i hq ht) i).dir_smul (q i)).congr_line
    (.of_forall fun s => ?_)
  rw [smul_eq_mul, mul_one, pinch_add]

theorem prim_d (hf : Reg T k mild f) (hq : Price 0 q) (i) :
    prim i (d i f) q = f q - f (pinch i q 0) := by
  have hg := fiber (g := fun x t => f (pinch i x t))
    (hf.mild_comp (reg_pinch i) hT) hq
  simpa only [prim, pinch_one] using ftc hg
    (fiber (g := core i (d i f)) (reg_core hT (reg_d hT hf i) i) hq)
    (fun _ ht => dif_pinch hf hq ht i)

theorem dif_cross (hf : Reg T k mild f) (hq : Price 0 q) {i j} (hne : i ≠ j) :
    HasDifZ (prim i f) q (ax j) (prim i (d j f) q) := by
  refine ((reg_core hT hf i).dif_int_mild hT unit_mild hq (ax j)).congr_value
    (integralZ_congr fun t ht => ?_)
  have h : HasDifZ (fun x => f (pinch i x t)) q (ax j) (d j f (pinch i q t)) :=
    (hs_d hf (price_pinch i hq (unit_mild ht)) j).congr_line
      (.of_forall fun _ => (congrArg f (pinch_ne hne _ _ _)).symm)
  unfold core
  rw [((HasDifZ.id.apply i).mul h).difZ, ax_ne hne.symm, zero_mul, zero_add]

theorem dif_prim (hf : Reg T k mild f) (hq : Price 0 q) (i) :
    HasDifZ (prim i f) q (ax i) (f q) := by
  let g (t) := f (pinch i q t)
  let h := core i (d i f) q
  have hg : LiftsOn g unit.set := fiber (g := fun x t => f (pinch i x t))
    (hf.mild_comp (reg_pinch i) hT) hq
  have hh : LiftsOn h unit.set :=
    fiber (g := core i (d i f)) (reg_core hT (reg_d hT hf i) i) hq
  have eq := ftc (LiftsOn.id.mul hg)
    (((LiftsOn.const 1).mul hg).add (LiftsOn.id.mul hh))
    (fun _ ht => HasDifZ.id.mul (dif_pinch hf hq ht i))
  rw [zero_mul, sub_zero, show 1 * g 1 = f q by simp [g, pinch_one]] at eq
  refine ((reg_core hT hf i).dif_int_mild hT unit_mild hq (ax i)).congr_value
    ((integralZ_congr ?_).trans eq)
  intro t ht
  have hd : HasDifZ (fun x => f (pinch i x t)) q (ax i) (t * d i f (pinch i q t)) :=
    ((hs_d hf (price_pinch i hq (unit_mild ht)) i).dir_smul t).congr_line
      (.of_forall fun _ => (congrArg f (pinch_same ..)).symm)
  dsimp only [g, h, core]
  rw [((HasDifZ.id.apply i).mul hd).difZ, ax_same, mul_left_comm (q i)]

end

/-- Generic order for primitives. Produces a potential whose `i` derivative
is `-g` and whose `j` derivative is approximately `f`. -/
def pot (i j) (f g : Scalar) (q) := prim j f (pinch i q 0) - prim i g q

section
variable [ArcTheory] [IntegrationTheory] (hT : 0 ≤ T) {g : Scalar}
include hT

theorem reg_pot [GenericTheory] (hf : Reg T k mild f) (hg : Reg T k mild g) (i j) :
    Reg T k mild (pot i j f g) :=
  ((reg_prim hT hf j).mild_comp ((reg_pinch i).slice_mild .zero) hT).sub (reg_prim hT hg i)

theorem pot_same (hg : Reg T k mild g) (hq : Price 0 q) (f i j) :
    HasDifZ (pot i j f g) q (ax i) (-g q) := by
  have h : HasDifZ (fun x => prim j f (pinch i x 0)) q (ax i) 0 :=
    (HasDifZ.dir_zero (prim j f) (pinch i q 0)).congr_line
      (.of_forall fun s => by rw [pinch_same, zero_smul])
  exact (h.sub (dif_prim hT hg hq i)).congr_value (zero_sub _)

theorem pot_cross (hf : Reg T k mild f) (hg : Reg T k mild g)
    (hq : Price 0 q) {i j} (hne : i ≠ j) :
    HasDifZ (pot i j f g) q (ax j)
      (f q - prim i (fun x => d i f x + d j g x) q) := by
  have h : HasDifZ (fun x => prim j f (pinch i x 0)) q (ax j) (f (pinch i q 0)) :=
    (dif_prim hT hf (price_pinch i hq .zero) j).congr_line
      (.of_forall fun _ => by rw [pinch_ne hne])
  refine (h.sub (dif_cross hT hg hq hne)).congr_value ?_
  rw [prim_add, prim_d hT hf hq]; abel

end

def div (F : Fin 2 → Scalar) (q) := d 0 (F 0) q + d 1 (F 1) q

/-- Exact in the component other than `i`. -/
def potential (i : Fin 2) (F : Fin 2 → Scalar) : Scalar :=
  if i = 0 then pot 0 1 (F 0) (F 1) else fun x => -pot 1 0 (F 1) (F 0) x

section
variable [ArcTheory] [IntegrationTheory] {F : Fin 2 → Scalar}
  (hT : 0 ≤ T) (hF : ∀ i, Reg T k mild (F i))
include hT hF

theorem potential_dif (hq : Price 0 q) (i j) :
    HasDifZ (potential i F) q (perp j)
      (F j q - if i = j then prim i (div F) q else 0) := by
  have hneg {f : Scalar} {a} (h : HasDifZ f q (ax 0) a) :
      HasDifZ f q (perp 1) (-a) := by simpa [perp_one] using h.dir_smul (-1)
  fin_cases i <;> fin_cases j <;> simp [potential, perp_zero]
  · exact pot_cross hT (hF 0) (hF 1) hq (by decide)
  · simpa using hneg (pot_same hT (hF 1) hq (F 0) 0 1)
  · simpa using (pot_same hT (hF 0) hq (F 1) 1 0).neg
  · rw [show div F = fun x => d 1 (F 1) x + d 0 (F 0) x from funext fun _ => add_comm ..]
    simpa using (hneg (pot_cross hT (hF 1) (hF 0) hq
      (by decide : (1 : Fin 2) ≠ 0))).neg

variable [GenericTheory]

theorem reg_potential (i) : Reg T k mild (potential i F) := by
  unfold potential
  split
  · exact reg_pot hT (hF 0) (hF 1) _ _
  · exact (reg_pot hT (hF 1) (hF 0) _ _).neg

theorem potential_error {r} (hr : Local r)
    {k' : ℝ} (hp : ∀ x ∈ disk r, Price k' (div F x))
    (hq : q ∈ disk r) (i j) :
    Price k' (F j q - difZ (potential i F) q (perp j)) := by
  have hl := (hr.limited hq).price
  rw [(potential_dif hT hF hl i j).difZ, sub_sub_cancel]
  split
  · have hd : Reg T (k - T) mild (div F) :=
      (reg_d hT (hF 0) 0).add (reg_d hT (hF 1) 1)
    exact price_prim hT hd hp hl hq i
  · exact .zero

end

def curl (f : Scalar) (j) (q) := difZ f q (perp j)

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem double_potential {r} (hr : Local r) (hT : 0 ≤ T)
    {k' : ℝ} {F : Fin 2 → Fin 2 → Scalar}
    (hF : ∀ j i, Reg T k mild (F j i))
    (hs : ∀ q, F 0 1 q = F 1 0 q)
    (hp : ∀ j x, x ∈ disk r → Price k' (div (F j) x)) :
    ∃ f, Reg T k mild f ∧ ∀ q ∈ disk r, ∀ j i,
      Price k' (F j i q - curl (curl f j) i q) := by
  let P (j) := potential j (F j)
  have hP (j) : Reg T k mild (P j) := reg_potential hT (hF j) j
  have hd (x) (hx : Price 0 x) : div P x = 0 := by
    have h₀ : difZ (P 0) x (-ax 0) = F 0 1 x := by
      simpa [perp_one] using (potential_dif hT (hF 0) hx 0 1).difZ
    have h₁ : difZ (P 1) x (ax 1) = F 1 0 x := by
      simpa [perp_zero] using (potential_dif hT (hF 1) hx 1 0).difZ
    rw [((hP 0).atZ hx).difZ_dir_neg] at h₀
    rw [div, d, d, h₁, ← hs, ← h₀, add_neg_cancel]
  refine ⟨_, reg_potential hT hP 0, fun q hq j i => ?_⟩
  have hc : curl (potential 0 P) j =ᶠ[nhdsZ q] P j := by
    filter_upwards [disc_mem_nhdsZ T] with x hx
    have hm : Price 0 x := stable_mild hT (hr.limited hq).price hx
    rw [curl, (potential_dif hT hP hm 0 j).difZ, prim_zero hm hd]
    simp
  rw [curl, difZ_congr hc]
  exact potential_error hT (hF j) hr (hp j) hq j i

/-! ## Stress blocks -/

def flux (M : KV 2 → KMat 3 3) (i : Fin 2) (q) := M q i.succ 0

def reduced (M : KV 2 → KMat 3 3) (q) := (den q)⁻¹ • M q

def shear (M : KV 2 → KMat 3 3) (j i : Fin 2) (q) :=
  reduced M q i.succ j.succ

theorem potentials {r k'} (hr : Local r) (hT : 0 ≤ T)
    {M} (hM : Stress T k M) (ha : ApproxTT r k' M) :
    ∃ f g, Reg T k mild f ∧ Reg T k mild g ∧
      (∀ q ∈ disk r, ∀ i, Price k' (flux M i q - curl f i q)) ∧
      (∀ q ∈ disk r, ∀ j i, Price k' (shear M j i q - curl (curl g j) i q)) := by
  have hm : Reg T k mild M := hM.toRegular.reg.restr (subset_univ _)
  have hf (i) : Reg T k mild (flux M i) := hm.entry _ _
  have hrm : Reg T k mild (reduced M) := (reg_den_inv.thin hT).smull hm
  have col (N : KV 2 → KMat 3 3) (hN : Reg T k mild N)
      {q} (hq : q ∈ disk r) (a) :
      div (fun i x => N x i.succ a) q = ∑ i, difZ N q (ax i) i.succ a := by
    rw [div, d, d, Fin.sum_univ_two]
    have h i := (((hN.atZ (hr.limited hq).price).hasDifZ (ax i)).linear
      (Matrix.entryLinearMap K K i.succ a)).difZ
    exact congrArg₂ (· + ·) (h 0) (h 1)
  have hf' (q) (hq : q ∈ disk r) : Price k' (div (flux M) q) := by
    rw [show div (flux M) q = dive M q 0 from col M hm hq 0]
    exact (ha.divergence q hq).apply 0
  have hs (j i) : Reg T k mild (shear M j i) := hrm.entry _ _
  have hs' (j q) (hq : q ∈ disk r) : Price k' (div (shear M j) q) := by
    rw [show div (shear M j) q = dive M q j.succ by
      rw [dive, ktx_succ]
      exact col _ hrm hq j.succ]
    exact (ha.divergence q hq).apply j.succ
  have hsym (q) : (reduced M q).IsSymm := (hM.symm q).smul _
  obtain ⟨g, hg, hg'⟩ := double_potential hr hT hs (fun q => (hsym q).apply _ _) hs'
  exact ⟨_, _, reg_potential hT hf 0, hg,
    fun _ hq => potential_error hT hf hr hf' hq 0, hg'⟩

end Stream

end

/-!
# Zeroth moment

Scalar ray synthesis, differentiated once and twice, gives access to
flux and shear respectively, separated by line reversal. Thus we can
recover the stress from its potentials up to trace-divergence errors.
-/

section
open ZoomCalc
open scoped Matrix
open Set Filter Two.Stream Two.Bracket
open scoped ContDiff

section
variable [Zoom] {T k : ℝ}

/-! ## Differentiating scalar synthesis -/

def back (u : Weight) (q) := ∫ᶻ θ, u (θ, impact q θ) ∂circle

def vert (u : Weight) (z) := difZ u z (0, 1)

theorem Profile.vert [ArcTheory] {u} (hu : Profile T k u) :
    Profile T (k - T) (vert u) := by
  refine ⟨(hu.reg.dif stable_univ (Price.zero.pair Price.one)).regular,
    fun θ b z hz => difZ_congr_line (.of_forall fun t => ?_)⟩
  simpa using hu.periodic θ (b + t) z hz

def see (q : KV 2) (h : K → K) (u : Weight) :=
  ∫ᶻ θ, u (θ, impact q θ) * h θ ∂circle

section
variable {u : Weight} [ArcTheory]

theorem dif_line (hu : Profile T k u) (i q θ) :
    HasDifZ (fun x => u (θ, impact x θ)) q (perp i)
      (omega θ i * vert u (θ, impact q θ)) := by
  have h : perp i ⬝ᵥ normal θ = omega θ i := by
    fin_cases i <;> simp [perp_zero, perp_one, ax, omega, normal]
  refine (((hu.reg.atZ trivial).hasDifZ (0, 1)).dir_smul (omega θ i)).congr_line
    (.of_forall fun t => ?_)
  simp [impact, add_dotProduct, smul_dotProduct, h]

variable [ElemTheory] [IntegrationTheory] (hT : 0 ≤ T)
include hT

theorem curl_back (hu : Profile T k u) {q} (hq : Price 0 q) (j) :
    curl (back u) j q = see q (fun θ => omega θ j) (vert u) := by
  refine ((reg_line hu.reg hT).dif_int_mild hT circle_mild hq (perp j)).difZ.trans
    (integralZ_congr fun θ _ => ?_)
  exact (dif_line hu j q θ).difZ.trans (mul_comm ..)

theorem curl_back₂ (hu : Profile T k u) {q} (hq : Price 0 q) (j i) :
    curl (curl (back u) j) i q =
      see q (fun θ => omega θ i * omega θ j) (vert (vert u)) := by
  have h : curl (back u) j =ᶠ[nhdsZ q] fun x => see x (fun θ => omega θ j) (vert u) := by
    filter_upwards [disc_mem_nhdsZ T] with x hx
    exact curl_back hT hu (stable_mild hT hq hx) j
  have hf := (reg_line hu.vert.reg hT).mulr ((reg_omega_joint.apply j).thin hT)
  refine (difZ_congr h (perp i)).trans
    ((hf.dif_int_mild hT circle_mild hq (perp i)).difZ.trans (integralZ_congr fun θ _ => ?_))
  dsimp only
  rw [((dif_line hu.vert i q θ).mul (HasDifZ.const _)).difZ]
  ring

end

/-! ## Reverberation under line reversal -/

def twist (u : Weight) : Weight := fun z => u (z.1 + K.pi, -z.2)

theorem Profile.twist {u} (hu : Profile T k u) : Profile T k (twist u) := by
  refine ⟨(hu.reg.pre (by zread)
    (fun _ _ => (Hol.id.fst.add (.const K.pi)).pair Hol.id.snd.neg)
    ?_ (mapsTo_univ _ _)).regular, ?_⟩
  · intro z _ y hy
    have h := mem_disc.mp hy
    rw [mem_disc, Prod.mk_sub_mk, add_sub_add_right_eq_sub, neg_sub_neg]
    exact h.fst.pair h.snd.sub_symm
  · intro θ b z hz
    rw [Two.twist, Two.twist, add_right_comm, hu.periodic _ _ _ hz]

theorem omega_pi (θ) : omega (θ + K.pi) = -omega θ := by
  funext i
  fin_cases i <;> simp [omega, K.cos_add, K.sin_add]

theorem impact_pi (q θ) : impact q (θ + K.pi) = -impact q θ := by
  rw [impact, impact, ← rot_omega, omega_pi, ← neg_one_smul K (omega θ),
    rot_smul, rot_omega, neg_one_smul, dotProduct_neg]

theorem impact_periodic (q θ) :
    impact q (θ + 2 * K.pi) = impact q θ := by
  rw [two_mul, ← add_assoc, impact_pi, impact_pi, neg_neg]

def blend (u v : Weight) : Weight :=
  fun z => (1 / 2) * ((u z - twist u z) + (v z + twist v z))

theorem Profile.blend {u v} (hu : Profile T k u) (hv : Profile T k v) :
    Profile T k (blend u v) := by
  refine ⟨((Reg.const ?_).mull ((hu.reg.sub hu.twist.reg).add
    (hv.reg.add hv.twist.reg))).regular, ?_⟩
  · zprice []
  · intro θ b z hz
    rw [Two.blend, Two.blend, hu.periodic _ _ _ hz, hv.periodic _ _ _ hz,
      hu.twist.periodic _ _ _ hz, hv.twist.periodic _ _ _ hz]

theorem see_blend (q h u v) :
    see q h (blend u v) =
      (1 / 2) * ((see q h u - see q h (twist u)) + (see q h v + see q h (twist v))) := by
  simp only [see, blend, mul_assoc, add_mul, sub_mul, integralZ_const_mul, integralZ_add,
    integralZ_sub]

section
variable [IntegrationTheory] {h : K → K} {u v : Weight}

theorem see_twist (hu : Profile T k u) (q)
    (hl : Lifts h) (e : Bool) (hp : ∀ θ, h (θ + K.pi) = sign e * h θ) :
    sign e * see q h (twist u) = see q h u := by
  let g (θ) := u (θ, impact q θ) * h θ
  have hg : Lifts g := by
    refine (hu.toRegular.lifts.comp (f := fun θ => (θ, impact q θ)) ?_ (mapsTo_univ _ _)).mul hl
    unfold impact dotProduct normal; zread
  have hgp : Function.Periodic g (2 * K.pi) := by
    intro θ
    have hu' := hu.periodic θ (impact q θ) 1 IntK.one
    rw [mul_one] at hu'
    unfold g
    rw [impact_periodic, hu', two_mul, ← add_assoc, hp, hp,
      ← mul_assoc (sign e), ← sq, sign_sq, one_mul]
  refine Eq.trans ?_ (circle_translate hg hgp K.pi)
  simp only [see, twist, ← integralZ_const_mul, g, hp, impact_pi]
  exact integralZ_congr fun _ _ => mul_left_comm ..

theorem see_blend_parity (hu : Profile T k u) (hv : Profile T k v) (q)
    (hl : Lifts h) (e : Bool) (hp : ∀ θ, h (θ + K.pi) = sign e * h θ) :
    see q h (blend u v) = see q h (if e then v else u) := by
  have h₁ := see_twist hu q hl e hp
  have h₂ := see_twist hv q hl e hp
  rw [see_blend, ← h₁, ← h₂]
  cases e
  · rw [ite_eq_right (by decide), ← h₁]; simp [sign]; ring
  · rw [ite_eq_left rfl, ← h₂]; simp [sign]; ring

theorem blend_flux (hu : Profile T k u) (hv : Profile T k v) (q i) :
    flux (zeroMoment (blend u v)) i q = see q (fun θ => omega θ i) u := by
  rw [flux, zero_xt]
  exact see_blend_parity hu hv q (h := fun θ => omega θ i)
    (by unfold omega; zread) false (fun θ => by simp [omega_pi, sign])

theorem blend_shear (hu : Profile T k u) (hv : Profile T k v) (q j i) :
    shear (zeroMoment (blend u v)) j i q =
      see q (fun θ => (factor (impact q θ))⁻¹ * (omega θ i * omega θ j)) v := by
  rw [shear, reduced, Matrix.smul_apply, smul_eq_mul, zero_xx]
  refine see_blend_parity hu hv q
    (h := fun θ => (factor (impact q θ))⁻¹ * (omega θ i * omega θ j)) ?_ true ?_
  · have hf : Lifts factor := by unfold factor; zread
    have hl : Lifts (fun θ => factor (impact q θ)) := by
      unfold impact dotProduct normal; zread [hf]
    exact (hl.inv (fun _ _ => (factor_pos _).ne')).mul (by unfold omega; zread)
  · intro θ; simp [omega_pi, impact_pi, factor_neg, sign]

end

/-! ## Synthesizing both potentials -/

def enrich (v : Weight) : Weight := fun z => factor (wrap z.2) * v z

theorem Profile.enrich [TransferTheory] [ElemTheory] [ArcTheory] {v}
    (hv : Profile T k v) (hT : 0 ≤ T) : Profile T k (enrich v) := by
  have hw : Reg 0 0 univ (fun z : K × K => wrap z.2) :=
    reg_wrap.pre LiftsOn.id.snd (fun _ _ => Hol.id.snd)
      (fun _ _ _ h => (mem_disc.mp h).snd) (mapsTo_univ _ _)
  refine ⟨(((reg_factor.mild_comp hw le_rfl).thin hT).mull hv.reg).regular, ?_⟩
  intro θ b z hz
  exact congrArg (_ * ·) (hv.periodic _ _ _ hz)

theorem two_streams [TransferTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
    (hT : 0 ≤ T) {u v} (hu : Profile T k u) (hv : Profile T k v)
    {r} (hr : Local r) :
    ∃ w, Profile T (k - T - T) w ∧ ∀ q ∈ disk r,
      (∀ i, flux (zeroMoment w) i q = curl (back u) i q) ∧
      (∀ j i, shear (zeroMoment w) j i q = curl (curl (back v) j) i q) := by
  have h₁ : Profile T (k - T - T) (vert u) := hu.vert.mono (by linarith)
  have h₂ := hv.vert.vert.enrich hT
  refine ⟨_, h₁.blend h₂, fun q hq => ⟨fun i => ?_, fun j i => ?_⟩⟩
  · rw [blend_flux h₁ h₂, curl_back hT hu (hr.limited hq).price]
  · rw [blend_shear h₁ h₂, curl_back₂ hT hv (hr.limited hq).price]
    refine integralZ_congr fun θ _ => ?_
    dsimp only [enrich]
    rw [wrap_eq (hr.impact hq θ)]
    have := factor_pos (impact q θ)
    field_simp

/-! ## Recovery from the blocks -/

theorem price_blocks [ArcTheory] {q} (hq : Price 0 q)
    {M N : KV 2 → KMat 3 3} (hM : (M q).IsSymm) (hN : (N q).IsSymm)
    {p : ℝ} (ht : Price p (tr q (M q) - tr q (N q)))
    (hf : ∀ i, Price p (flux M i q - flux N i q))
    (hs : ∀ j i, Price p (shear M j i q - shear N j i q)) :
    Price p (M q - N q) := by
  let E := M q - N q
  have hx (i j : Fin 2) : Price p (E i.succ j.succ) := by
    have h : (den q)⁻¹ * E i.succ j.succ = shear M j i q - shear N j i q := mul_sub ..
    rw [← mul_inv_cancel_left₀ (den_pos q).ne' (E i.succ j.succ), h]
    exact ((reg_den.price hq).mul (hs j i)).mono (by simp)
  have he : Price p (tr q E) := by
    rw [show tr q E = _ from map_sub (trL q) _ _]
    exact ht
  have h0 : Price p (E 0 0) := by
    rw [tr_eq] at he
    have hall := he.sub (Price.sum (s := Finset.univ) (fun i _ =>
      Price.sum (s := Finset.univ) (fun j _ =>
        (((reg_gamma.entry i.succ j.succ).price hq).mul (hx j i)).mono (by simp))))
    rw [add_sub_cancel_right] at hall
    simpa using hall.neg
  intro a b
  change Price p (E a b)
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact h0
  · rw [(show E.IsSymm from hM.sub hN).apply]; exact hf _
  · exact hf _
  · exact hx _ _

/-! ## Scalar ray synthesis -/

def ScalarRay (R : K) :=
  ∀ ⦃T k : ℝ⦄ ⦃f : Scalar⦄, 0 ≤ T → Reg T k mild f →
    ∃ u, Profile T (k - 3 * T) u ∧ EqOn (back u) f (disk R)

def scalarA (e : Bool) : Amp := if e then fun _ => 1 else fun _ => 0

def scalarB : Obs := fun _ => 1

variable [TransferTheory]

theorem obs_scalar {q v} (hq : Limited q) (hv : Limited v) :
    obs scalarB (q, v) = 1 := by
  have h := std_reads (B := K) (f := scalarB) contDiff_const
    (limited_prod_iff.mpr ⟨hq, hv⟩) (.rep (q, v))
  exact h.eq Reads.one (.of_forall rfl)

theorem scalar_splits (v : Unit → Empty → KV 2) (c) :
    Splits (fun _ => scalarB) v (fun _ => scalarA) c := by
  intro i l p hp
  have ht : amp (scalarA true) p = 1 :=
    (std_reads contDiff_const hp.limited (.rep p)).eq Reads.one (.of_forall rfl)
  have hf : amp (scalarA false) p = 0 :=
    (std_reads contDiff_const hp.limited (.rep p)).eq Reads.zero (.of_forall rfl)
  rw [ite_eq_left (Subsingleton.elim i l), Fintype.sum_bool, ht, hf, zero_mul,
    add_zero, one_mul, Fintype.sum_empty, add_zero]
  simp only [sign, ↓reduceIte, neg_smul, one_smul]
  exact obs_scalar .zero hp.rot.limited.neg

end

section
variable [TransferTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [ArcTheory] [FourierTheory]

theorem scalar_ray : ∃ r : ℝ, 0 < r ∧ ∀ [Zoom], ScalarRay (K.real r) := by
  have ha (e) : ContDiff ℝ ∞ (scalarA e) := by cases e <;> exact contDiff_const
  let c : Unit → Empty → Amp := fun _ => Empty.elim
  obtain ⟨r, hr, h⟩ := elliptic (b := fun _ => scalarB) (a := fun _ => scalarA) (c := c)
    (fun _ => contDiff_const) (fun _ => ha) (fun _ j => Empty.elim j)
  refine ⟨r, hr, ?_⟩
  intro _ T k f hT hf
  obtain ⟨u, _, hu, _, he⟩ :=
    h 0 (scalar_splits _ _) (G := fun _ => f) hT (fun _ => hf)
  refine ⟨u, hu, fun q hq => ?_⟩
  have heq := he () q hq
  have hl := limited_disk
    (by simpa using K.real_strictMono.monotone hr.le) (.real r) hq
  simpa only [back, fun θ => obs_scalar hl (omega_limited θ), one_mul,
    Fintype.sum_empty, add_zero] using heq

end

/-! ## Zeroth moment -/

variable [Zoom] [TransferTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [ArcTheory]

theorem solve_zero {r R} (hr : Local r) (hs : r < R) (h : ScalarRay R)
    {T k k' : ℝ} (hT : 0 ≤ T)
    {M} (hM : Stress T k M) (ha : ApproxTT r k' M) :
    ∃ w, Profile T (k - 5 * T) w ∧ ∀ q ∈ disk r, Price k' (M q - zeroMoment w q) := by
  obtain ⟨f, g, hf, hg, he₁, he₂⟩ := potentials hr hT hM ha
  obtain ⟨u, hu, hfu⟩ := h hT hf
  obtain ⟨v, hv, hgv⟩ := h hT hg
  obtain ⟨w, hw, he⟩ := two_streams hT hu hv hr
  refine ⟨w, hw.mono (by linarith), fun q hq => ?_⟩
  obtain ⟨he₃, he₄⟩ := he q hq
  have hd := disk_near hr.1 hs hq
  refine price_blocks (hr.limited hq).price (hM.symm q) (zero_symm w q) ?_ ?_ ?_
  · rw [tr_zeroMoment, sub_zero]; exact ha.trace q hq
  · intro i
    rw [he₃, curl, difZ_congr (hd.mono (fun _ h => hfu h))]
    exact he₁ q hq i
  · intro j i
    have hj : curl (back v) j =ᶠ[nhdsZ q] curl g j := by
      filter_upwards [eventually_eventually_nhdsZ hd] with x hx
      exact difZ_congr (hx.mono (fun _ h => hgv h)) _
    rw [he₄, curl, difZ_congr hj]
    exact he₂ q hq j i

end

/-!
# Gauge projection

We work on lower indices and project modulo the metric. With suitable
weights the gauge becomes constant-coefficient. We implement the
remainder and the transformation back to Lie gauge.
-/

section
open ZoomCalc
open scoped Matrix
open Set Filter

abbrev PairIx := {ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2}
abbrev Channel := Fin 2 ⊕ PairIx

def spatial (i j : Fin 2) : Channel :=
  .inr ⟨(min i j, max i j), (min_le_left ..).trans (le_max_left ..)⟩

theorem spatial_ordered {i j} (h : i ≤ j) :
    spatial i j = .inr ⟨(i, j), h⟩ := by
  simp [spatial, min_eq_left h, max_eq_right h]

theorem spatial_comm (i j) : spatial i j = spatial j i := by
  simp [spatial, min_comm, max_comm]

variable [Zoom]

def proj (q : KV 2) (l : Channel) : KMat 3 3 →ₗ[K] K where
  toFun H := match l with
    | .inl i => H i.succ 0
    | .inr ⟨(i,j), _⟩ =>
      den q * (H i.succ j.succ + gamma q i.succ j.succ * H 0 0)
  map_add' := by
    rcases l with i | ⟨⟨i,j⟩,_⟩ <;> intros <;> simp
    ring
  map_smul' := by
    rcases l with i | ⟨⟨i,j⟩,_⟩ <;> intros <;> simp
    ring

theorem proj_tx (q i H) : proj q (.inl i) H = H i.succ 0 := rfl

theorem proj_xx (q i j h H) :
    proj q (.inr ⟨(i, j), h⟩) H =
      den q * (H i.succ j.succ + gamma q i.succ j.succ * H 0 0) := rfl

theorem proj_kernel (q) {H : KMat 3 3} (hs : H.IsSymm)
    (h : ∀ l, proj q l H = 0) :
    H = (-H 0 0) • gamma q := by
  have tx (i : Fin 2) := (proj_tx q i H).symm.trans (h _)
  have xx (i j : Fin 2) (hle : i ≤ j) :
      H i.succ j.succ = -H 0 0 * gamma q i.succ j.succ := by
    have he := (proj_xx q i j hle H).symm.trans (h _)
    have hz := (mul_eq_zero.mp he).resolve_left (den_pos q).ne'
    rw [neg_mul, mul_comm, eq_neg_iff_add_eq_zero]
    exact hz
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  cases a using Fin.cases <;> cases b using Fin.cases
  · simp [gamma_tt]
  · rw [gamma_tx, hs.apply, tx, mul_zero]
  · rw [gamma_xt, tx, mul_zero]
  · rename_i i j
    rcases le_total i j with hle|hle
    · exact xx i j hle
    · rw [hs.apply _ i.succ, (gamma_symm q).apply, xx j i hle]

theorem reg_proj [ArcTheory] {T k} {H : KV 2 → KMat 3 3}
    (hT : 0 ≤ T) (hH : Reg T k mild H) (l) :
    Reg T k mild (fun q => proj q l (H q)) := by
  rcases l with i | ⟨⟨i,j⟩,_⟩
  · exact hH.entry _ _
  · simp only [proj_xx]
    exact (reg_den.thin hT).mull ((hH.entry _ _).add
      (((reg_gamma.thin hT).entry _ _).mull (hH.entry _ _)))

def gaugeDir : Channel → Fin 3 → KV 2
  | .inl i => fun a => if a = 0 then ax i else 0
  | .inr ⟨(i, j), _⟩ => fun a =>
    (if a = j.succ then ax i else 0) + (if a = i.succ then ax j else 0)

theorem gauge_tx {D : Fin 3 → KV 2 → K} (h : ∀ a, D a 0 = 0) (i) :
    ∑ a, D a (gaugeDir (.inl i) a) = D 0 (ax i) := by
  simp [gaugeDir, apply_ite (D _), h]

theorem gauge_xx {D : Fin 3 → KV 2 → K} (h : ∀ a, D a 0 = 0)
    (ha : ∀ a v w, D a (v + w) = D a v + D a w) (i j hij) :
    ∑ a, D a (gaugeDir (.inr ⟨(i,j), hij⟩) a) =
      D j.succ (ax i) + D i.succ (ax j) := by
  simp [gaugeDir, ha, apply_ite (D _), h, Finset.sum_add_distrib]

def half (X : KV 2 → KV 3) (q : KV 2) (a b : Fin 3) :=
  difZ X q (ksp (Pi.single a 1)) b - 2 * beta q a * ktx 0 (ksp (X q)) b

theorem lie_eq (X q a b) : lieCov X q a b = half X q a b + half X q b a := rfl

theorem lie_symm (X q) : (lieCov X q).IsSymm :=
  Matrix.IsSymm.ext (fun _ _ => add_comm ..)

theorem ksp_basis (i : Fin 2) :
    ksp (Pi.single i.succ 1) = ax i := by
  funext j; simp [ksp, ax, Pi.single_apply]

theorem half_zero (X q b) : half X q 0 b = 0 := by
  have h : ksp (Pi.single (0 : Fin 3) 1) = 0 := by
    funext j; simp [ksp]
  simp [half, beta, h, difZ_dir_zero]

theorem lie_tt (X q) : lieCov X q 0 0 = 0 := by simp [lie_eq, half_zero]

theorem restore {X q} {H : KMat 3 3} (hs : H.IsSymm)
    (he : ∀ l, proj q l H = proj q l (lieCov X q)) :
    H = lieCov X q + (-H 0 0) • gamma q := by
  have h := proj_kernel q (hs.sub (lie_symm X q))
    (fun l => by rw [map_sub, he, sub_self])
  rw [Matrix.sub_apply, lie_tt, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

theorem den_dif (q i) : HasDifZ den q (ax i) (2 * q i) := by
  unfold den dotProduct
  refine ((HasDifZ.const 1).add (HasDifZ.sum (fun j _ =>
    ((HasDifZ.id (x := q)).apply j).mul ((HasDifZ.id (x := q)).apply j)))).congr_value ?_
  simp [ax, Pi.single_apply, Finset.sum_add_distrib, two_mul]

abbrev Triad := Fin 3 → KV 2 → K

def pull (Y : Triad) (q : KV 2) : KV 3 :=
  ktx (Y 0 q) (fun i => (den (tile q))⁻¹ * Y i.succ q)

variable [TransferTheory] [ArcTheory] [ElemTheory] {T k : ℝ} {Y : Triad}

theorem reg_pull (hT : 0 ≤ T) (hY : ∀ a, Reg T k univ (Y a)) :
    Reg T k univ (pull Y) := by
  refine Reg.pi fun a => ?_
  cases a using Fin.cases with
  | zero => exact hY 0
  | succ i =>
    simp only [pull, ktx_succ]
    exact ((reg_den_inv.mild_comp reg_tile le_rfl).thin hT).mull (hY i.succ)

theorem pull_proj (hT : 0 ≤ T) (hY : ∀ a, Reg T k univ (Y a))
    {r} (hr : Local r) {q} (hq : q ∈ disk r) (l) :
    proj q l (lieCov (pull Y) q) = ∑ a, difZ (Y a) q (gaugeDir l a) := by
  let X := pull Y
  have hx (i) := ((reg_pull hT hY).atZ (x := q) trivial).hasDifZ (ax i)
  let D (a) := difZ (Y a) q
  have h0 : ∀ a, D a 0 = 0 := fun _ => difZ_dir_zero ..
  rcases l with i | ⟨⟨i,j⟩,_⟩
  · rw [proj_tx, lie_eq, half_zero, add_zero, half, ksp_basis, ktx_zero,
      mul_zero, sub_zero, gauge_tx h0]
    exact ((hx i).apply 0).difZ.symm
  · have he (i j : Fin 2) :
        den q * half X q i.succ j.succ = D j.succ (ax i) := by
      have e : (fun z => den z * X z j.succ) =ᶠ[nhdsZ q] (Y j.succ) := by
        filter_upwards [hr.tile hq] with z hz
        rw [show X = pull Y from rfl, pull, ktx_succ, hz,
          mul_inv_cancel_left₀ (den_pos z).ne']
      unfold D X at *
      rw [(((den_dif q i).mul ((hx i).apply j.succ)).congr e).difZ,
        half, ksp_basis, beta, ktx_succ, Pi.smul_apply, smul_eq_mul,
        ktx_succ, ksp_apply]
      have := den_pos q
      field_simp
      ring
    rw [proj_xx, lie_tt, mul_zero, add_zero, lie_eq, mul_add,
      gauge_xx h0 (fun a => ((hY a).atZ trivial).difZ_dir_add)]
    exact congrArg₂ (· + ·) (he i j) (he j i)

end

/-!
# The observations for the first moment

Standard smooth models of the observation coefficients: projected
lowered first moment kernel. We verify the agreement on limited points
and compute the center values needed for ellipticity.

Also we obtain regularity of the lowered moment on limited points.
-/

section
open ZoomCalc
open scoped Matrix
open Set Two.Bracket Ultra
open scoped ContDiff

namespace Kernel

/-! ## Real model -/

def denR (q : V 2) := 1 + q ⬝ᵥ q

def gammaR (q : V 2) : Mat 3 3 :=
  Matrix.of fun a => Fin.cases (tx (-1) 0)
    (fun i => tx 0 fun j => ((if i = j then 1 else 0) - q i * q j / denR q) / denR q) a

abbrev Pair := V 2 × V 2

def impR (p : Pair) := p.1 ⬝ᵥ ![-p.2 1, p.2 0]
def facR (p) := Real.sqrt (1 + impR p ^ 2)
def sigR (p : Pair) := denR p.1 / facR p
def velR (p) := tx 1 (sigR p • p.2)

def photonR (p : Pair) : Mat 3 3 :=
  (sigR p)⁻¹ • Matrix.vecMulVec (velR p) (velR p)

def argR (p : Pair) := p.1 ⬝ᵥ p.2 / facR p

def coshR (p) :=
  (Real.exp (Real.arctan (argR p)) + Real.exp (-Real.arctan (argR p))) / 2

def obsR (p : Pair) :=
  coshR p • ((Real.sqrt (denR p.1) ^ 3) • (gammaR p.1 * photonR p * gammaR p.1))

def b : Channel → Obs
  | .inl i => fun p => obsR p i.succ 0
  | .inr ⟨(i,j),_⟩ => fun p =>
    denR p.1 * (obsR p i.succ j.succ + gammaR p.1 i.succ j.succ * obsR p 0 0)

/-! ## Smooth -/

theorem denR_pos (q) : 0 < denR q :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem facR_pos (p) : 0 < facR p := Real.sqrt_pos.mpr (by positivity)

theorem den_smooth : ContDiff ℝ ∞ (fun p : Pair => denR p.1) := by
  unfold denR dotProduct; fun_prop

theorem gamma_smooth (a b) :
    ContDiff ℝ ∞ (fun p : Pair => gammaR p.1 a b) := by
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [gammaR]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  have h (p : Pair) := (denR_pos p.1).ne'
  refine (contDiff_const.sub (ContDiff.div ?_ den_smooth h)).div den_smooth h
  fun_prop

theorem fac_smooth : ContDiff ℝ ∞ facR := by
  have hi : ContDiff ℝ ∞ impR := by
    unfold impR
    simp [dotProduct, Fin.sum_univ_two]
    fun_prop
  exact (contDiff_const.add (hi.pow 2)).sqrt (fun _ => by positivity)

theorem arg_smooth : ContDiff ℝ ∞ argR := by
  unfold argR dotProduct
  refine ContDiff.div ?_ fac_smooth (fun _ => (facR_pos _).ne')
  fun_prop

theorem obs_smooth (a b) : ContDiff ℝ ∞ (fun p => obsR p a b) := by
  have hs : ContDiff ℝ ∞ sigR := den_smooth.div fac_smooth (fun _ => (facR_pos _).ne')
  have hv (c) : ContDiff ℝ ∞ (fun p => velR p c) := by
    cases c using Fin.cases with
    | zero => exact contDiff_const
    | succ i =>
      simp only [velR, tx_succ, Pi.smul_apply, smul_eq_mul]
      exact hs.mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  have hp (c d) : ContDiff ℝ ∞ (fun p => photonR p c d) :=
    (hs.inv (fun p => (div_pos (denR_pos p.1) (facR_pos p)).ne')).mul ((hv c).mul (hv d))
  have hc : ContDiff ℝ ∞ coshR :=
    (arg_smooth.arctan.exp.add arg_smooth.arctan.neg.exp).div_const _
  simp only [obsR, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine hc.mul (((den_smooth.sqrt (fun _ => (denR_pos _).ne')).pow 3).mul ?_)
  exact ContDiff.sum (fun i _ => (ContDiff.sum (fun j _ =>
    (gamma_smooth a j).mul (hp j i))).mul (gamma_smooth i b))

theorem smooth (l) : ContDiff ℝ ∞ (b l) := by
  rcases l with i | ⟨⟨i,j⟩,_⟩
  · exact obs_smooth _ _
  · exact den_smooth.mul ((obs_smooth _ _).add ((gamma_smooth _ _).mul (obs_smooth _ _)))

/-! ## Agreement -/

variable [Zoom] {q : KV 2} {θ : K}
variable {z : Hy Pair}

theorem reads_den (hz : Reads (q, omega θ) z) :
    Reads (den q) (denR z.1) := by
  unfold den denR dotProduct; zread [hz.fst]

theorem reads_gamma (hz : Reads (q, omega θ) z) :
    Reads (gamma q) (gammaR z.1) := by
  intro a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [gamma_tt, gamma_tx, gamma_xt, gamma_xx, gammaR]
  all_goals zread [reads_den hz, hz.fst]
  all_goals exact (den_pos q).ne'

theorem reads_factor (hz : Reads (q, omega θ) z) :
    Reads (factor (impact q θ)) (facR z) := by
  rw [impact, ← rot_omega]
  unfold factor facR impR rot dotProduct
  zread [hz.fst, hz.snd]

theorem reads_photon (hz : Reads (q, omega θ) z) :
    Reads (photon q θ) (photonR z) := by
  have hs : Reads (sigma q θ) (sigR z) :=
    (reads_den hz).div (reads_factor hz) (factor_pos _).ne'
  have hv : Reads (velocity q θ) (velR z) := Reads.ktx Reads.one (hs.smul hz.snd)
  intro a b
  simp only [photon, photonR, Matrix.vecMulVec, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  zread [hv, hs]
  exact (sigma_pos _ _).ne'

variable [TransferTheory]

theorem reads_cosh (hq : Limited q) (hz : Reads (q, omega θ) z) :
    Reads (cosh (length q θ)) (coshR z) := by
  let t := (q ⬝ᵥ omega θ) / factor (impact q θ)
  have rt : Reads t (argR z) := by
    unfold t argR dotProduct
    zread [hz.fst, hz.snd, reads_factor hz]
    exact (factor_pos _).ne'
  have hp : Limited (q, omega θ) := limited_prod_iff.mpr ⟨hq, omega_limited θ⟩
  have hl : Limited t := by
    rw [rt.uniq (std_reads arg_smooth hp hz)]
    exact std_limited arg_smooth hp
  have hs : ContDiff ℝ ∞ Real.arctan := contDiff_id.arctan
  have ha : Limited (shadowZ K K Real.arctan t) := std_limited hs hl
  rw [show length q θ = shadowZ K K Real.arctan t from
    (std_reads hs hl (.rep t)).of_eq]
  unfold cosh coshR
  zread [std_reads (B := K) hs hl rt]
  · exact ha.expOK
  · exact ha.neg.expOK
  · norm_num

def beamK (q θ) := cosh (length q θ) • lower q (photon q θ)

theorem reads_beam (hq : Limited q) (hz : Reads (q, omega θ) z) :
    Reads (beamK q θ) (obsR z) := by
  simp only [beamK, lower, vol, inv_pow, inv_inv, obsR]
  zread [reads_cosh hq hz, reads_photon hz, reads_den hz, reads_gamma hz]

theorem reads_proj (hq : Limited q) (hz : Reads (q, omega θ) z) (l) :
    Reads (proj q l (beamK q θ)) (b l z) := by
  rcases l with i | ⟨⟨i,j⟩,_⟩
  · exact reads_beam hq hz _ _
  · simp only [proj_xx, b]
    zread [reads_den hz, reads_gamma hz, reads_beam hq hz]

theorem agree (hq : Limited q) (θ l) :
    obs (b l) (q, omega θ) = proj q l (beamK q θ) :=
  (std_reads (smooth l) (limited_prod_iff.mpr ⟨hq, omega_limited _⟩) (.rep _)).uniq
    (reads_proj hq (.rep _) l)

/-! ## First moment connection -/

omit [TransferTheory] in
theorem observe (q u) :
    lower q (firstMoment u q) = ∫ᶻ θ, u (θ, impact q θ) • beamK q θ ∂circle := by
  refine (map_integralZ _ _ (lowerL q)).trans (integralZ_congr fun θ _ => ?_)
  rw [map_smul, beamK, smul_smul]
  rfl

theorem ray_id (hq : Limited q) (l u) :
    (∫ᶻ θ, obs (b l) (q, omega θ) * u (θ, impact q θ) ∂circle) =
      proj q l (lower q (firstMoment u q)) := by
  rw [observe, map_integralZ]
  exact integralZ_congr fun θ _ => by rw [agree hq, map_smul, smul_eq_mul, mul_comm]

omit [TransferTheory] in
theorem curried [GenericTheory] [IntegrationTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {T k} (F : KV 2 → K → A)
    (hf : Reg T k (univ ×ˢ mild) (fun z => F z.1 z.2)) :
    Reg T k univ (fun q => integralZ circle (F q)) :=
  Reg.integral_reg stable_univ circle_price
    (hf.lifts.mono (fun _ h => ⟨h.1, circle_mild h.2⟩))
    (fun _ ha => hf.slice (circle_mild ha))

theorem reg_tiled [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
    {T k} (hT : 0 ≤ T) {u} (hu : Profile T k u) :
    Reg T k univ (fun q => lower (tile q) (firstMoment u (tile q))) := by
  let D : Set (KV 2 × K) := univ ×ˢ mild
  have ht : Reg 0 0 D (fun z => tile z.1) :=
    reg_tile.pre LiftsOn.id.fst (fun _ _ => Hol.id.fst)
      (fun _ _ _ h => (mem_disc.mp h).fst) (mapsTo_univ _ _)
  have hs : Reg 0 0 D (fun z => z.2) :=
    Reg.mildId.pre LiftsOn.id.snd (fun _ _ => Hol.id.snd)
      (fun _ _ _ h => (mem_disc.mp h).snd) (fun _ h => h.2)
  have hb : Reg 0 0 D (fun z => beamK (tile z.1) z.2) := by
    refine Reg.matrix (fun a c => ?_)
    have hl (q θ) : Limited (tile q, omega θ) :=
      limited_prod_iff.mpr ⟨tile_limited _, omega_limited _⟩
    have he (q θ) : beamK (tile q) θ a c = obs (fun p => obsR p a c) (tile q, omega θ) :=
      (std_reads (obs_smooth a c) (hl q θ) (.rep _)).uniq
        (reads_beam (tile_limited _) (.rep _) a c) |>.symm
    simp_rw [he]
    exact (reg_std (obs_smooth a c)).comp (ht.pair (reg_omega.thru hs)) le_rfl
      (fun _ _ => hl ..)
  have hf := ((reg_line hu.reg hT).mild_comp (ht.pair hs) hT).smulr (hb.thin hT)
  simp_rw [observe]
  exact curried (fun q θ => u (θ, impact (tile q) θ) • beamK (tile q) θ) hf

/-! ## Center values -/

def signature (a : Fin 3) : K := if a = 0 then -1 else 1

section
omit [TransferTheory]

theorem den_zero : den 0 = 1 := by simp [den]

theorem gamma_zero : gamma 0 = Matrix.diagonal signature := by
  ext a c
  rw [Matrix.diagonal_apply]
  cases a using Fin.cases <;> cases c using Fin.cases <;>
    simp [signature, gamma_tt, gamma_tx, gamma_xt, gamma_xx, den_zero]
  exact (Fin.succ_ne_zero _).symm

theorem sigma_zero (θ) : sigma 0 θ = 1 := by
  simp [sigma, den_zero, factor, impact]

end

theorem wh_zero (θ) : cosh (length 0 θ) = 1 := by
  have hs : ContDiff ℝ ∞ Real.arctan := contDiff_id.arctan
  have ha : K.arctan 0 = 0 :=
    (std_reads (B := K) hs .zero (.rep 0)).of_eq.trans
      ((std_reads hs .zero Reads.zero).eq Reads.zero (.of_forall Real.arctan_zero))
  rw [length, zero_dotProduct, zero_div, ha, cosh, neg_zero, K.exp_zero]
  norm_num

theorem beam_zero (θ a c) :
    beamK 0 θ a c = signature a * photon 0 θ a c * signature c := by
  rw [beamK, wh_zero, one_smul, lower, gamma_zero, vol, den_zero, K.sqrt_one,
    inv_one, one_pow, inv_one, one_smul, Matrix.mul_diagonal, Matrix.diagonal_mul]

variable [IntegrationTheory]

theorem tx_zero (i) {w} (hw : UnitVec w) :
    obs (b (.inl i)) (0, w) = -w i := by
  obtain ⟨θ, rfl⟩ := hw.angle
  rw [agree .zero, proj_tx, beam_zero, photon_xt]
  simp [signature]

theorem xx_zero (i j hij) {w} (hw : UnitVec w) :
    obs (b (.inr ⟨(i, j), hij⟩)) (0, w) = w i * w j + if i = j then 1 else 0 := by
  obtain ⟨θ, rfl⟩ := hw.angle
  rw [agree .zero, proj_xx, beam_zero, beam_zero, photon_xx, photon_tt, sigma_zero]
  simp [signature, gamma_xx, den_zero]

end Kernel

end

/-!
# First moment

We check symbol surjectivity on the projected kernel with constant
gauge directions. This gives the second right inverse; then we combine
the two.
-/

open ZoomCalc
open scoped Matrix
open Set Two.Bracket
open scoped ContDiff

namespace Split

section
variable {F : Type} [Field F] (P : Channel → F)

/-- For target P=(T,S), unit frequency p, w=(p₂,-p₁):
the sum of the two coefficients must be (wᵀ S w) / 2 and
their difference (with sign) must be w · T. -/
def both (p : Fin 2 → F) :=
  (P (spatial 0 0) * p 1 ^ 2 + P (spatial 1 1) * p 0 ^ 2) / 2 -
    P (spatial 0 1) * p 0 * p 1

def odd (p : Fin 2 → F) :=
  P (.inl 0) * p 1 - P (.inl 1) * p 0

def line : Bool → (Fin 2 → F) → F
  | true => fun p => (both P p - odd P p) / 2
  | false => fun p => (both P p + odd P p) / 2

def cx (i j : Fin 2) (p : Fin 2 → F) :=
  (P (spatial i i) - P (spatial j j) + both P p) * p i / 2 +
    P (spatial 0 1) * p j

def gauge : Fin 3 → (Fin 2 → F) → F :=
  ![fun p => P (.inl 0) * p 0 + P (.inl 1) * p 1, cx P 0 1, cx P 1 0]

def basis (l i : Channel) : F := if i = l then 1 else 0

end

def a (l : Channel) : Bool → Amp := line (basis l)
def c (l : Channel) : Fin 3 → Amp := gauge (basis l)

theorem smooth_a (l e) : ContDiff ℝ ∞ (a l e) := by
  cases e <;> unfold a line both odd <;> fun_prop

theorem smooth_c (l j) : ContDiff ℝ ∞ (c l j) := by
  fin_cases j
  · simp [c, gauge]; fun_prop
  · simp [c, gauge]; unfold cx both; fun_prop
  · simp [c, gauge]; unfold cx both; fun_prop

variable [Zoom]

variable {p : KV 2}

section
variable [TransferTheory]

theorem amp_a (l e) (h : UnitVec p) :
    amp (a l e) p = line (basis l) e p := by
  have r := Reads.rep p
  refine (std_reads (smooth_a l e) h.limited r).uniq ?_
  cases e <;> simp only [a, line, both, odd, basis] <;> zread [r] <;> norm_num

theorem amp_c (l j) (h : UnitVec p) :
    amp (c l j) p = gauge (basis l) j p := by
  have r := Reads.rep p
  refine (std_reads (smooth_c l j) h.limited r).uniq ?_
  fin_cases j <;> simp [c, gauge, cx, both, basis] <;> zread [r] <;> norm_num

end

variable (P : Channel → K)

theorem odd_ok (hp : UnitVec p) (i) :
    -(odd P p) * rot p i + gauge P 0 p * p i = P (.inl i) := by
  simp [UnitVec, dotProduct, Fin.sum_univ_two] at hp
  fin_cases i <;> simp [odd, gauge, rot]
  · linear_combination P (.inl 0) * hp
  · linear_combination P (.inl 1) * hp

theorem both_ok (hp : UnitVec p) (i j) :
    both P p * (rot p i * rot p j + (if i = j then 1 else 0)) +
      (gauge P j.succ p * p i + gauge P i.succ p * p j) = P (spatial i j) := by
  simp [UnitVec, dotProduct, Fin.sum_univ_two] at hp
  have hb : 2 * both P p =
      P (spatial 0 0) * p 1 ^ 2 + P (spatial 1 1) * p 0 ^ 2 -
      2 * P (spatial 0 1) * p 0 * p 1 := by unfold both; ring
  fin_cases i <;> fin_cases j <;> simp [rot, gauge, cx, spatial_comm 1 0]
  · linear_combination hb + (both P p + P (spatial 0 0)) * hp
  · linear_combination P (spatial 0 1) * hp
  · linear_combination P (spatial 0 1) * hp
  · linear_combination hb + (both P p + P (spatial 1 1)) * hp

variable [TransferTheory] [IntegrationTheory]

theorem gives (hp : UnitVec p) (l) :
    (∑ e, line P e p * obs (Kernel.b l) (0, (-sign e) • rot p)) +
      (∑ j, gauge P j p * (p ⬝ᵥ gaugeDir l j)) = P l := by
  have hm : UnitVec (-rot p) := by simpa [UnitVec] using hp.rot
  have ha (i) : p ⬝ᵥ ax i = p i := by simp [ax]
  let D j v := gauge P j p * (p ⬝ᵥ v)
  have hd : ∀ j, D j 0 = 0 := by simp [D]
  have hd' : ∀ j u v, D j (u + v) = D j u + D j v := by
    intros; simp only [D, dotProduct_add, mul_add]
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, ↓reduceIte, neg_neg, neg_smul,
    one_smul, line]
  rcases l with i | ⟨⟨i,j⟩,h⟩
  · rw [Kernel.tx_zero _ hm, Kernel.tx_zero _ hp.rot, gauge_tx hd]
    dsimp only [D, Pi.neg_apply]
    rw [ha]
    linear_combination odd_ok P hp i
  · rw [Kernel.xx_zero _ _ _ hm, Kernel.xx_zero _ _ _ hp.rot, gauge_xx hd hd']
    dsimp only [D, Pi.neg_apply]
    rw [ha, ha, ← spatial_ordered h]
    linear_combination both_ok P hp i j

theorem splits : Splits Kernel.b gaugeDir a c := by
  intro i l p hp
  simp_rw [fun e => amp_a l e hp, fun j => amp_c l j hp]
  rw [gives _ hp]
  by_cases h : i = l <;> simp [basis, h]

end Split

variable [TransferTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem realizes_first [FourierTheory] :
    ∃ r : ℝ, 0 < r ∧ ∀ [Zoom], Realizable (K.real r) Kernel.b gaugeDir := by
  obtain ⟨r, hr, h⟩ := elliptic Kernel.smooth Split.smooth_a Split.smooth_c
  exact ⟨r, hr, fun [_] => h _ Split.splits⟩

theorem solve_first [Zoom] {r R} (hr : Local r) (hs : r ≤ R)
    (h : Realizable R Kernel.b gaugeDir)
    {T k : ℝ} (hT : 0 ≤ T) {H : KV 2 → KMat 3 3}
    (hH : Reg T k mild H) (hS : ∀ q, (H q).IsSymm) :
    ∃ u X f, Profile T (k - 3 * T) u ∧
      Reg T (k - 3 * T) univ X ∧ Reg T (k - 3 * T) univ (f : KV 2 → K) ∧
      ∀ q ∈ disk r, H q - lower q (firstMoment u q) =
        lieCov X q + f q • gamma q := by
  obtain ⟨u, Y, hu, hY, he⟩ := h hT (reg_proj hT hH)
  let J (q) := H q - lower q (firstMoment u q)
  have hJ : Reg T (k - 3 * T) univ (fun q => J (tile q)) :=
    ((hH.mild_comp reg_tile hT).mono (by linarith)).sub (Kernel.reg_tiled hT hu)
  refine ⟨_, _, fun q => -J (tile q) 0 0, hu, reg_pull hT hY, (hJ.entry 0 0).neg, ?_⟩
  intro q hq
  dsimp only
  rw [of_eventually_nhdsZ (hr.tile hq)]
  refine restore ((hS q).sub (lower_symm _ (first_symm u q))) (fun l => ?_)
  rw [map_sub, ← Kernel.ray_id (hr.limited hq), pull_proj hT hY hr hq]
  exact sub_eq_iff_eq_add'.mpr (he l q (disk_mono hr.1 hs hq)).symm

/-! ## Two-moment solution -/

theorem makeTheory [FourierTheory] : Theory := by
  obtain ⟨s, hs, hzero⟩ := scalar_ray
  obtain ⟨t, ht, hfirst⟩ := realizes_first
  let r₀ := min (1 / 64) (min (s / 2) t)
  have hrs : r₀ < s :=
    (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self hs)
  have hrt : r₀ ≤ t := min_le_of_right_le (min_le_right _ _)
  refine ⟨r₀, by unfold r₀; positivity, ?_⟩
  intro _ r hr hr₀ T k k' hT M₀ M₁ h₀ h₁ ha c hc
  have hl : Local r := by
    have he := hr₀.trans (K.real_strictMono.monotone (min_le_left _ _))
    exact ⟨hr, by simpa only [map_div₀, map_one, map_ofNat] using he⟩
  obtain ⟨u₀, hu₀, he₀⟩ := solve_zero hl (hr₀.trans_lt (K.real_strictMono hrs)) hzero hT h₀ ha
  have hz := reg_zero (u := c * u₀) (hc.reg.mull hu₀.reg) hT
  let A q := M₁ q - zeroMoment (c * u₀) q
  have hA : Reg T (k - 5 * T) mild A :=
    ((h₁.toRegular.reg.restr (subset_univ _)).mono (by linarith)).sub hz
  obtain ⟨u₁, X, f, hu₁, hX, hf, he₁⟩ :=
    solve_first hl (hr₀.trans (K.real_strictMono.monotone hrt)) hfirst hT
      (reg_lower hA hT) (fun q => lower_symm q ((h₁.symm q).sub (zero_symm _ q)))
  have hp : k - 100 * T ≤ k - 5 * T - 3 * T := by linarith
  refine ⟨_, _, _, _, hu₀.mono (by linarith), hu₁.mono hp,
    (hX.mono hp).regular, (hf.mono hp).regular, he₀, fun q hq => ?_⟩
  rw [sub_right_comm]
  exact (map_sub (lowerL q) (A q) _).trans (he₁ q hq)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Two.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two
