module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Transfer through neutral germs

Scaling algebra between lab and cabin. Also covariance of the
Einstein density and of the gauge constraint right up to the
screen, at the level of germs.

We prove `BridgeTheory`. This implements the screen matching
of ADS qscreen in the component and work formulations, and supplies
the algebraic backbone for the work identity. See also the
detailed interface docstring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

namespace Bridge

/-! ## Scaling -/

def cell (A : KMat 3 3) : KMat 4 4 :=
  Matrix.of (Fin.cons AxK.dt fun i => ktx 0 (A i))

variable (A B : KMat 3 3) (i j : Fin 3)

lemma cell00 : cell A 0 0 = 1 := rfl

lemma cell0s : cell A 0 i.succ = 0 := by fin_cases i <;> rfl

lemma cells (k) : cell A i.succ k = ktx 0 (A i) k := by
  rw [cell, Matrix.of_apply, Fin.cons_succ]

lemma cell_det : (cell A).det = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [cell00, cell0s]
  congr 1

lemma cell_vec (x : KV 4) : cell A *ᵥ x = ktx (x 0) (A *ᵥ ksp x) := by
  funext k
  induction k using Fin.cases
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, cell00, cell0s]
  · rw [ktx_succ]
    unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_succ]
    simp only [cells, ktx_zero, ktx_succ, zero_mul, zero_add]
    rfl

lemma cell_transpose : (cell A)ᵀ = cell Aᵀ := by
  ext k l
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [cell00, cell0s, cells]

lemma cell_mul : cell A * cell B = cell (A * B) := by
  apply Matrix.ext_of_mulVec_single; intro k
  rw [← Matrix.mulVec_mulVec, cell_vec, cell_vec, cell_vec, ksp_ktx, ktx_zero, Matrix.mulVec_mulVec]

lemma cell_one : cell 1 = 1 := by
  apply Matrix.ext_of_mulVec_single; intro
  rw [cell_vec, Matrix.one_mulVec, Matrix.one_mulVec, ktx_ksp]

lemma cell_price (h : Price 0 A) : Price 0 (cell A) := by
  intro k l
  induction k using Fin.cases <;> induction l using Fin.cases
  · rw [cell00]; zprice []
  · rw [cell0s]; exact .zero
  · rw [cells, ktx_zero]; exact .zero
  · rw [cells, ktx_succ]; exact h _ _

lemma srad (x : KV 4) : AxK.srad x = krad (ksp x) := (krad_def _).symm

lemma shell_iff {x : KV 4} {r s} : x ∈ shell r s ↔ r ≤ AxK.srad x ∧ AxK.srad x ≤ s := by
  rw [srad]; rfl

lemma krad_moved (h : Aᵀ * A = 1) (v) : krad (A *ᵥ v) = krad v := by
  have h0 : ∀ w, A *ᵥ v ⬝ᵥ w = v ⬝ᵥ Aᵀ *ᵥ w :=
    fun w => by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [krad_def, krad_def, h0, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma price_AX (h : Aᵀ * A = 1) : Price 0 A := by
  intro i j
  have : Price 0 (A *ᵥ Pi.single j 1) := by
    rw [← price_krad_iff, krad_moved _ h, price_krad_iff]
    intro k
    rw [Pi.single_apply]
    split <;> zprice []
  simpa using this.apply i

end Bridge

open Bridge

namespace Seating

variable {m : K} {Q : KMat 3 3} (H : Seating m Q)
include H

lemma tr : Qᵀᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose, mul_eq_one_comm]; exact H.axes.1

lemma C : cabinMat Q = cell ((2 : K)⁻¹ • Q) := rfl

lemma det : (cabinMat Q).det = 1/8 := by
  rw [H.C, cell_det, Matrix.det_smul, H.axes.2]; norm_num

lemma unit : IsUnit (cabinMat Q).det := by rw [H.det, isUnit_iff_ne_zero]; norm_num

lemma inv : (cabinMat Q)⁻¹ = cell ((2 : K) • Qᵀ) := by
  apply Matrix.inv_eq_left_inv
  rw [H.C, cell_mul, Matrix.smul_mul, Matrix.mul_smul, H.axes.1, smul_smul,
    mul_inv_cancel₀ (by norm_num), one_smul, cell_one]

lemma price : Price 0 (cabinMat Q) ∧ Price 0 (cabinMat Q)⁻¹ := by
  rw [H.inv, H.C]
  constructor
  · exact cell_price _ (by zprice [price_AX _ H.axes.1])
  · exact cell_price _ (by zprice [price_AX _ H.tr])

lemma lab (y) : toLab m Q y = ktx (m * y 0) ((m/2) • (Q *ᵥ ksp y)) := by
  rw [toLab, H.C, cell_vec, Matrix.smul_mulVec, ← ktx_smul, smul_smul, div_eq_mul_inv]

lemma cab (x) : toCabin m Q x = ktx (x 0 / m) ((2/m) • (Qᵀ *ᵥ ksp x)) := by
  rw [toCabin, H.inv, cell_vec, Matrix.smul_mulVec, ← ktx_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]

lemma lab_cabin (x) : toLab m Q (toCabin m Q x) = x := by
  rw [toLab, toCabin, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ H.unit,
    Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ H.pos.ne', one_smul]

lemma cabin_lab (y) : toCabin m Q (toLab m Q y) = y := by
  rw [toCabin, toLab, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ H.unit,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ H.pos.ne', one_smul]

lemma lab_srad (y) : AxK.srad (toLab m Q y) = m / 2 * AxK.srad y := by
  rw [H.lab, srad, srad, ksp_ktx, krad_smul, krad_moved _ H.axes.1, abs_of_pos (half_pos H.pos)]

lemma cabin_srad (x) : AxK.srad (toCabin m Q x) = 2 / m * AxK.srad x := by
  rw [H.cab, srad, srad, ksp_ktx, krad_smul, krad_moved _ H.tr, abs_of_pos (div_pos two_pos H.pos)]

lemma lab_mem (y) : toLab m Q y ∈ cabinShell m ↔ y ∈ cabin := by
  rw [shell_iff, H.lab_srad, show 3/2*m = m/2*3 by ring, show 2*m = m/2*4 by ring,
    mul_le_mul_iff_right₀ (half_pos H.pos), mul_le_mul_iff_right₀ (half_pos H.pos)]
  rfl

lemma cabin_mem (x) : toCabin m Q x ∈ cabin ↔ x ∈ cabinShell m := by
  rw [← H.lab_mem, H.lab_cabin]

lemma det_inner (g y) : (inner m Q g y).det =
    (kZ (toLab m Q y) ^ 8)⁻¹ * (g 0 (toLab m Q y)).det / 64 := by
  simp only [inner, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, H.det,
    inv_pow, ← pow_mul]; ring

end Seating

namespace Bridge

/-! ## Uniqueness on a shell

Any open zoom disk centered here has interior shell points.
Continue on this disk, allowing recovery even of germs
_towards the outside_.
-/

variable {a b : K} {x : KV 4} {w : ℝ}

lemma high_rad {y} (h : High w (x - y)) : High w (AxK.srad x - AxK.srad y) := by
  obtain ⟨_, hz, hp⟩ := h
  rw [srad, srad]
  exact ⟨_, hz, Price.krad_sub (fun i => hp.apply i.succ)⟩

lemma near_rad (ε : K) (hε : 0 < ε) :
    ∀ᶠ y in nhdsZ x, |AxK.srad y - AxK.srad x| < ε := by
  obtain ⟨p, hp⟩ := exists_low hε.ne'
  filter_upwards [disc_mem_nhdsZ p] with y hy
  exact lt_of_lt_of_eq ((high_rad hy).abs_lt hp) (abs_of_pos hε)

lemma near_outer (hx : AxK.srad x < b) : ∀ᶠ y in nhdsZ x, AxK.srad y < b :=
  (near_rad _ (sub_pos.mpr hx)).mono fun _ h => (sub_lt_sub_iff_right _).mp (abs_lt.mp h).2

lemma near_inner (hx : a < AxK.srad x) : ∀ᶠ y in nhdsZ x, a < AxK.srad y :=
  (near_rad _ (sub_pos.mpr hx)).mono fun _ h => by linarith only [(abs_lt.mp h).1]

lemma inside (ha : 0 ≤ a) (hb : a < b) (hx : x ∈ shell a b) (w : ℝ) :
    ∃ y ∈ disc w x, shell a b ∈ nhdsZ y := by
  obtain ⟨hl, hu⟩ := shell_iff.mp hx
  rcases (ha.trans hl).eq_or_lt with e | hr
  · refine ⟨x, mem_disc_self, ?_⟩
    have h : a = 0 := le_antisymm (e.symm ▸ hl) ha
    filter_upwards [near_outer (show AxK.srad x < b from e ▸ ha.trans_lt hb)] with z hz
    exact shell_iff.mpr ⟨by rw [h, srad]; exact krad_nonneg _, hz.le⟩
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  let c := d / AxK.srad x
  obtain ⟨q, hq⟩ := exists_price ((c-1) • x)
  obtain ⟨p, hp⟩ := exists_gt (max 0 (w-q))
  let t := mon p
  have ht : 0 < t := mon_pos p
  have ht' : 0 < 1 - t := by
    have h : High 0 t := by unfold t; zprice [(max_lt_iff.mp hp).1]
    simpa [abs_of_pos ht] using sub_pos.mpr (h.abs_lt_mon)
  let k := 1 - t + t*c
  refine ⟨k • x, ?_, ?_⟩
  · have h : k • x - x = t • ((c-1) • x) := by
      rw [show k = 1+t*(c-1) by unfold k; ring, add_smul, one_smul, add_sub_cancel_left, smul_smul]
    rw [mem_disc, h]
    unfold t; zprice [hq, (max_lt_iff.mp hp).2]
  have hc : 0 < c := div_pos (ha.trans_lt hd) hr
  have hk : 0 < k := add_pos ht' (mul_pos ht hc)
  have h : AxK.srad (k • x) = (1-t)*AxK.srad x + t*d := by
    rw [srad, ksp_smul, krad_smul, ← srad, abs_of_pos hk]
    rw [show k = _ by rfl, add_mul, mul_assoc, show c*_ = _ from div_mul_cancel₀ _ hr.ne']
  have hl' : a < AxK.srad (k • x) := by
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hl ht'.le, mul_lt_mul_of_pos_left hd ht]
  have hu' : AxK.srad (k • x) < b := by
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hu ht'.le, mul_lt_mul_of_pos_left hd' ht]
  filter_upwards [near_inner hl', near_outer hu'] with _ h1 h2 using shell_iff.mpr ⟨h1.le, h2.le⟩

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [ArcTheory] {f g : KV 4 → E}

lemma shell_eq (ha : 0 ≤ a) (hb : a < b) (hx : x ∈ shell a b)
    (hf : Hol f (disc w x)) (hg : Hol g (disc w x))
    (e : Set.EqOn f g (shell a b ∩ disc w x)) : Set.EqOn f g (disc w x) := by
  obtain ⟨y, hy, h⟩ := inside ha hb hx w
  rw [← disc_eq hy]
  refine (hf.center hy).eqOn_disc_of_eventuallyEq (hg.center hy) ?_
  filter_upwards [h, disc_mem_nhdsZ w] with _ h1 h2 using e ⟨h1, disc_subset hy h2⟩

lemma shell_germ (ha : 0 ≤ a) (hb : a < b) (hx : x ∈ shell a b)
    (hf : HolAt f x) (hg : HolAt g x)
    (e : Set.EqOn f g (shell a b)) : f =ᶠ[nhdsZ x] g := by
  obtain ⟨p, hf⟩ := hf
  obtain ⟨q, hg⟩ := hg
  filter_upwards [disc_mem_nhdsZ (max p q)] with _ h
  exact shell_eq ha hb hx (hf.mono (fun _ t => mem_disc.mpr <| (mem_disc.mp t).mono (le_max_left ..)))
    (hg.mono (fun _ t => mem_disc.mpr <| (mem_disc.mp t).mono (le_max_right ..))) (fun _ h' => e h'.1) h

lemma shell_symm {M : KV 4 → KMat 4 4} (ha : 0 ≤ a) (hb : a < b) (hx : x ∈ shell a b)
    (h : HolAt M x) (s : ∀ y ∈ shell a b, (M y).IsSymm) :
    ∀ᶠ y in nhdsZ x, (M y).IsSymm := by
  have ht : HolAt (fun y => (M y)ᵀ) x :=
    let ⟨_, h⟩ := h
    ⟨_, fun _ ha hm i j => h ha hm j i⟩
  exact shell_germ ha hb hx ht h s

variable [TorusAPI.SpaceTheory]

lemma stamp_hol {G : LabTen} {U} (h : SmoothZ (Function.uncurry G) (Set.univ ×ˢ U))
    (hx : x ∈ U) (ν θ) : HolAt (stamp ν G θ) x := by
  obtain ⟨w, h⟩ := h
  obtain ⟨p, hp⟩ := exists_price ν
  refine ⟨max w (w-p), fun _ ha hm => h.hol (θ + x 0 • ν, x) ⟨trivial, hx⟩
    (.pair (fun i => (Arc.const _).add ((ha.apply 0).smul (.const _))) ha) ?_⟩
  intro z hz
  have hd := mem_disc.mp (hm hz)
  rw [kBall_prod]
  refine ⟨?_, hd.mono (le_max_left ..)⟩
  change High _ ((θ + _) - (θ + _))
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  simpa using ((hd.mono (le_max_right ..)).apply 0).smul_price hp

lemma calm {G : LabTen} (ha : 0 ≤ a) (hb : a < b)
    (h : SmoothZ (Function.uncurry G) (Set.univ ×ˢ shell a b))
    (e : ∀ θ x, x ∈ shell a b → G θ x = G 0 x)
    (s : ∀ x ∈ shell a b, (G 0 x).IsSymm) (ν x) (hx : x ∈ shell a b) : Calm ν x G := by
  have hh : HolAt (G 0) x :=
    let ⟨_, h⟩ := h
    ⟨_, fun _ ha hm => h.hol (0, x) ⟨trivial, hx⟩ (.pair (.const _) ha)
      (fun _ hz => by rw [kBall_prod]; exact ⟨by change High _ (0-0 : Phase); zprice [], hm hz⟩)⟩
  exact ⟨hh, shell_symm ha hb hx hh s, fun θ =>
    shell_germ ha hb hx (stamp_hol h hx ν θ) hh (fun _ hy => e _ _ hy)⟩

end Bridge

/-! ## Neutral field equations -/

section
open Ext.EE.Spot
variable {m : K} {Q : KMat 3 3} {ν : Phase} {x : KV 4} {g h : LabTen}

variable [Cal.ZoomTheory] [ADS.Collar.Theory] [WAction.Theory]

lemma nice_z (x : KV 4) : Cal.nice kZ x := ADS.Collar.nice_z _

namespace Calm

lemma nice (hg : Calm ν x g) : Cal.niceM (g 0) x := Cal.niceM_zoom.mpr hg.hol

lemma agree (hg : Calm ν x g) (θ) : g 0 =ᶠ[Cal.hood x] stamp ν g θ := (hg.neutral θ).symm

lemma metric (hg : Calm ν x g) (hd : (g 0 x).det ≠ 0) : IsMetricAt (g 0) x :=
  ⟨hg.nice, hg.symm, hd⟩

lemma interior (hg : Calm ν x g) (hz : kZ x ≠ 0) (hd : (g 0 x).det ≠ 0) :
    WAction.Interior kZ (g 0) x :=
  WAction.Theory.interior (Fintype.card_fin _) (nice_z x) (hg.metric hd) hz

lemma jet (hg : Calm ν x g) (θ) :
    WAction.wjet kZ (stamp ν g θ) x = WAction.wjet kZ (g 0) x :=
  ((WAction.wjet_slot kZ x).congr hg.nice (hg.agree θ)).symm

lemma data (hg : Calm ν x g) (θ) :
    WAction.data kZ (vol (stamp ν g θ)) (stamp ν g θ) x =
      WAction.data kZ (vol (g 0)) (g 0) x := by
  rw [WAction.data, WAction.data, hg.jet, vol, vol, Cal.hood_self (hg.agree θ)]

lemma phys_res (hg : Calm ν x g) (hz : kZ x ≠ 0) (hd : (g 0 x).det ≠ 0) (θ) :
    kZ x ^ 2 • res ν g θ x = density (-3) (vol (phys g 0)) (phys g 0) x := by
  unfold res stamped unstamp
  beta_reduce
  rw [FG.res, FG.stripM_of_ne hz, show ADS.Collar.z = kZ from rfl, WAction.S, WAction.T, hg.data]
  change kZ x ^ 2 • (kZ x ^ 4)⁻¹ • WAction.S kZ (vol (g 0)) (g 0) x = _
  rw [(hg.interior hz hd).phys_S, ← WAction.vol_phys (Fintype.card_fin _), smul_smul, smul_smul]
  rw [show kZ x ^ 2 * (kZ x ^ 4)⁻¹ * kZ x ^ 2 = 1 by field_simp, one_smul]
  rfl

lemma phys_lin (hg : Calm ν x g) (hh : Calm ν x h) (hz : kZ x ≠ 0) (hd : (g 0 x).det ≠ 0) (θ) :
    kZ x ^ 2 • linRes ν g h θ x = linDensity (-3) (vol (phys g 0)) (phys g 0) (phys h 0) x := by
  unfold linRes stamped₂ unstamp
  beta_reduce
  rw [FG.dres, FG.stripM_of_ne hz, show ADS.Collar.z = kZ from rfl, WAction.dS, WAction.dT, hg.data, hh.jet]
  change kZ x ^ 2 • (kZ x ^ 4)⁻¹ • WAction.dS kZ (vol (g 0)) (g 0) (h 0) x = _
  rw [(hg.interior hz hd).phys_dS _ hh.nice, ← WAction.vol_phys (Fintype.card_fin _), smul_smul, smul_smul]
  rw [show kZ x ^ 2 * (kZ x ^ 4)⁻¹ * kZ x ^ 2 = 1 by field_simp, one_smul]
  rfl

lemma neutral_res (hg : Calm ν x g) (hz : kZ x ≠ 0) (hd : (g 0 x).det ≠ 0) (θ) :
    res ν g θ x = res ν g 0 x :=
  smul_right_injective _ (pow_ne_zero 2 hz) ((hg.phys_res hz hd θ).trans (hg.phys_res hz hd 0).symm)

lemma neutral_lin (hg : Calm ν x g) (hh : Calm ν x h) (hz : kZ x ≠ 0) (hd : (g 0 x).det ≠ 0) (θ) :
    linRes ν g h θ x = linRes ν g h 0 x :=
  smul_right_injective _ (pow_ne_zero 2 hz) ((hg.phys_lin hh hz hd θ).trans (hg.phys_lin hh hz hd 0).symm)

lemma div (hg : Calm ν x g) (hh : Calm ν x h) (θ) :
    divB ν g h θ x = WAction.divB kZ (g 0) (h 0) x := by
  unfold divB stamped₂ unstamp
  beta_reduce
  symm
  unfold WAction.divB divDen christ
  rw [dm_congr hg.nice (hg.agree (θ - x 0 • ν)),
    dm_congr hh.nice (hh.agree (θ - x 0 • ν)), Cal.hood_self (hg.agree (θ - x 0 • ν)),
    Cal.hood_self (hh.agree (θ - x 0 • ν))]

end Calm

/-! ## Covariance -/

lemma linear_geom {n : ℕ} (A : KMat n n) (x) :
    Cal.niceV (A *ᵥ ·) x ∧ Cal.Jac (A *ᵥ ·) x = A := by
  have h i j : Cal.nice (fun y => A i j * y j) x :=
    (Cal.nice_const _).mul (Cal.nice_proj _)
  refine ⟨fun i => Cal.nice_sum (s := Finset.univ) (f := fun y j => A i j * y j) (h i), ?_⟩
  ext i j
  change Cal.D j (fun y => ∑ k, A i k * y k) x = _
  rw [Cal.D_sum (f := fun y k => A i k * y k) (h i)]
  simp [Cal.D_const_mul _ (Cal.nice_proj _), Cal.D_proj]

namespace Seating
open scoped TensorRing.Gen

variable (H : Seating m Q)
include H

lemma lab_matrix : toLab m Q = ((m • cabinMat Q) *ᵥ ·) := by
  funext y; rw [toLab, Matrix.smul_mulVec]

lemma jac_lab (x) : EE.Spot.jac K (toLab m Q) x = m • cabinMat Q := by
  rw [H.lab_matrix, jac_self, (linear_geom _ _).2]

lemma jac_det (x) : (EE.Spot.jac K (toLab m Q) x).det = m ^ 4 / 8 := by
  rw [H.jac_lab, Matrix.det_smul, H.det, Fintype.card_fin]; ring

lemma jac_pos (x) : 0 < (EE.Spot.jac K (toLab m Q) x).det := by
  rw [H.jac_det]; exact div_pos (pow_pos H.pos _) (by norm_num)

lemma chart (x) : IsChartAt (toLab m Q) x :=
  ⟨by rw [H.lab_matrix]; exact (linear_geom _ _).1, (H.jac_pos x).ne'⟩

lemma covector (g) : inner m Q g =
    fun y => (m^2)⁻¹ • EE.Spot.pull (toLab m Q) (phys g 0) y := by
  funext y
  simp only [inner, EE.Spot.pull, EE.pull, phys, WAction.phys, H.jac_lab,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := H.pos.ne'
  ring_nf
  field_simp

lemma dual (h) : innerF m Q h =
    pullDen (toLab m Q) (fun x => kZ x ^ 2 • h 0 x) := by
  funext y
  rw [pullDen, H.jac_det, H.jac_lab, inv_smul H.pos.ne']
  simp only [innerF, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := H.pos.ne'
  field_simp

lemma volume (f : Inn) (y) : vol (EE.Spot.pull (toLab m Q) f) y =
    (EE.Spot.jac K (toLab m Q) y).det * vol f (toLab m Q y) := by
  rw [vol_pull, ← jac_self, abs_of_pos (H.jac_pos y)]

lemma volume₂ (f : Inn) (y) :
    vol (fun z => (m^2)⁻¹ • f z) y = ((m^2)⁻¹)^2 * vol f y :=
  vol_smul (Fintype.card_fin _) _

lemma cost : (m^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ H.pos.ne')

lemma cosm : -3*m^2 = ((m^2)⁻¹)⁻¹ * -3 := by rw [inv_inv, mul_comm]

variable [EE.Theory] {y : KV 4}

lemma res_eq (hg : Calm ν (toLab m Q y) g) (hz : kZ (toLab m Q y) ≠ 0)
    (hd : (g 0 (toLab m Q y)).det ≠ 0) :
    innerF m Q (res ν g) y = density (-3*m^2) (vol (inner m Q g)) (inner m Q g) y := by
  have hg' : IsMetricAt (phys g 0) _ := (hg.interior hz hd).phys_metric
  rw [H.dual, H.covector, H.cosm,
    density_smul H.cost (hg'.pull (H.chart y)).nice _ _ (H.volume₂ _ y),
    (H.chart y).density_pull hg' _ _ (H.volume _ y), pullDen, pullDen, hg.phys_res hz hd]

lemma linRes_eq (hg : Calm ν (toLab m Q y) g) (hh : Calm ν (toLab m Q y) h)
    (hz : kZ (toLab m Q y) ≠ 0) (hd : (g 0 (toLab m Q y)).det ≠ 0) :
    innerF m Q (linRes ν g h) y =
      linDensity (-3*m^2) (vol (inner m Q g)) (inner m Q g) (inner m Q h) y := by
  have hg' : IsMetricAt (phys g 0) _ := (hg.interior hz hd).phys_metric
  have hh' : IsSymmAt (phys h 0) _ :=
    let h := WAction.SymAt.phys ⟨hh.nice, hh.symm⟩ (nice_z _) hz
    ⟨h.nice, h.symm⟩
  rw [H.dual, H.covector, H.covector, H.cosm,
    linDensity_smul_metric H.cost (hg'.pull (H.chart y)).nice _ _
      (hh'.pull (H.chart y).nice).nice (H.volume₂ _ y),
    (H.chart y).linDensity_pull hg' hh' _ _ (H.volume _ y), pullDen, pullDen, hg.phys_lin hh hz hd]

omit H in
lemma div_scale_aux (z : K) (dz : Fin 4 → K) (G F U : Matrix (Fin 4) (Fin 4) K)
    (dG dF : Fin 4 → Matrix (Fin 4) (Fin 4) K)
    (hz : z ≠ 0) (hG : G.IsSymm) (hF : F.IsSymm) (hU : U * G = 1) :
    EE.divDen (z⁻¹ • EE.christ U (EE.weightOne z dz G dG))
        (z^2 • F) (fun i => (dz i * z + z * dz i) • F + z^2 • dF i) =
      z • (z • EE.divDen (EE.christ U dG) F dF + EE.pair G F • (U *ᵥ dz)) := by
  have contr (i j) : ∑ k, U i k * G k j = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply, hU, Matrix.one_apply]
  funext i
  simp only [EE.divDen, EE.christ, EE.pair, EE.weightOne, Matrix.mulVec, dotProduct,
    Pi.smul_apply, Pi.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, EE.half, map_inv₀, map_ofNat]
  tensor_ring [hG.apply, hF.apply, contr, mul_inv_cancel₀ hz]

omit H in
lemma phys_div (hg : Calm ν x g) (hh : Calm ν x h) (hz : kZ x ≠ 0)
    (hd : (g 0 x).det ≠ 0) (θ) :
    divDen (phys g 0) (fun y => kZ y ^ 2 • h 0 y) x =
      kZ x • divB ν g h θ x := by
  have eq : phys g 0 = scale kZ (g 0) := by
    funext
    rw [scale, phys, WAction.phys, inv_pow]
  have n := nice_z x
  have d : dm (fun y => kZ y ^ 2 • h 0 y) x =
      fun i => (ds kZ x i * kZ x + kZ x * ds kZ x i) • h 0 x + kZ x ^ 2 • dm (h 0) x i := by
    funext i
    simp only [sq]
    rw [dm_smul (n.mul n) hh.nice, Cal.D_mul n n]; rfl
  rw [eq, divDen, d, christ_scale n hz hg.nice, hg.div hh]
  exact div_scale_aux _ _ _ _ _ _ _ hz (hg.metric hd).isSymm
    (Cal.hood_self (x := x) (p := fun y => (h 0 y).IsSymm) hh.symm) (Matrix.nonsing_inv_mul _ hd.isUnit)

lemma div_eq (hg : Calm ν (toLab m Q y) g) (hh : Calm ν (toLab m Q y) h)
    (hz : kZ (toLab m Q y) ≠ 0) (hd : (g 0 (toLab m Q y)).det ≠ 0) (θ) :
    divDen (inner m Q g) (innerF m Q h) y =
      (m^3/8 * kZ (toLab m Q y)) • ((cabinMat Q)⁻¹ *ᵥ divB ν g h θ (toLab m Q y)) := by
  have hg' : IsMetricAt (phys g 0) _ := (hg.interior hz hd).phys_metric
  have hh' : Cal.niceM (fun x => kZ x ^ 2 • h 0 x) _ := hh.nice.smul ((nice_z _).pow 2)
  rw [H.dual, H.covector, divDen_smul_metric H.cost (hg'.pull (H.chart y)).nice,
    (H.chart y).divDen_pull hg' hh', H.jac_det, H.jac_lab, inv_smul H.pos.ne',
    phys_div hg hh hz hd θ, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul]
  congr 1
  have := H.pos.ne'
  field_simp

lemma transfer : Transfer m Q :=
  ⟨H.det, H.inv, H.price, price_AX _ H.axes.1, H.lab_cabin, H.cabin_lab, H.lab, H.cab, H.lab_srad,
    H.cabin_srad, H.lab_mem, H.cabin_mem, H.det_inner, H.res_eq, H.linRes_eq, H.div_eq⟩

end Seating

end

namespace Bridge

/-! ## Extension between shells -/

variable [ArcTheory] [GenericTheory]

variable {m : K} {Q : KMat 3 3} {a b : K}

lemma pre_vec {i j} {E R : Type} [Arcs E] [Reps E R] {s : Set (KV i)} {t : Set (KV j)}
    (L : KV i →ₗ[K] KV j) {f : KV j → E} (h : SmoothZ f t) (hm : Set.MapsTo L s t) :
    SmoothZ (fun x => f (L x)) s := by
  obtain ⟨p, h⟩ := h
  have he : HolAt (fun x => L x) 0 := HolAt.id.linear L
  obtain ⟨q, hq⟩ := he.contAtZ p
  have hi : RegularZ q (fun x => x) s := ⟨.id, fun _ _ _ hf _ => hf⟩
  refine (h.comp (hi.linear L) hm ?_).smoothZ
  intro x _ y hy
  change High _ (L y - L x)
  rw [← map_sub]
  simpa only [mem_disc, map_zero, sub_zero] using hq (show y - x ∈ disc q 0 by rw [mem_disc, sub_zero]; exact hy)

def belt (a b : K) : Set (KV 3) := {x | krad x ∈ Set.Icc a b}

lemma belt_compact (ha : 0 ≤ a) : CompactZ (belt a b) := by
  let p := fun x : K × KS2 => x.1 • x.2.1
  have h : p '' (Set.Icc a b ×ˢ Set.univ) = belt a b := by
    ext x; constructor
    · rintro ⟨⟨r, n⟩, ⟨hr, _⟩, rfl⟩
      change krad (r • n.1) ∈ Set.Icc a b
      rw [krad_smul, KSph.krad_val, mul_one, abs_of_nonneg (ha.trans hr.1)]
      exact hr
    · intro hx
      refine ⟨(krad x, KSph.toSph x), ⟨hx, trivial⟩, ?_⟩
      change krad x • _ = _
      by_cases hx : x = 0
      · rw [hx, krad_zero, zero_smul]
      · rw [KSph.val_toSph hx, smul_smul, mul_inv_cancel₀ (KSph.krad_ne hx), one_smul]
  rw [← h]
  exact ((KModel.compactZ_Icc _ _).prod (compactZ_ksph _)).image
    (LiftsOn.id.fst.smul LiftsOn.id.snd.ksph_val)

lemma factor_ne (hb : b < 1) {x} (hx : x ∈ belt a b) : KSph.factor x - 1 ≠ 0 := by
  have h : krad x ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ (hx.2.trans_lt hb) (krad_nonneg _) (by norm_num : 2 ≠ 0)
  refine (sub_pos.mpr ?_).ne'
  rw [KSph.factor, ← krad_sq, lt_div_iff₀ (by positivity)]
  linarith only [h]

lemma z_ne (hb : b < 1) {x} (hx : x ∈ shell a b) : kZ x ≠ 0 := factor_ne hb hx

lemma identity {A R : Type} [Arcs A] [Reps A R] [KClose A] {U : Set A} :
    SmoothZ (fun x => x) U :=
  ⟨0, .id, fun _ _ _ hf _ => hf⟩

def sp : KV 4 →ₗ[K] KV 3 where
  toFun := ksp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma factor_smooth (ha : 0 ≤ a) : SmoothZ (fun x => KSph.factor x - 1) (belt a b) := by
  have h : SmoothZ (fun x => x ⬝ᵥ x) (belt a b) :=
    .sum (t := Finset.univ) (f := fun (x : KV 3) i => x i * x i) (fun i _ => (identity.apply i).mul (identity.apply i))
  refine ((SmoothZ.const 2).div ((SmoothZ.const 1).add h) (belt_compact ha) (fun x _ => ?_)).sub (.const _)
  rw [← krad_sq]
  positivity

lemma z_smooth (ha : 0 ≤ a) : SmoothZ kZ (shell a b) :=
  pre_vec sp (factor_smooth (b := b) ha) (fun _ h => h)

lemma z_inv (ha : 0 ≤ a) (hb : b < 1) : SmoothZ (fun x => (kZ x ^ 2)⁻¹) (shell a b) :=
  pre_vec sp (((factor_smooth (b := b) ha).pow 2).inv (belt_compact ha)
    (fun _ h => pow_ne_zero _ (factor_ne hb h))) (fun _ h => h)

lemma lifts_rad : Lifts AxK.srad := by
  rw [show AxK.srad = fun x => K.sqrt (sp x ⬝ᵥ sp x) by rfl]
  have h : Lifts sp := LiftsOn.id.linear sp
  exact (LiftsOn.sum (s := Finset.univ) (f := fun i x => sp x i * sp x i)
    (fun i _ => (h.apply i).mul (h.apply i))).sqrt

/-- Extend by zero past a wall, given slack. No special values past the
_other_ wall are needed beyond the stated agreement near that wall. -/
lemma past {f g : Inn} {d r : K} (hr : r < b) (h : SmoothZ g (shell a b))
    (hi : ∀ x, AxK.srad x ≤ b → f x = g x) (ho : ∀ x, r ≤ AxK.srad x → f x = 0) :
    SmoothZ f (shell a d) := by
  obtain ⟨p, h⟩ := h
  let u := (b+r)/2
  have hr' : r < u := by unfold u; linarith
  have hb' : u < b := by unfold u; linarith
  obtain ⟨q, hq⟩ := exists_low (sub_pos.mpr hr').ne'
  let w := max p q
  have slack {x y} (hy : y ∈ kBall w x) : |AxK.srad y - AxK.srad x| < u - r :=
    lt_of_lt_of_eq (((high_rad hy).mono (le_max_right ..)).abs_lt hq) (abs_of_pos (sub_pos.mpr hr'))
  have zone {x} (hx : x ∈ shell a d) (hu : AxK.srad x ≤ b) : x ∈ shell a b :=
    shell_iff.mpr ⟨(shell_iff.mp hx).1, hu⟩
  refine ⟨w, ?_, ?_⟩
  · have hz : LiftsOn AxK.srad (kThick w (shell a d)) := lifts_rad.mono (Set.subset_univ _)
    refine LiftsOn.glue₂ (.lt hz (.const u)) (.lt (.const r) hz)
      (fun x _ => (lt_or_ge (AxK.srad x) u).imp id (fun h => hr'.trans_le h)) ?_ ?_
    · refine (h.lifts.mono ?_).congr fun _ hh => (hi _ (hh.2.trans hb').le).symm
      rintro y ⟨⟨x, hx, hy⟩, hu⟩
      have hr0 := (abs_lt.mp (slack hy)).1
      unfold u at *
      exact ⟨x, zone hx (by linarith only [hu, hr0]), High.mono hy (le_max_left ..)⟩
    · exact (LiftsOn.const 0).congr fun _ hh => (ho _ hh.2.le).symm
  · intro x hx
    rcases le_total (AxK.srad x) u with hs|hs
    · refine ((h.hol x (zone hx (hs.trans hb'.le))).mono
        (fun _ hy => High.mono hy (le_max_left ..))).congr fun y hy => (hi _ ?_).symm
      have hr0 := (abs_lt.mp (slack hy)).2
      unfold u at *
      linarith only [hr0, hs]
    · refine (Hol.const 0).congr fun _ hy => (ho _ ?_).symm
      linarith only [hs, (abs_lt.mp (slack hy)).1]

end Bridge

namespace Bridge

open AxK (shiftT parity parityM EvenAt)

/-! ## Parity and periodicity -/

lemma parityK {j : K} (hj : IntK j) : ∃ i, IntK i ∧ (j = 2*i ∨ j = 2*i+1) := by
  obtain ⟨i, hi, h, h'⟩ := IntK.exists_floor (j/2)
  refine ⟨i, hi, ?_⟩
  have h2 : IntK (2*i) := two_mul i ▸ hi.add hi
  rcases (show 2*i ≤ j by linarith).eq_or_lt with e | e
  · exact .inl e.symm
  right
  apply le_antisymm _ (h2.add_one_le hj e)
  by_contra! g
  linarith [(h2.add .one).add_one_le hj g]

lemma mir_cell : mirDisk = cell (-1) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [mirDisk, Matrix.diagonal_apply, cell00, cell0s, cells, Matrix.one_apply]
  · exact (Fin.succ_ne_zero _).symm
  · split <;> simp

lemma parityM_eq : parityM = mirDisk := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [AxK.parityM, keta, mirDisk, Matrix.diagonal_apply]
  all_goals split <;> simp

lemma commute (A) : parityM * cell A = cell A * parityM := by
  rw [parityM_eq, mir_cell, cell_mul, cell_mul, neg_one_mul, mul_neg_one]

lemma shift_rad (p x) : AxK.srad (shiftT p x) = AxK.srad x := by rw [shiftT, srad, srad, ksp_ktx]

lemma par_rad (x) : AxK.srad (parity x) = AxK.srad x := by rw [parity, srad, srad, ksp_ktx, krad_neg]

/-- A single neutral tensor, on either annulus. -/
structure Round (s : Set (KV 4)) (P : K) (g : Inn) : Prop where
  smooth : SmoothZ g s
  symm : ∀ x ∈ s, (g x).IsSymm
  per : ∀ x ∈ s, ∀ j, IntK j → g (shiftT (P*j) x) = g x
  even : ∀ x ∈ s, EvenAt g x

variable [ArcTheory] [GenericTheory]

namespace Round

variable {s t : Set (KV 4)} {P P' : K} {g : Inn}

lemma pre (h : Round s P g) (L : KV 4 →ₗ[K] KV 4) (hl : Set.MapsTo L t s)
    (he : ∀ x, L (parity x) = parity (L x))
    (hp : ∀ x j, L (shiftT (P'*j) x) = shiftT (P*j) (L x)) :
    Round t P' (fun x => g (L x)) where
  smooth := pre_vec _ h.smooth hl
  symm _ hx := h.symm _ (hl hx)
  even x hx := by rw [EvenAt, he]; exact h.even _ (hl hx)
  per x hx j hj := by rw [hp]; exact h.per _ (hl hx) j hj

lemma twist (h : Round s P g) (A) :
    Round s P (fun x => cell A * g x * (cell A)ᵀ) where
  smooth := ((SmoothZ.const _).mul h.smooth).mul (.const _)
  symm x hx := by simp only [Matrix.IsSymm, Matrix.transpose_mul, (h.symm x hx).eq,
    Matrix.transpose_transpose, mul_assoc]
  per _ hx _ hj := by rw [h.per _ hx _ hj]
  even x hx := by
    rw [EvenAt, h.even x hx, cell_transpose, ← mul_assoc, ← mul_assoc, ← commute]
    simp only [mul_assoc]
    rw [commute]

lemma weight (h : Round s P g) (f : K → K) (hf : SmoothZ (fun x => f (kZ x)) s) :
    Round s P (fun x => f (kZ x) • g x) where
  smooth := hf.smul h.smooth
  symm _ hx := (h.symm _ hx).smul _
  per x hx _ hj := by
    rw [h.per x hx _ hj, kZ, shiftT]
    change f (KSph.factor (ksp _) - 1) • _ = _
    rw [ksp_ktx]
    rfl
  even x hx := by
    have hz : kZ (parity x) = kZ x := by
      change KSph.factor (ksp _) - 1 = KSph.factor (ksp _) - 1
      rw [parity, ksp_ktx, KSph.factor, KSph.factor, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [EvenAt, hz, h.even x hx, Matrix.mul_smul, Matrix.smul_mul]

end Round

variable {m : K} {Q : KMat 3 3}

lemma cabin_sub (hm : 2*m < 1) : cabinShell m ⊆ fieldShell m :=
  fun _ hx => ⟨hx.1, hx.2.trans hm.le⟩

lemma shift_period (p q x) : shiftT (p+q) x = shiftT q (shiftT p x) := by
  simp [shiftT, add_assoc]

lemma shift_shell (p : K) {a b : K} {x} (hx : x ∈ shell a b) : shiftT p x ∈ shell a b := by
  rwa [shell_iff, shift_rad, ← shell_iff]

lemma round_lab (hm : 2*m < 1) {F} (h : NeatB m F) :
    Round (cabinShell m) K.pi (F.1 0) where
  smooth := h.smooth.smooth.right (fun _ hx => ⟨trivial, cabin_sub hm hx⟩)
  symm x hx := h.symm _ _ (cabin_sub hm hx)
  even x hx := by
    have e := h.invt 0 (x 0) (ksp x) (by rw [ktx_ksp]; exact cabin_sub hm hx)
    rw [ktx_ksp] at e
    rw [EvenAt, parityM_eq]
    exact e
  per x hx j hj := by
    have d (y) (hy : y ∈ cabinShell m) : F.1 0 (shiftT K.pi y) = F.1 0 y := by
      rw [← h.neutral (0+Phase.deck) _ (shift_shell K.pi hy), shiftT,
        h.deck 0 (y 0) (ksp y) (by rw [ktx_ksp]; exact cabin_sub hm hy), ktx_ksp]
    obtain ⟨i, hi, e⟩ := parityK hj
    have e0 : F.1 0 (shiftT (K.pi * (2*i)) x) = F.1 0 x := by
      rw [← mul_assoc, mul_comm K.pi, shiftT,
        h.smooth.time _ _ _ (by rw [ktx_ksp]; exact cabin_sub hm hx) _ hi, ktx_ksp]
    rcases e with rfl|rfl
    · exact e0
    · rw [mul_add, mul_one, shift_period, d _ (shift_shell _ hx), e0]

def labL (m : K) (Q : KMat 3 3) : KV 4 →ₗ[K] KV 4 := m • (cabinMat Q).mulVecLin

def cabL (m : K) (Q : KMat 3 3) : KV 4 →ₗ[K] KV 4 := m⁻¹ • (cabinMat Q)⁻¹.mulVecLin

variable (H : Seating m Q)
include H

lemma radius : 0 ≤ 3 / 2 * m := mul_nonneg (by norm_num) H.pos.le

lemma to_inner {f} (h : Round (cabinShell m) K.pi f) :
    Round cabin (K.pi/m) (fun x => f (toLab m Q x)) := by
  refine h.pre (labL m Q) (fun _ hx => (H.lab_mem _).mpr hx) ?_ ?_
  · intro x
    change toLab m Q _ = parity (toLab m Q _)
    simp [H.lab, parity, Matrix.mulVec_neg]
  · intro x j
    change toLab m Q _ = shiftT _ (toLab m Q _)
    rw [H.lab, H.lab]
    simp only [shiftT, ksp_ktx, ktx_zero]
    congr 1
    have := H.pos.ne'
    field_simp

lemma to_outer {f} (h : Round cabin (K.pi/m) f) :
    Round (cabinShell m) K.pi (fun x => f (toCabin m Q x)) := by
  refine h.pre (cabL m Q) (fun _ hx => (H.cabin_mem _).mpr hx) ?_ ?_
  · intro x
    change toCabin m Q _ = parity (toCabin m Q _)
    simp [H.cab, parity, Matrix.mulVec_neg]
  · intro x j
    change toCabin m Q _ = shiftT _ (toCabin m Q _)
    rw [H.cab, H.cab]
    simp only [shiftT, ksp_ktx, ktx_zero]
    congr 1
    ring

lemma dome_neat (hm : 2*m < 1) {g a} (h : NeatB m (g, a)) :
    Neat (K.pi/m) (dome m Q g a) ∧ EvenPair (dome m Q g a) := by
  have ht := (round_lab hm h).twist (((2 : K)⁻¹ • Q)ᵀ)
  rw [← cell_transpose, ← H.C, Matrix.transpose_transpose] at ht
  have r := to_inner H (ht.weight (fun z => (z^2)⁻¹) (z_inv (radius H) hm))
  exact ⟨⟨⟨r.smooth, r.per⟩, h.screen, r.symm⟩, r.even, h.evenK⟩

lemma inward (hm : 2*m < 1) {F} (h : NeatB m F) :
    Neat (K.pi/m) (innerB m Q F) ∧ EvenPair (innerB m Q F) := by
  have ht := (round_lab hm h).twist ((2 : K) • Qᵀ)
  rw [← H.inv] at ht
  have r := to_inner H (ht.weight (fun z => m^2/8 * z^2)
    ((SmoothZ.const _).mul ((z_smooth (radius H)).pow 2)))
  exact ⟨⟨⟨r.smooth, r.per⟩, h.screen, r.symm⟩, r.even, h.evenK⟩

lemma sharp_zero {f : Inn} {r} (h : ShortF r f) {x} (hl : 3/2*m ≤ AxK.srad x)
    (hr : r*m/2 ≤ AxK.srad x) (θ) : outerF m Q f θ x = 0 := by
  simp only [outerF]
  split
  · next hu =>
      rw [h, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      · exact (H.cabin_mem x).mpr (shell_iff.mpr ⟨hl, hu⟩)
      · rw [H.cabin_srad, div_mul_eq_mul_div, le_div_iff₀ H.pos]
        linarith only [hr]
  · rfl

lemma outer_short {F : Pair} {r} (h : ShortF r F.1) (x) (hx : x ∈ fieldShell m)
    (hr : r*m/2 ≤ AxK.srad x) (θ) : (outerB m Q F).1 θ x = 0 :=
  sharp_zero H h (shell_iff.mp hx).1 hr θ

omit H in
lemma round_sharp {a b r P : K} {f : Inn} (hr : r < b)
    (h : Round (shell a b) P f)
    (ho : ∀ x, r ≤ AxK.srad x → (if AxK.srad x ≤ b then f x else 0) = 0) :
    Round (shell a 1) P (fun x => if AxK.srad x ≤ b then f x else 0) := by
  have hx' {x} (hx : x ∈ shell a 1) (hu : AxK.srad x ≤ b) : x ∈ shell a b :=
    shell_iff.mpr ⟨(shell_iff.mp hx).1, hu⟩
  refine ⟨past hr h.smooth (fun _ hu => ite_eq_left hu) ho, ?_, ?_, ?_⟩
  · intro x hx
    split
    · exact h.symm x (hx' hx ‹_›)
    · exact Matrix.isSymm_zero
  · intro x hx j hj
    rw [shift_rad]
    split
    · exact h.per x (hx' hx ‹_›) j hj
    · rfl
  · intro x hx
    rw [EvenAt, par_rad]
    split
    · exact h.even x (hx' hx ‹_›)
    · rw [Matrix.mul_zero, Matrix.zero_mul]

lemma round_out (hm : 2*m < 1) {f : Inn} {r}
    (hf : Round cabin (K.pi/m) f) (hs : ShortF r f) (hr : r < 4) :
    Round (fieldShell m) K.pi (outerF m Q f 0) := by
  have ht := (to_outer H hf).twist ((2 : K)⁻¹ • Q)
  rw [← H.C] at ht
  have hu : max (3/2*m) (r*m/2) < 2*m :=
    max_lt (by linarith only [H.pos]) (by linarith only [mul_lt_mul_of_pos_right hr H.pos])
  refine round_sharp hu (ht.weight (fun z => (m^2/8*z^2)⁻¹) ?_) ?_
  · simp only [mul_inv]
    exact (SmoothZ.const _).mul (z_inv (radius H) hm)
  · exact fun x hx => sharp_zero H hs (max_le_iff.mp hx).1 (max_le_iff.mp hx).2 0

omit H in
lemma round_neat {f : Inn} {a : Dials} (h : Round (fieldShell m) K.pi f)
    (ha : NeatK (K.pi/m) a) (he : EvenK a) : NeatB m (fun _ => f, a) where
  smooth := {
    smooth := h.smooth.pre_snd (fun _ hx => hx.2)
    phase := by intros; intro _ _ _; rfl
    time := by
      intro _ t x hx j hj
      have hp := h.per _ hx (j+j) (hj.add hj)
      rw [shiftT, ktx_zero, ksp_ktx, show K.pi * (j+j) = 2*K.pi*j by ring] at hp
      exact hp
  }
  symm _ := h.symm
  neutral _ _ _ := rfl
  deck := by
    intro _ t x hx
    have hp := h.per _ hx 1 .one
    rw [shiftT, ktx_zero, ksp_ktx, mul_one] at hp
    exact hp
  invt := by
    intro _ t x hx
    have hp := h.even _ hx
    rw [EvenAt, parity, ktx_zero, ksp_ktx, parityM_eq] at hp
    exact hp
  screen := ha
  evenK := he

lemma outward (hm : 2*m < 1) {F : Pair} {r}
    (h : Neat (K.pi/m) F) (he : EvenPair F)
    (hs : ShortF r F.1) (hr : r < 4) : NeatB m (outerB m Q F) :=
  round_neat (round_out H hm ⟨h.bulk.smooth, h.sym, h.bulk.per, he.bulk⟩ hs hr) h.screen he.screen

lemma inner_outer (hm : 2*m < 1) (F) : Same (innerB m Q (outerB m Q F)) F := by
  refine ⟨fun y hy => ?_, rfl⟩
  have hx := (H.lab_mem y).mpr hy
  have hn : (m^2/8 * kZ (toLab m Q y)^2) ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero _ H.pos.ne') (by norm_num)) (pow_ne_zero _ (z_ne hm hx))
  simp only [innerB, outerB, innerF, outerF, ite_eq_left (shell_iff.mp hx).2, H.cabin_lab]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  simp only [← mul_assoc, Matrix.nonsing_inv_mul _ H.unit, one_mul]
  rw [mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ H.unit, Matrix.transpose_one, mul_one]

lemma inner_congr (hm : 2*m < 1) {F G} (h : SameB m F G) :
    Same (innerB m Q F) (innerB m Q G) := by
  refine ⟨fun _ hy => ?_, h.2⟩
  simp only [innerB, innerF, h.1 _ _ (cabin_sub hm ((H.lab_mem _).mpr hy))]

lemma dome_congr (hm : 2*m < 1) {g a h b} (e : SameB m (g, a) (h, b)) :
    Same (dome m Q g a) (dome m Q h b) := by
  refine ⟨fun _ hy => ?_, e.2⟩
  have he : g _ _ = h _ _ := e.1 0 _ (cabin_sub hm ((H.lab_mem _).mpr hy))
  simp only [dome, inner, he]

lemma outer_congr {F G} (h : Same F G) :
    SameB m (outerB m Q F) (outerB m Q G) := by
  refine ⟨fun _ x hx => ?_, h.2⟩
  simp only [outerB, outerF]
  split
  · rw [h.1 ((H.cabin_mem x).mpr (shell_iff.mpr ⟨(shell_iff.mp hx).1, ‹_›⟩))]
  · rfl

end Bridge

/-!
# Accounting for the two sets of units

We convert bulk and surface work. When a load originated in
the cabin and was extended by zero, pairing it with an arbitrary
field takes place entirely on the neutral shell, so we compare
on that shell by explicit changes of variable (including the
factor of two from time doubling).
-/

namespace Bridge

variable [IntegrationTheory] [GenericTheory] [TorusAPI.HaarTheory] [KAreaSym] [KAreaRender]

lemma scale_box {a b c : K} {f g : K → K} (hab : a ≤ b) (hc : 0 < c)
    (hf : LiftsOn f (Set.Icc a b))
    (e : ∀ x ∈ Set.Icc a b, g (c*x) = f x) :
    (∫ᶻ x in c*a..c*b, g x) = c * (∫ᶻ x in a..b, f x) := by
  have s := boxZ_scale (a := c*a) (b := c*b) (c := c⁻¹) (f := f)
  rw [smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hc.ne', inv_mul_cancel_left₀ hc.ne',
    boxZ_set_k, Set.uIcc_of_le hab] at s
  rw [← s hf]
  simp only [smul_eq_mul]
  have h : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  rw [h, pow_one, mul_inv_cancel_left₀ hc.ne']
  apply integralZ_congr; intro x hx
  rw [boxZ_set_k, Set.uIcc_of_le (mul_le_mul_of_nonneg_left hab hc.le)] at hx
  beta_reduce
  rw [← e, mul_inv_cancel_left₀ hc.ne']
  rwa [Set.mem_Icc, le_inv_mul_iff₀ hc, inv_mul_le_iff₀ hc]

lemma double {P : K} {f : K → K} (hf : Lifts f) (e : ∀ t, f (t + P) = f t) :
    (∫ᶻ t in 0..2*P, f t) = 2 * (∫ᶻ t in 0..P, f t) := by
  have h := boxZ_translate (a := 0) (b := P) (t := P) (hf.mono (Set.subset_univ _))
  simp only [zero_add, e] at h
  rw [two_mul, ← boxZ_add_k (b := P) (hf.mono (Set.subset_univ _)), ← h, two_mul]

variable {m : K} {Q : KMat 3 3}

/-- Shell integral, given lifts in cabin units only. -/
lemma skin_compare (H : Seating m Q) (r c : K)
    {f : K → KS2 → K} {g : TField K}
    (hf : Lifts (Function.uncurry f)) (hp : ∀ t n, f (t+K.pi/m) n = f t n)
    (e : ∀ θ t (n : KS2), g θ (toLab m Q (ktx t (r • n.val))) = c * f t n) :
    skin (m/2*r) g =
      2*m*(m/2*r)^2*c * ∫ᶻ t in 0..K.pi/m, ∫ᶻ n, f t n ∂kArea2 := by
  let τ := K.pi/m
  let I := fun t => ∫ᶻ n, f t n ∂kArea2
  have hi : Lifts I := LiftsOn.integralZ_finite (hf.mono (Set.subset_univ _))
  have hd := double (P := τ) hi (fun t => by simp only [I, τ, hp])
  let v := fun n : KS2 => KSph.toSph (Qᵀ *ᵥ n.1)
  have hv (n : KS2) : (v n).1 = Qᵀ *ᵥ n.1 := by
    have hr : krad (Qᵀ *ᵥ n.1) = 1 := by rw [krad_moved _ H.tr, KSph.krad_val]
    rw [show v n = _ from rfl, KSph.val_toSph, hr, inv_one, one_smul]
    intro he; rw [he, krad_zero] at hr; exact zero_ne_one hr
  let G := fun θ t => ∫ᶻ n : KS2, g θ (ktx t ((m/2*r) • n.val)) ∂kArea2
  have e1 (θ t) : G θ (m*t) = c * I t := by
    have hl : Lifts (f t) := hf.comp (.pair (.const t) .id) (fun _ _ => trivial)
    unfold I
    rw [← kArea_comp_matrix Qᵀ v hl hv, ← integralZ_const_mul]
    apply integralZ_congr
    intro n _
    beta_reduce
    rw [← e θ, H.lab, ktx_zero, ksp_ktx, hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp H.axes.1, Matrix.one_mulVec, smul_smul]
  have e2 (θ) : (∫ᶻ t in 0..2*K.pi, G θ t) =
      m * (c * (2 * ∫ᶻ t in 0..τ, I t)) := by
    have ht : 0 ≤ 2 * τ := mul_nonneg zero_le_two (div_nonneg K.pi_pos.le H.pos.le)
    have h := scale_box ht H.pos ((LiftsOn.const c).mul (hi.mono (Set.subset_univ _)))
      (g := G θ) (fun t _ => e1 θ t)
    rw [mul_zero, show m * (2 * τ) = 2*K.pi by unfold τ; field_simp [H.pos.ne'],
      integralZ_const_mul, hd] at h
    exact h
  change (m/2*r)^2 * (∫ᶻ θ, ∫ᶻ t in 0..2*K.pi, G θ t ∂Phase.haar) = _ * (∫ᶻ t in 0..τ, I t)
  simp only [e2, integralZ_const, Phase.haar_mass, one_smul]
  ring

lemma lifts_tx {A R : Type} [Reps A R] {t : A → K} {y : A → KV 3} {s}
    (ht : LiftsOn t s) (hy : LiftsOn y s) : LiftsOn (fun a => ktx (t a) (y a)) s := by
  apply LiftsOn.pi
  intro i
  induction i using Fin.cases
  · exact ht
  · exact hy.apply _

lemma shell_tx {a b r : K} (ha : 0 ≤ a) (hr : r ∈ Set.Icc a b) (t) (n : KS2) :
    ktx t (r • n.val) ∈ shell a b := by
  rw [shell_iff, srad, ksp_ktx, krad_smul, abs_of_nonneg (ha.trans hr.1), KSph.krad_val, mul_one]
  exact hr

lemma bulk_compare (H : Seating m Q) {f : KV 4 → K} {g : TField K}
    (hl : LiftsOn f cabin) (hp : PerF (K.pi/m) f)
    (e : ∀ θ y, y ∈ cabin → g θ (toLab m Q y) = 8 / m^2 * f y) :
    bulk (3/2*m) (2*m) g = 2*m^2 * slab (K.pi/m) f := by
  let U := Set.Icc (3 : K) 4
  let F := fun (r t : K) (n : KS2) => f (ktx t (r • n.val))
  have hf : LiftsOn (fun p => F p.1.1 p.1.2 p.2) ((U ×ˢ Set.univ) ×ˢ Set.univ) := by
    exact hl.comp (lifts_tx LiftsOn.id.fst.snd (LiftsOn.id.fst.fst.smul LiftsOn.id.snd.ksph_val))
      (fun _ h => spoke_mem _ h.1.1 _)
  let T := boxZ 0 (K.pi/m)
  let I := fun r t => r^2 * ∫ᶻ n, F r t n ∂kArea2
  have hi : LiftsOn (Function.uncurry I) (U ×ˢ T.set) :=
    (LiftsOn.id.fst.pow 2).mul (.integralZ_finite (hf.mono (fun _ h => ⟨⟨h.1.1, trivial⟩, trivial⟩)))
  have hskin (r) (hr : r ∈ U) : skin (m/2*r) g = 4*m * ∫ᶻ t, I r t ∂T := by
    rw [skin_compare H r (8/m^2) (f := F r)]
    · unfold I T
      rw [integralZ_const_mul]
      have := H.pos.ne'
      field_simp
      ring
    · exact hf.comp (.pair (.pair (.const r) LiftsOn.id.fst) LiftsOn.id.snd)
        (fun _ _ => ⟨⟨hr, trivial⟩, trivial⟩)
    · intro t n
      have h := hp _ (spoke_mem t hr n) 1 .one
      rw [AxK.shiftT, ktx_zero, ksp_ktx, mul_one] at h
      exact h
    · exact fun θ t n => e _ _ (spoke_mem t hr n)
  have hs := scale_box (by norm_num) (half_pos H.pos)
    ((LiftsOn.const (4*m)).mul (.integralZ_finite hi)) (g := fun r => skin r g) hskin
  rw [bulk, show 3/2*m = m/2*3 by ring, show 2*m = m/2*4 by ring, hs,
    integralZ_const_mul, ← mul_assoc, integralZ_swap_finite (f := I), show m/2*(4*m) = 2*m^2 by ring]
  · rfl
  · rw [boxZ_set_k, Set.uIcc_of_le (by norm_num : (3 : K) ≤ 4)]
    exact hi

section

variable (A B C : KMat 4 4)

lemma ee_zero : EE.pair 0 A = 0 := by simp [EE.pair]

lemma ee_add : EE.pair (A+B) C = EE.pair A C + EE.pair B C := by
  simp [EE.pair, add_mul, Finset.sum_add_distrib]

lemma ee_smul (c : K) : EE.pair (c • A) B = c * EE.pair A B := by
  simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma ee_smul' (c : K) : EE.pair A (c • B) = c * EE.pair A B := by
  rw [EE.pair_comm, ee_smul, EE.pair_comm]

lemma ee_twist : EE.pair (C * A * Cᵀ) B = EE.pair A (Cᵀ * B * C) := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

lemma ee_lifts {X R : Type} [Reps X R] {s} {f g : X → KMat 4 4}
    (hf : LiftsOn f s) (hg : LiftsOn g s) :
    LiftsOn (fun x => EE.pair (f x) (g x)) s :=
  .sum (f := fun i x => ∑ j, f x i j * g x i j) (s := Finset.univ) (fun i _ =>
    .sum (f := fun j x => f x i j * g x i j) (fun j _ => (hf.entry i j).mul (hg.entry i j)))

end

lemma bounds (h₀ : 0 < m) (hm : 2*m < 1) : 0 ≤ 3/2*m ∧ 3/2*m < 2*m ∧ 3/2*m < 1 :=
  have h : 3/2*m < 2*m := by linarith only [h₀]
  ⟨mul_nonneg (by norm_num) h₀.le, h, h.trans hm⟩

variable [LinearTheory] [ArcTheory]

lemma weigh_outer (H : Seating m Q) (hm : 2*m < 1) {F : Pair} {r h b}
    (hn : Neat (K.pi/m) F) (he : EvenPair F) (hs : ShortF r F.1) (hr : r < 4)
    (hh : NeatB m (h, b)) :
    weigh m (outerB m Q F) (h, b) = 2*m^2 * work (K.pi/m) F (Kin.dome m Q h b) := by
  have hv := bounds H.pos hm
  have ho := outward H hm hn he hs hr
  have hd := (dome_neat H hm hh).1
  rw [weigh, work, mul_add]
  refine congrArg₂ (·+·) ?_ rfl
  rw [bulk_restrict_right hv.1 hv.2.1.le hm.le
    (f := fun θ x => EE.pair ((outerB m Q F).1 θ x) ((h, b).1 θ x))
    (ee_lifts ho.smooth.smooth.liftsOn hh.smooth.smooth.liftsOn)]
  · apply bulk_compare H (ee_lifts hn.bulk.smooth.liftsOn hd.bulk.smooth.liftsOn)
    · intro y hy j hj
      beta_reduce
      rw [hn.bulk.per y hy j hj, hd.bulk.per y hy j hj]
    · intro θ y hy
      have hx := (H.lab_mem y).mpr hy
      rw [hh.neutral θ _ hx]
      simp only [outerB, outerF, ite_eq_left (shell_iff.mp hx).2, H.cabin_lab, dome, inner,
        ee_smul, ee_twist, ee_smul']
      rw [← mul_assoc, mul_inv, inv_div]
  · intro θ x hx
    have hl : r*m/2 ≤ 2*m := by linarith only [mul_lt_mul_of_pos_right hr H.pos]
    beta_reduce
    rw [outer_short H hs x ⟨hv.2.1.le.trans hx.1, hx.2⟩ (hl.trans (shell_iff.mp hx).1), ee_zero]
    rfl

/-! ## Arcs of work -/

structure Film {A R : Type} [Reps A R] (s : Set A) (f : K → A → K) : Prop where
  lifts (z) (hz : z ∈ delta) : LiftsOn (f z) s
  path (x) (hx : x ∈ s) : Arc (fun z => f z x)

namespace Film

variable {A R B S : Type} [Reps A R] [Reps B S] {s : Set A}

lemma mul {f g} (hf : Film s f) (hg : Film s g) : Film s (fun z x => f z x * g z x) :=
  ⟨fun _ h => (hf.lifts _ h).mul (hg.lifts _ h), fun _ h => (hf.path _ h).mul (hg.path _ h)⟩

lemma add {f g} (hf : Film s f) (hg : Film s g) : Film s (fun z x => f z x + g z x) :=
  ⟨fun _ h => (hf.lifts _ h).add (hg.lifts _ h), fun _ h => (hf.path _ h).add (hg.path _ h)⟩

lemma int {μ : MeasureZ B} [μ.Finite] {f : K → A → B → K}
    (hf : Film (s ×ˢ μ.set) (fun z p => f z p.1 p.2)) :
    Film s (fun z x => integralZ μ (f z x)) where
  lifts _ h := .integralZ_finite (hf.lifts _ h)
  path x hx := arc_integralZ_finite (fun y hy => hf.path (x, y) ⟨hx, hy⟩)
    (fun _ h => (hf.lifts _ h).comp (.pair (.const x) .id) (fun _ hy => ⟨hx, hy⟩))

lemma arc {μ : MeasureZ B} [μ.Finite] {f} (hf : Film μ.set f) : Arc (fun z => integralZ μ (f z)) :=
  arc_integralZ_finite hf.path hf.lifts

end Film

lemma bulk_arc {a b} {f : K → TField K}
    (h : Film (Set.univ ×ˢ shell a b) (fun z p => f z p.1 p.2)) (ha : 0 ≤ a) (hb : a ≤ b) :
    Arc (fun z => bulk a b (f z)) := by
  have mem {r} (hr : r ∈ (boxZ a b).set) := shell_tx ha
    (show r ∈ Set.Icc a b by rwa [boxZ_set_k, Set.uIcc_of_le hb] at hr)
  unfold bulk skin wholeW
  apply Film.arc
  apply Film.mul ⟨fun _ _ => LiftsOn.id.pow 2, fun _ _ => .const _⟩
  apply Film.int; apply Film.int; apply Film.int
  exact ⟨fun _ hz => (h.lifts _ hz).comp
    (.pair LiftsOn.id.fst.fst.snd
      (lifts_tx LiftsOn.id.fst.snd (LiftsOn.id.fst.fst.fst.smul LiftsOn.id.snd.ksph_val)))
    (fun _ hp => ⟨trivial, mem hp.1.1.1 _ _⟩),
    fun _ hp => h.path (_, _) ⟨trivial, mem hp.1.1.1 _ _⟩⟩

variable (h₀ : 0 < m) (hm : 2*m < 1)

include h₀ hm in
lemma arc_weigh {f g : K → Burden} (hf : PathB m f) (hg : PathB m g)
    (nf : ∀ z ∈ delta, NeatB m (f z)) (ng : ∀ z ∈ delta, NeatB m (g z)) :
    Arc (fun z => weigh m (f z) (g z)) := by
  have ha := bounds h₀ hm
  unfold weigh
  refine .add (bulk_arc ?_ ha.1 ha.2.2.le) ((Arc.const _).mul ?_)
  · constructor
    · exact fun _ hz => ee_lifts (nf _ hz).smooth.smooth.liftsOn (ng _ hz).smooth.smooth.liftsOn
    · rintro ⟨θ, x⟩ hx
      unfold EE.pair
      apply Arc.sum; intro i _
      apply Arc.sum; intro j _
      exact (hf.bulk θ x hx.2 i j).mul (hg.bulk θ x hx.2 i j)
  · unfold pair
    let n := KSph.toSph (0 : KV 3)
    have hf' z hz := (nf z hz).screen.smooth.liftsOn
    have hg' z hz := (ng z hz).screen.smooth.liftsOn
    have hf2 z hz := (hf' z hz).comp (U := (boxZ 0 (K.pi/m)).set)
      (.pair .id (.const n)) (fun _ _ => trivial)
    have hg2 z hz := (hg' z hz).comp (U := (boxZ 0 (K.pi/m)).set)
      (.pair .id (.const n)) (fun _ _ => trivial)
    refine Film.arc (Film.add (Film.add (Film.int (Film.mul ?_ ?_)) (Film.mul ?_ ?_)) (Film.mul ?_ ?_))
    · exact ⟨fun _ hz => (hf' _ hz).fst.mono (Set.subset_univ _), fun p _ => (hf.screen p).fst⟩
    · exact ⟨fun _ hz => (hg' _ hz).fst.mono (Set.subset_univ _), fun p _ => (hg.screen p).fst⟩
    · exact ⟨fun _ hz => (hf2 _ hz).snd.fst, fun t _ => (hf.screen (t, n)).snd.fst⟩
    · exact ⟨fun _ hz => (hg2 _ hz).snd.fst, fun t _ => (hg.screen (t, n)).snd.fst⟩
    · exact ⟨fun _ hz => (hf2 _ hz).snd.snd, fun t _ => (hf.screen (t, n)).snd.snd⟩
    · exact ⟨fun _ hz => (hg2 _ hz).snd.snd, fun t _ => (hg.screen (t, n)).snd.snd⟩

lemma bulk_translate {a b} (ha : 0 ≤ a) (hb : a ≤ b) {f g}
    (hl : LiftsOn (Function.uncurry f) (Set.univ ×ˢ shell a b))
    (hp : ∀ x ∈ shell a b, Phase.Per (fun θ => f θ x)) (φ)
    (e : ∀ θ x, x ∈ shell a b → g θ x = f (θ+φ) x) :
    bulk a b g = bulk a b f := by
  rw [bulk_congr ha hb (g := fun θ => f (θ+φ)) (fun θ x hx => e θ x hx)]
  apply integralZ_congr
  intro r hr
  rw [boxZ_set_k, Set.uIcc_of_le hb] at hr
  let k := fun θ => ∫ᶻ t in 0..2*K.pi, ∫ᶻ n : KS2, f θ (ktx t (r • n.val)) ∂kArea2
  refine congrArg (r^2 * ·) (Phase.haar_translate (f := k) ?_ ?_ φ)
  · unfold k Lifts
    apply LiftsOn.integralZ_finite
    unfold Function.uncurry
    apply LiftsOn.integralZ_finite
    exact hl.comp (.pair LiftsOn.id.fst.fst (lifts_tx LiftsOn.id.fst.snd
      ((LiftsOn.const _).smul LiftsOn.id.snd.ksph_val))) (fun _ _ => ⟨trivial, shell_tx ha hr _ _⟩)
  · intro θ α hα
    exact integralZ_congr (fun _ _ => integralZ_congr (fun n _ => hp _ (shell_tx ha hr _ n) θ α hα))

include h₀ hm in
lemma weigh_translate {F F' G G' : Burden} (φ : Phase) (hf : NeatB m F) (hg : NeatB m G)
    (ef : ∀ θ x, x ∈ fieldShell m → F'.1 θ x = F.1 (θ+φ) x) (ef' : F'.2 = F.2)
    (eg : ∀ θ x, x ∈ fieldShell m → G'.1 θ x = G.1 (θ+φ) x) (eg' : G'.2 = G.2) :
    weigh m F' G' = weigh m F G := by
  rw [weigh, weigh, ef', eg']
  have hv := bounds h₀ hm
  refine congrArg₂ (·+·) (bulk_translate hv.1 hv.2.2.le ?_ ?_ φ
    (fun _ _ hx => congrArg₂ EE.pair (ef _ _ hx) (eg _ _ hx))) rfl
  · exact ee_lifts hf.smooth.smooth.liftsOn hg.smooth.smooth.liftsOn
  · intro x hx θ α hα
    exact congrArg₂ EE.pair (hf.smooth.phase _ hx θ α hα) (hg.smooth.phase _ hx θ α hα)

/-! ## Linearity -/

include h₀ hm in
lemma weigh_congr {F F' G G'} (hf : SameB m F F') (hg : SameB m G G') :
    weigh m F G = weigh m F' G' := by
  have hv := bounds h₀ hm
  rw [weigh, weigh, hf.2, hg.2]
  exact congrArg₂ (·+·) (bulk_congr hv.1 hv.2.2.le
    (fun θ _ hx => congrArg₂ EE.pair (hf.1 θ _ hx) (hg.1 θ _ hx))) rfl

lemma weigh_comm (m F G) : weigh m F G = weigh m G F := by
  simp only [weigh, EE.pair_comm, pair_comm]

lemma weigh_add (m F G J) : weigh m (F+G) J = weigh m F J + weigh m G J := by
  simp only [weigh, bulk, skin, wholeW, Prod.fst_add, Prod.snd_add, Pi.add_apply, ee_add,
    pair_add, integralZ_add, mul_add]
  exact add_add_add_comm ..

lemma bulk_mul (a b) (f) (k) : bulk a b (fun θ x => k * f θ x) = k * bulk a b f := by
  unfold bulk skin wholeW
  rw [← integralZ_const_mul]
  exact integralZ_congr fun r _ => by
    beta_reduce
    simp only [integralZ_const_mul]
    rw [mul_left_comm]

lemma weigh_smul (m F G) (k : K) : weigh m (k • F) G = k * weigh m F G := by
  rw [weigh, weigh, mul_add]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ee_smul, pair_smul, bulk_mul,
    integralZ_const_mul]
  rw [mul_left_comm _ k]

lemma weigh_neg (m F G) : weigh m (-F) G = -weigh m F G := by
  simpa only [neg_one_smul, neg_one_mul] using weigh_smul m F G (-1)

lemma neat_zero (m) : NeatB m 0 where
  smooth := .zero
  symm _ _ _ := Matrix.isSymm_zero
  deck _ _ _ _ := rfl
  invt _ _ _ _ := by change 0 = _ * 0 * _; rw [Matrix.mul_zero, Matrix.zero_mul]
  neutral _ _ _ := rfl
  screen := ⟨.const 0, fun _ _ _ => rfl⟩
  evenK _ _ := rfl

lemma neat_add {F G} (hf : NeatB m F) (hg : NeatB m G) : NeatB m (F+G) where
  smooth := hf.smooth.add hg.smooth
  symm _ _ hx := (hf.symm _ _ hx).add (hg.symm _ _ hx)
  deck θ _ _ hx := congrArg₂ (·+·) (hf.deck θ _ _ hx) (hg.deck θ _ _ hx)
  invt θ _ _ hx := by
    simp only [Prod.fst_add, Pi.add_apply, hf.invt θ _ _ hx, hg.invt θ _ _ hx, mul_add, add_mul]
  neutral θ _ hx := congrArg₂ (·+·) (hf.neutral θ _ hx) (hg.neutral θ _ hx)
  screen := ⟨hf.screen.smooth.add hg.screen.smooth, fun t j hj =>
    congrArg₂ (·+·) (hf.screen.per t j hj) (hg.screen.per t j hj)⟩
  evenK t n := congrArg₂ (·+·) (hf.evenK t n) (hg.evenK t n)

lemma neat_smul {F} (hf : NeatB m F) (k : K) : NeatB m (k • F) where
  smooth := hf.smooth.smul k
  symm _ _ hx := (hf.symm _ _ hx).smul k
  deck θ _ _ hx := congrArg (k • ·) (hf.deck θ _ _ hx)
  invt θ _ _ hx := by
    simp only [Prod.smul_fst, Pi.smul_apply, hf.invt θ _ _ hx, Matrix.mul_smul, Matrix.smul_mul]
  neutral θ _ hx := congrArg (k • ·) (hf.neutral θ _ hx)
  screen := ⟨(SmoothZ.const k).smul hf.screen.smooth, fun t j hj =>
    congrArg (k • ·) (hf.screen.per t j hj)⟩
  evenK t n := congrArg (k • ·) (hf.evenK t n)

lemma neat_neg {F} (hf : NeatB m F) : NeatB m (-F) := by
  simpa only [neg_one_smul] using neat_smul hf (-1)

include h₀ hm in
lemma burden_ops : BurdenOps m where
  neat_zero := neat_zero m
  neat_add := neat_add
  neat_neg := neat_neg
  neat_sub hf hg := by rw [sub_eq_add_neg]; exact neat_add hf (neat_neg hg)
  neat_smul := neat_smul
  weigh_congr := weigh_congr h₀ hm
  weigh_comm := weigh_comm m
  weigh_zero F := by simpa only [zero_smul, zero_mul] using weigh_smul m 0 F 0
  weigh_add := weigh_add m
  weigh_sub _ _ _ := by rw [sub_eq_add_neg, weigh_add, weigh_neg, sub_eq_add_neg]
  weigh_neg := weigh_neg m
  weigh_smul := weigh_smul m
  weigh_translate := weigh_translate h₀ hm
  arc_weigh := arc_weigh h₀ hm

end Bridge

namespace Bridge

/-! ## Compatibility -/

open Ext.EE.Spot

variable [Cal.ZoomTheory] [ArcTheory]

lemma shell_cabin : shell 3 4 = cabin := Set.ext (fun _ => shell_iff)

section
variable {P : K} {c F G : Pair} (hc : Neat P c)

lemma cabin_hol (h : Neat P F) {y} (hy : y ∈ cabin) : HolAt F.1 y :=
  let ⟨_, e⟩ := h.bulk.smooth
  ⟨_, e.hol _ hy⟩

lemma cabin_nice (h : Neat P F) {y} (hy : y ∈ cabin) : Cal.niceM F.1 y :=
  Cal.niceM_zoom.mpr (cabin_hol h hy)

include hc

lemma compat_zero : Compat c 0 :=
  ⟨fun _ _ => (divDen_linear _).zero _, fun _ => congrFun (charges hc).time_zero _,
    fun _ => congrFun (charges hc).axis_zero _⟩

lemma compat_add (hf : Neat P F) (hg : Neat P G)
    (cf : Compat c F) (cg : Compat c G) : Compat c (F+G) where
  div _ hy := ((divDen_linear _).add (cabin_nice hf hy) (cabin_nice hg hy)).trans
    (by rw [cf.div _ hy, cg.div _ hy, add_zero])
  time _ := by rw [(charges hc).time_add hf hg, Pi.add_apply, cf.time, cg.time, add_zero]
  axis _ := by rw [(charges hc).axis_add hf hg, Pi.add_apply, cf.axis, cg.axis, add_zero]

lemma compat_smul (hf : Neat P F) (cf : Compat c F) (k : K) : Compat c (k • F) where
  div _ hy := ((divDen_linear _).smul k (cabin_nice hf hy)).trans
    (by rw [cf.div _ hy, smul_zero])
  time _ := by rw [(charges hc).time_smul hf, Pi.smul_apply, cf.time, smul_zero]
  axis _ := by rw [(charges hc).axis_smul hf, Pi.smul_apply, cf.axis, smul_zero]

lemma compat_congr (hf : Neat P F) (hg : Neat P G) (cf : Compat c F) (e : Same F G) :
    Compat c G where
  div y hy := by
    have he : F.1 =ᶠ[nhdsZ y] G.1 :=
      shell_germ (by norm_num) (by norm_num) (show y ∈ shell 3 4 by rwa [shell_cabin])
        (cabin_hol hf hy) (cabin_hol hg hy) (shell_cabin ▸ e.1)
    rw [← (divDen_linear _).congr (cabin_nice hf hy) he, cf.div _ hy]
  time _ := by rw [← (charges hc).time_congr (.refl _) e, cf.time]
  axis _ := by rw [← (charges hc).axis_congr (.refl _) e, cf.axis]

end

/-! ## Algebra of the matching condition -/

variable {m : K} {Q : KMat 3 3}

lemma inner_zero (m Q) : innerB m Q 0 = 0 := by
  refine Prod.ext (funext fun _ => ?_) rfl
  simp [innerB, innerF]

lemma inner_add (m Q F G) : innerB m Q (F+G) = innerB m Q F + innerB m Q G := by
  refine Prod.ext (funext fun _ => ?_) rfl
  simp [innerB, innerF, mul_add, add_mul, smul_add]

lemma inner_smul (m Q F) (k : K) : innerB m Q (k • F) = k • innerB m Q F := by
  refine Prod.ext (funext fun _ => ?_) rfl
  simp only [innerB, Prod.smul_fst, Pi.smul_apply, innerF, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_comm _ _ _

variable [IntegrationTheory] [GenericTheory] [TorusAPI.HaarTheory] [KAreaSym] [KAreaRender]
  [LinearTheory] [TorusAPI.SpaceTheory]

lemma div_congr {a b} (ha : 0 ≤ a) (hb : a < b) {f j : LabTen}
    (hf : SmoothT f (shell a b)) (hj : SmoothT j (shell a b))
    (e : ∀ θ x, x ∈ shell a b → f θ x = j θ x)
    (ν g θ) {x} (hx : x ∈ shell a b) : divB ν g f θ x = divB ν g j θ x := by
  have h := stamp_hol hf.smooth hx ν (θ - x 0 • ν)
  exact WAction.divB_congr (Cal.niceM_zoom.mpr h)
    (shell_germ ha hb hx h (stamp_hol hj.smooth hx ν _) (fun _ hy => e _ _ hy))

variable (H : Seating m Q) (hm : 2*m < 1)
variable {ν : Phase} {g : LabTen} {a : Dials} {F G : Burden}
include H hm

lemma aligned_zero (hg : NeatB m (g, a)) (ν) : Aligned ν m Q g a 0 where
  div _ _ hx := (divB_linear _ _ _ hx).zero
  compat := by rw [inner_zero]; exact compat_zero (dome_neat H hm hg).1

lemma aligned_add (hg : NeatB m (g, a)) (nf : NeatB m F) (ng : NeatB m G)
    (hf : Aligned ν m Q g a F) (hj : Aligned ν m Q g a G) :
    Aligned ν m Q g a (F+G) where
  div θ x hx := by
    rw [Prod.fst_add, (divB_linear ν g θ hx).add nf.smooth ng.smooth]
    rw [hf.div θ x hx, hj.div θ x hx, add_zero]
  compat := by
    rw [inner_add]
    exact compat_add (dome_neat H hm hg).1 (inward H hm nf).1
      (inward H hm ng).1 hf.compat hj.compat

lemma aligned_smul (hg : NeatB m (g, a)) (nf : NeatB m F)
    (hf : Aligned ν m Q g a F) (k : K) : Aligned ν m Q g a (k • F) where
  div θ x hx := by
    rw [Prod.smul_fst, (divB_linear ν g θ hx).smul nf.smooth]
    rw [hf.div θ x hx, smul_zero]
  compat := by
    rw [inner_smul]
    exact compat_smul (dome_neat H hm hg).1 (inward H hm nf).1 hf.compat k

lemma aligned_sub (hg : NeatB m (g, a)) (nf : NeatB m F) (ng : NeatB m G)
    (hf : Aligned ν m Q g a F) (hj : Aligned ν m Q g a G) :
    Aligned ν m Q g a (F-G) := by
  rw [sub_eq_add_neg]
  apply aligned_add H hm hg nf (neat_neg ng) hf
  simpa only [neg_one_smul] using aligned_smul H hm hg ng hj (-1)

lemma aligned_congr (hg : NeatB m (g, a)) (nf : NeatB m F) (ng : NeatB m G)
    (hf : Aligned ν m Q g a F) (e : SameB m F G) : Aligned ν m Q g a G where
  div _ _ hx := by
    have hv := bounds H.pos hm
    rw [← div_congr hv.1 hv.2.2 nf.smooth ng.smooth e.1 _ _ _ hx, hf.div _ _ hx]
  compat := compat_congr (dome_neat H hm hg).1 (inward H hm nf).1
    (inward H hm ng).1 hf.compat (inner_congr H hm e)

variable [EE.Theory] [WAction.Theory] [ADS.Collar.Theory]

lemma neat_calm (h : NeatB m F) (ν) {x} (hx : x ∈ cabinShell m) : Calm ν x F.1 :=
  let hv := bounds H.pos hm
  calm hv.1 hv.2.1 (h.smooth.mono (cabin_sub hm)).smooth h.neutral
    (fun _ hy => h.symm _ _ (cabin_sub hm hy)) ν x hx

lemma split_aligned (hg : NeatB m (g, a))
    (hd : ∀ x ∈ cabinShell m, (g 0 x).det ≠ 0)
    (nf : NeatB m F)
    (hc : Compat (dome m Q g a) (innerB m Q F))
    (ho : ∀ θ x, x ∈ shell (2*m) 1 → divB ν g F.1 θ x = 0) :
    Aligned ν m Q g a F := by
  refine ⟨fun θ x hx => ?_, hc⟩
  rcases le_total (krad (space x)) (2*m) with hi|he
  · have hx' : x ∈ cabinShell m := ⟨hx.1, hi⟩
    obtain ⟨y, rfl⟩ := show ∃ y, toLab m Q y = x from ⟨_, H.lab_cabin x⟩
    have hz := z_ne hm hx'
    have h := hc.div y ((H.lab_mem y).mp hx')
    simp only [dome, innerB] at h
    have hn := mul_ne_zero (div_ne_zero (pow_ne_zero 3 H.pos.ne') (by norm_num : (8 : K) ≠ 0)) hz
    rw [H.div_eq (g := g) (neat_calm H hm hg ν hx') (neat_calm H hm nf ν hx') hz (hd _ hx') θ,
      smul_eq_zero_iff_right hn] at h
    rw [← Matrix.one_mulVec (divB _ _ _ _ _), ← Matrix.mul_nonsing_inv _ H.unit, ← Matrix.mulVec_mulVec,
      h, Matrix.mulVec_zero]
  · exact ho _ _ ⟨he, hx.2⟩

lemma aligned_outer {f : Pair} {r} (hg : NeatB m (g, a))
    (hd : ∀ x ∈ cabinShell m, (g 0 x).det ≠ 0)
    (hf : Neat (K.pi/m) f) (he : EvenPair f) (hs : ShortF r f.1) (hr : r < 4)
    (hc : Compat (dome m Q g a) f) (ν) : Aligned ν m Q g a (outerB m Q f) := by
  have n := outward H hm hf he hs hr
  apply split_aligned H hm hg hd n
    (compat_congr (dome_neat H hm hg).1 hf (inward H hm n).1 hc (inner_outer H hm f).symm)
  intro θ x hx
  have hv := bounds H.pos hm
  have sub : shell (2*m) 1 ⊆ fieldShell m := fun _ hy => ⟨hv.2.1.le.trans hy.1, hy.2⟩
  rw [div_congr (hv.1.trans hv.2.1.le) hm (n.smooth.mono sub) .zero ?_ _ _ _ hx]
  · exact (divB_linear _ _ _ hx).zero
  · intro _ y hy
    apply outer_short H hs y (sub hy)
    exact le_trans (by linarith only [mul_lt_mul_of_pos_right hr H.pos]) (shell_iff.mp hy).1

lemma cabin_ops : CabinOps m Q where
  dome := dome_neat H hm
  inward := inward H hm
  outward := outward H hm
  inner_outer := inner_outer H hm
  outer_short := outer_short H
  inner_congr := inner_congr H hm
  outer_congr := outer_congr H
  dome_congr := dome_congr H hm
  aligned := aligned_outer H hm
  aligned_zero := aligned_zero H hm
  aligned_add := aligned_add H hm
  aligned_sub := aligned_sub H hm
  aligned_smul := aligned_smul H hm
  aligned_congr := aligned_congr H hm
  weigh_outer := weigh_outer H hm

end Bridge

theorem makeBridgeTheory [ArcTheory] [Cal.ZoomTheory] [IntegrationTheory]
    [GenericTheory] [TorusAPI.SpaceTheory] [TorusAPI.HaarTheory]
    [KBridgeTheory] [LinearTheory]
    [EE.Theory] [WAction.Theory] [ADS.Collar.Theory] : BridgeTheory where
  calm := Bridge.calm
  neutral_res := Calm.neutral_res
  neutral_linRes := Calm.neutral_lin
  transfer h := Seating.transfer h
  cabin_ops h hm := Bridge.cabin_ops h hm
  burden_ops := Bridge.burden_ops

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Kin.makeBridgeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
