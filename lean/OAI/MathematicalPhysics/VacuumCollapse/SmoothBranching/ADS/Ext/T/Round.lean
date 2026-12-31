module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorTStdLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Windings for the wave operators

Scale and lattice choices, including rounding of frequencies. We
use one limiting radial problem for **all four** centers. First
round the meridian winding to the integer lattice. This determines the
exact model k by the radius-one identity. We choose the physical
longitude carrier on the much finer longitude-frequency lattice,
including tiny distinct relative perturbations to guarantee rational
independence to sufficient accuracy (for the ring expansion).
No renormalization of the ring length will be needed: the physical
k can differ from the model k by this tiny error.

We also lift the power tuning family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open scoped Matrix

/-- Parameters of the limiting radial problem.
 The action and harmonic gap conditions are handled separately. -/
class Radii.Spec where
  q : Hand → ℝ
  a : Hand → ℝ
  q_pos (i : Hand) : 0 < q i
  a_pos (i : Hand) : 0 < a i
  sum : a 0 + a 1 = 1
  ne : a 0 ≠ a 1
  prod : 1/12 < a 0 * a 1

namespace Round
open scoped KArith

variable [Request] [Design] [Block]

def mzReal [Moment] : ℝ := (⌈h ^ (-3 / 2 : ℝ)⌉₊ : ℝ)

abbrev mzVal : ℝ := -(3/2) * hVal

/-- Same as `K.of T.mz` when using `R.Silo.Air`. -/
def mzZ : K := K.of mzReal

section
variable [Ridge]

-- Compare `T.offsetZ`, `T.loc` in `T.Soft.Size`; definitionally equal.

def offset (j : Center) := K.real (Ridge.offset j)
def center (j : Center) : KV 2 := vec2 (DZ * offset j) 0
def S (j : Center) (i : Hand) : K := K.real (Ridge.power 0 j i)
def goal : KV 2 → Center → Hand → K :=
  shadowZ (KV 2) (Center → Hand → K) Ridge.power

end

abbrev nVal : ℝ := ℓVal - (hVal + rVal)

def markVal (j : Center) : ℝ := (j.val + 1 : ℝ) * (s 310 : ℝ)

section
variable [Radii.Spec]
open Radii.Spec

/-- Meridian winding. -/
def wind (i : Hand) := (ℓZ * K.real (q i * √(a i))).floor

/-- Model Hartree parameter, shared between tori. -/
def kap (i : Hand) : K := wind i / K.real (√(a i))

variable [Ridge]

/-- Model fiber wavenumber in ring-scaled, boosted units. -/
def k (j : Center) (i : Hand) : K := kap i / K.real (√(Ridge.power 0 j i))

/-- Model physical fiber frequency. -/
def n (j : Center) (i : Hand) : K := k j i / (hZ * rZ)

/-- Actual azimuthal frequency. -/
def axial (j : Center) (i : Hand) : K :=
  (n j i * Atlas.phaseFactor * (1 + mon (markVal j)) / mzZ).floor * mzZ

end

/-! ## Size conventions -/

theorem ratio_shadows {a : K} {p d : ℝ} (hp : p < d) (r : ℝ)
    (ha : Price d (a - mon p * K.real r)) : Shadows (a / mon p) r := by
  have he : Price (d - p) (a / mon p - K.real r) := by
    convert ha.div (ExactPrice.mon p).low using 1
    rw [sub_div, mul_div_cancel_left₀ _ (mon_pos _).ne']
  simpa using ((he.high (sub_pos.mpr hp)).shadows.add (Shadows.real r))

theorem ratio_good {a : K} {p r : ℝ} (h : Shadows (a / mon p) r) (hr : 0 < r) :
    0 < a ∧ ExactPrice p a :=
  ⟨(div_pos_iff_of_pos_right (mon_pos _)).mp (h.pos hr),
   by simpa [div_mul_cancel₀ _ (mon_pos p).ne'] using
     (h.exactPrice hr.ne').mul (ExactPrice.mon p)⟩

theorem hVal_pos : 0 < hVal :=
  Nat.cast_pos.mpr (s_pos (by decide))

theorem mzVal_neg : mzVal < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) hVal_pos

theorem ℓVal_neg : ℓVal < 0 :=
  neg_lt_zero.mpr (Nat.cast_pos.mpr (s_pos (by decide)))

private theorem near_floor (x : K) : Price 0 (x.floor - x) := by
  apply Price.one.of_abs_le
  rw [abs_one, abs_le]
  constructor
  · karith [x.lt_floor_add_one]
  · karith [x.floor_le]

/-! ## Private pitch -/

private theorem pitch_reads : Reads (mon mzVal) (h ^ (-3 / 2 : ℝ)) := by
  apply (mon_reads mzVal).congr
  apply Filter.Eventually.of_forall
  intro
  rw [mzVal, mul_comm, neg_div', Real.rpow_mul d_pos.le]
  rfl

omit [Block] in
private theorem pitch_ceil [Moment] : mzReal ≤ h ^ (-3 / 2 : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (Real.rpow_nonneg h_pos.le _)).le

theorem mz_reads : Reads mzZ mzReal := by
  apply Moderate.reads
  apply (pitch_reads.add .one).moderate.of_bound
  apply Budget.Bound.of_abs_le
  apply Filter.Eventually.of_forall
  intro
  rw [abs_of_nonneg (by unfold mzReal; exact Nat.cast_nonneg _)]
  exact pitch_ceil.trans (le_abs_self _)

theorem mz_int : IntK mzZ :=
  ⟨fun [_] => ↑⌈h ^ (-3 / 2 : ℝ)⌉₊, mz_reads.congr (Filter.Eventually.of_forall
    fun _ => by unfold mzReal; rw [Int.cast_natCast])⟩

theorem mz_sh : Shadows (mzZ / mon mzVal) 1 := by
  have h := pitch_reads.le mz_reads (Filter.Eventually.of_forall fun _ => Nat.le_ceil _)
  have g := mz_reads.le (pitch_reads.add .one)
    (Filter.Eventually.of_forall fun _ => pitch_ceil)
  apply ratio_shadows mzVal_neg
  rw [map_one,mul_one]
  exact Price.one.of_le (sub_nonneg.mpr h) (by karith [g])

theorem mz_pos : 0 < mzZ := (ratio_good mz_sh zero_lt_one).1
theorem mz_exact : ExactPrice mzVal mzZ := (ratio_good mz_sh zero_lt_one).2

/-! ## Radius normalization of the common Hartree pair -/

section
variable [Radii.Spec]
open Radii.Spec
variable (i : Hand)

theorem wind_int : IntK (wind i) := IntK.floor _

theorem wind_error : Price 0 (wind i - ℓZ * K.real (q i * √(a i))) :=
  near_floor _

theorem wind_sh : Shadows (wind i / ℓZ) (q i * √(a i)) :=
  ratio_shadows ℓVal_neg _ (wind_error i)

private theorem wind_good : 0 < wind i ∧ ExactPrice ℓVal (wind i) :=
  ratio_good (wind_sh i) (mul_pos (q_pos i) (Real.sqrt_pos.mpr (a_pos i)))

theorem wind_pos : 0 < wind i := (wind_good i).1
theorem wind_exact : ExactPrice ℓVal (wind i) := (wind_good i).2

private theorem sqrt_a_pos : 0 < K.real (√(a i)) :=
  (Shadows.real _).pos (Real.sqrt_pos.mpr (a_pos i))

theorem kap_error : Price 0 (kap i - ℓZ * K.real (q i)) := by
  have p := (Shadows.real _).low (Real.sqrt_pos.mpr (a_pos i)).ne'
  have h := (wind_error i).div p
  rwa [sub_zero, sub_div, map_mul, ← mul_assoc,
    mul_div_cancel_right₀ _ (sqrt_a_pos i).ne'] at h

theorem kap_sh : Shadows (kap i / ℓZ) (q i) :=
  ratio_shadows ℓVal_neg _ (kap_error i)

theorem kap_pos : 0 < kap i := (ratio_good (kap_sh i) (q_pos i)).1
theorem kap_exact : ExactPrice ℓVal (kap i) :=
  (ratio_good (kap_sh i) (q_pos i)).2

theorem radius_square : (wind i / kap i) ^ 2 = K.real (a i) := by
  rw [kap, div_div_cancel₀ (wind_pos i).ne', ← map_pow, Real.sq_sqrt (a_pos i).le]

end

section
variable [Ridge]
open Ridge

theorem S_sh (j : Center) (i : Hand) : Shadows (S j i) (power 0 j i) := .real _

variable [Ridge.Valid]

theorem S_pos (j : Center) (i : Hand) : 0 < S j i :=
  (S_sh j i).pos (Valid.power_pos j i)

variable [Radii.Spec]
open Radii.Spec
variable (j : Center) (i : Hand)

omit [Request] [Design] [Block] [Radii.Spec] in
private theorem root_pos : 0 < √(power 0 j i) :=
  Real.sqrt_pos.mpr (Valid.power_pos j i)

theorem k_sh : Shadows (k j i / ℓZ) (q i / √(power 0 j i)) := by
  rw [k, div_right_comm]
  exact (kap_sh i).div (.real _) (root_pos ..).ne'

omit [Request] [Design] [Block] in
private theorem scale_pos : 0 < q i / √(power 0 j i) :=
  div_pos (q_pos i) (root_pos ..)

theorem k_pos : 0 < k j i := (ratio_good (k_sh j i) (scale_pos ..)).1
theorem k_exact : ExactPrice ℓVal (k j i) := (ratio_good (k_sh j i) (scale_pos ..)).2

theorem k_sq : k j i ^ 2 * S j i = kap i ^ 2 := by
  rw [k, div_pow, ← map_pow, Real.sq_sqrt (Valid.power_pos j i).le]
  exact div_mul_cancel₀ _ (S_pos j i).ne'

theorem n_sh : Shadows (n j i / mon nVal) (q i / √(power 0 j i)) := by
  rw [n,nVal,mon_sub,mon_add,
    div_div_div_cancel_right₀ (mul_ne_zero (mon_pos _).ne' (mon_pos _).ne')]
  exact k_sh ..

theorem n_pos : 0 < n j i := (ratio_good (n_sh j i) (scale_pos ..)).1
theorem n_exact : ExactPrice nVal (n j i) := (ratio_good (n_sh j i) (scale_pos ..)).2

end

/-! ## Longitude lattice -/

private abbrev limitFactor : ℝ := (√(3/2) * (√3/9 - -√3/9))⁻¹

omit [Request] [Design] [Block] in
private theorem limitFactor_pos : 0 < limitFactor :=
  inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (by karith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]))

private theorem factor_exact : ExactPrice 0 Atlas.phaseFactor :=
  Atlas.phaseFactor_sh.exactPrice limitFactor_pos.ne'

private theorem factor_pos : 0 < Atlas.phaseFactor :=
  Atlas.phaseFactor_sh.pos limitFactor_pos

private theorem gap_pos : (0:ℝ) < s 310 :=
  Nat.cast_pos.mpr (s_pos (by decide))

private theorem mark_min (j : Center) : (s 310:ℝ) ≤ markVal j := by
  unfold markVal
  simpa using mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (Nat.cast_nonneg (α := ℝ) j.val) (a := 1)) gap_pos.le

theorem four_step {p q : ℚ} (hp : Slot.Valid p) (hq : Slot.Valid q) (hpq : p < q) :
    (4:ℝ) * s p < s q := by
  norm_cast
  refine lt_of_lt_of_le ?_ (s_step hp hq hpq)
  generalize (s p) = x
  rcases lt_or_ge x 4 with h | h
  · have aux {y k : ℕ} (hk : 4 ≤ k) (hy : 2 ^ k < y) : 4*x < y :=
      lt_trans (show 4*x < 2^4 by omega)
        (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hk) hy)
    exact aux (by decide) (Slot.base_step x)
  · calc
      4 * x ≤ x ^ 2 := by simpa [sq] using Nat.mul_le_mul_right x h
      _ ≤ x ^ (x + 2^4096) := Nat.pow_le_pow_right (by omega)
        (le_add_right (by omega))
      _ < _ := Slot.pow_step x

private theorem mark_max (j : Center) : markVal j < (s 320:ℝ) :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right
      (show (j.val:ℝ)+1 ≤ 4 by exact_mod_cast j.isLt)
      gap_pos.le)
    (four_step (by decide) (by decide) (by decide))

private theorem mz_gap : nVal + (s 320:ℝ) < mzVal := by
  have h : (4:ℝ) * s 320 < hVal := four_step (by decide) (by decide) (by decide)
  unfold nVal mzVal rVal DVal
  karith [h, ℓVal_neg, εVal_pos, hVal_pos]

section
variable [Radii.Spec] [Ridge]
open Radii.Spec Ridge
variable (j : Center) (i : Hand)

theorem axial_int : IntK (axial j i) :=
  (IntK.floor _).mul mz_int

theorem axial_grid : IntK (axial j i / mzZ) := by
  rw [axial, mul_div_cancel_right₀ _ mz_pos.ne']
  exact IntK.floor _

private theorem axial_round : Price mzVal (axial j i -
    n j i * Atlas.phaseFactor * (1 + mon (markVal j))) := by
  unfold axial
  generalize n j i * Atlas.phaseFactor * (1 + mon (markVal j)) = x
  simpa [sub_mul, div_mul_cancel₀ _ mz_pos.ne'] using
    (near_floor (x/mzZ)).mul mz_exact.price

variable [Ridge.Valid]

/-- Axial carrier error meets any of the fixed epsilon orders used for
the paired equations and their harmonic inverses. -/
theorem axial_error :
    Price (nVal + s 310) (axial j i - n j i * Atlas.phaseFactor) := by
  have h := (n_exact j i).price.mul factor_exact.price
  rw [add_zero] at h
  have e : Price (nVal + s 310) (n j i * Atlas.phaseFactor * mon (markVal j)) :=
    h.mul ((Price.mon _).mono (mark_min j))
  have g : nVal + s 310 ≤ mzVal :=
    (add_le_add le_rfl ((mark_min j).trans (mark_max j).le)).trans mz_gap.le
  convert ((axial_round j i).mono g).add e using 1
  karith

theorem axial_sh : Shadows (axial j i / mon nVal)
    ((q i / √(power 0 j i)) * (√(3/2)*(√3/9 - -√3/9))⁻¹) := by
  have e := (axial_error j i).div (ExactPrice.mon nVal).low
  rw [add_sub_cancel_left, sub_div, mul_div_right_comm] at e
  simpa using ((e.high gap_pos).shadows.add ((n_sh j i).mul Atlas.phaseFactor_sh))

theorem axial_pos : 0 < axial j i :=
  (ratio_good (axial_sh j i) (mul_pos (scale_pos ..) limitFactor_pos)).1

theorem axial_exact : ExactPrice nVal (axial j i) :=
  (ratio_good (axial_sh j i) (mul_pos (scale_pos ..) limitFactor_pos)).2

end

/-- Distinct small perturbations force separation even if the radial
 parameters introduce exact dependencies. -/
private theorem mark_sum_low (c : Center → ℝ) (hc : ∃ j, c j ≠ 0) :
    Low (s 320) (∑ j, K.real (c j) * (1 + mon (markVal j))) := by
  let f (j : Center) := K.real (c j) * mon (markVal j)
  have fp (j) : Price (markVal j) (f j) := by
    simpa using (Price.real (c j)).mul (Price.mon (markVal j))
  rw [show (∑ j, K.real (c j) * (1 + mon (markVal j))) =
      K.real (∑ j, c j) + ∑ j, f j by
    simp only [mul_add,mul_one,map_sum,Finset.sum_add_distrib,f]]
  have pos (j) : 0 < markVal j := gap_pos.trans_le (mark_min j)
  by_cases e : (∑ j, c j) = 0
  swap
  · have h := (Shadows.real _).low e
    exact (h.add (High.sum (fun j _ => (fp j).high (pos j)))).mono (Nat.cast_nonneg _)
  rw [e,map_zero,zero_add]
  let s' := Finset.univ.filter fun j => c j ≠ 0
  have ne : s'.Nonempty := by simpa [s',Finset.Nonempty]
    using hc
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s' Fin.val ne
  have lo : Low (markVal j) (f j) := by
    simpa using ((Shadows.real (c j)).low (Finset.mem_filter.mp hj).2).mul
      (ExactPrice.mon (markVal j)).low
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ j)]
  refine (lo.add (High.sum ?_)).mono (mark_max j).le
  intro k hk
  by_cases z : c k = 0
  · rw [show f k = 0 by simp [f,z]]
    exact High.zero
  have lt : j.val < k.val := lt_of_le_of_ne
    (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩))
    (fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h.symm))
  exact (fp k).high (mul_lt_mul_of_pos_right
    (by gcongr) gap_pos)

open Ridge in
theorem axial_low [Radii.Spec] [Ridge] [Ridge.Valid] (i : Hand)
    (r : Center → ℝ) (hr : r ≠ 0) :
    Low (nVal + s 320) (∑ j, K.real (r j) * axial j i) := by
  let base : K := kap i / (hZ * rZ) * Atlas.phaseFactor
  let c (j) := r j / √(power 0 j i)
  have hc : ∃ j, c j ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
    exact ⟨j, div_ne_zero hj (root_pos ..).ne'⟩
  have b : Low nVal base := by
    simpa using ((kap_exact i).div ((ExactPrice.mon hVal).mul
      (ExactPrice.mon rVal))).low.mul factor_exact.low
  let f (j) := K.real (r j) * (axial j i -
    n j i * Atlas.phaseFactor * (1 + mon (markVal j)))
  have e : Price mzVal (∑ j, f j) :=
    .sum fun j _ => by simpa using (Price.real (r j)).mul (axial_round j i)
  convert (b.mul (mark_sum_low c hc)).add (e.high mz_gap) using 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [base,c,f,n,k]
  rw [map_div₀]
  karith

/-! ## Physical wavenumbers -/

section
variable [Radii.Spec] [Ridge]
open Radii.Spec Ridge

/-- Physical null frequency before time detuning. -/
def nAct (j : Center) (i : Hand) : K := axial j i / Atlas.phaseFactor

def kAct (j : Center) (i : Hand) : K := nAct j i * (hZ * rZ)

variable [Ridge.Valid] (j : Center) (i : Hand)

theorem nAct_pos : 0 < nAct j i := div_pos (axial_pos ..) factor_pos

theorem kAct_pos : 0 < kAct j i :=
  mul_pos (nAct_pos ..) (mul_pos (mon_pos _) (mon_pos _))

theorem nAct_error : Price (nVal + s 310) (nAct j i - n j i) := by
  simpa [nAct, sub_div, factor_pos.ne'] using
    (axial_error j i).div factor_exact.low

theorem kAct_error : Price (ℓVal + s 310) (kAct j i - k j i) := by
  have e : ℓVal + s 310 = nVal + s 310 + (hVal+rVal) := by unfold nVal; karith
  have p := Price.mon (hVal+rVal)
  rw [mon_add] at p
  rw [e]
  convert (nAct_error j i).mul p using 1
  rw [sub_mul, kAct, n, div_mul_cancel₀ _ (mul_ne_zero (mon_pos _).ne' (mon_pos _).ne')]

theorem nAct_sh : Shadows (nAct j i / mon nVal) (q i / √(power 0 j i)) := by
  have e := (nAct_error j i).div (ExactPrice.mon nVal).low
  rw [add_sub_cancel_left, sub_div] at e
  simpa using ((e.high gap_pos).shadows.add (n_sh j i))

theorem kAct_sh : Shadows (kAct j i / ℓZ) (q i / √(power 0 j i)) := by
  have e := (kAct_error j i).div (ExactPrice.mon ℓVal).low
  rw [add_sub_cancel_left, sub_div] at e
  simpa using ((e.high gap_pos).shadows.add (k_sh j i))

theorem nAct_exact : ExactPrice nVal (nAct j i) :=
  (ratio_good (nAct_sh j i) (scale_pos ..)).2

theorem kAct_exact : ExactPrice ℓVal (kAct j i) :=
  (ratio_good (kAct_sh j i) (scale_pos ..)).2

end

/-! ## The tuned powers -/

section
variable [Ridge] [Ridge.Valid]
open Ridge
variable {θ : KV 2}

theorem offset_injective : Function.Injective offset :=
  (RingHom.injective K.real).comp Valid.separated

variable [TransferTheory]

theorem goal_sh (h : Shadows θ 0) : Shadows (goal θ) (power 0) :=
  h.shadowZ_map Valid.regular.contDiffAt

private theorem goal_reads (h : Shadows θ 0) {u : Hy (Fin 2 → ℝ)} (e : Reads θ u) :
    Reads (goal θ) (power u) := h.reads_shadowZ Valid.regular.contDiffAt e

theorem goal_zero : goal 0 = S :=
  (goal_reads .zero .zero).uniq (fun _ _ => .real _)

theorem goal_hol : Hol goal (disc 0 0) :=
  Shadows.zero.hol_shadowZ_disc Valid.regular.contDiffAt

theorem goal_price [ArcTheory] {p : ℝ} (hp : 0 < p) (h : Price p θ) :
    Price p (goal θ - S) := by
  rw [← goal_zero]
  have t : θ ∈ disc 0 0 := by simpa [disc] using h.high hp
  simpa using goal_hol.price_sub_disc
    (fun _ u => (goal_sh (Shadows.zero.on_disc u)).price)
    t (show (0 : KV 2) ∈ disc 0 0 by simp)
    (show Price p (θ - 0) by simpa)

omit [TransferTheory] in
private theorem balance_reads {g : Center → Hand → K} {u : Hy (Center → Hand → ℝ)}
    (h : Reads g u) : Reads (balance offset g) (balance Ridge.offset u) := by
  have a (j : Center) (i : Hand) :
      Reads (incident offset g j i) (incident Ridge.offset u j i) := by
    unfold incident
    refine (Reads.real _).sub (Reads.sum ?_)
    intro k _
    by_cases q : j = k
    · subst k; simpa using (show Reads (0:K) 0 from .zero)
    · exact ((h.apply k).apply i).div ((Reads.real _).sub (.real _))
        (sub_ne_zero.mpr (offset_injective.ne q))
  exact fun j => (((h.apply j).apply 1).mul (a j 0)).add (((h.apply j).apply 0).mul (a j 1))

theorem balanced (h : Shadows θ 0) : balance offset (goal θ) = 0 :=
  let e := Reads.rep θ
  ((balance_reads (goal_reads h e)).congr
    ((e.shadows_iff.mp h).eventually Valid.balanced)).uniq .zero

end

/-! ## Prescribing small displacements of the balance -/

def displace (g : Center → Hand → ℝ) (u : Center → ℝ)
    (j : Center) (i : Hand) : ℝ := g j i + if i = 0 then 0 else u j

omit [Request] [Design] [Block] in
private theorem displace_balance (x : Center → ℝ) (g : Center → Hand → ℝ) (u : Center → ℝ) :
    balance x (displace g u) = balance x g + balanceMat x g *ᵥ u := by
  funext j
  simp [balance,incident,displace,add_div,Finset.sum_add_distrib,
    Matrix.mulVec,dotProduct,balanceMat,sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ k, g j 0 / (x j - x k) * u k) =
        g j 0 * ∑ k, u k / (x j - x k) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by karith)]
  karith

variable [Ridge]
open Ridge

def runReal (p : (Fin 2 → ℝ) × (Center → ℝ)) : Center → Hand → ℝ :=
  displace (power p.1) ((balanceMat Ridge.offset (power p.1))⁻¹ *ᵥ p.2)

def run (θ : KV 2) (b : Center → K) : Center → Hand → K :=
  shadowZ (KV 2 × (Center → K)) (Center → Hand → K) runReal (θ,b)

variable [Ridge.Valid]

section
open SmoothBranching.Extensions
open scoped Matrix.Norms.Elementwise _root_.ContDiff
omit [Request] [Design] [Block]

private theorem mat_cd :
    ContDiffAt ℝ ∞ (fun θ => balanceMat Ridge.offset (power θ)) 0 := by
  have pg (j : Center) : ContDiffAt ℝ ∞ (fun θ => power θ j 0) 0 :=
    contDiffAt_pi.mp (contDiffAt_pi.mp Valid.regular.contDiffAt j) 0
  rw [contDiffAt_matrix]
  intro j k
  simp only [balanceMat,Matrix.of_apply]
  refine ContDiffAt.sub ?_ ((pg j).div_const _)
  by_cases e : j = k
  · simp only [ite_eq_left e,incident]
    exact contDiffAt_const.sub (ContDiffAt.sum fun i _ => (pg i).div_const _)
  · simpa [e] using contDiffAt_const

private theorem runReal_cd : ContDiffAt ℝ ∞ runReal 0 := by
  rw [contDiffAt_pi]
  intro j
  rw [contDiffAt_pi]
  intro i
  dsimp only [runReal,displace]
  refine ((contDiffAt_pi.mp (contDiffAt_pi.mp Valid.regular.contDiffAt j) i).comp
    (f := Prod.fst) (0 : (Fin 2 → ℝ) × (Center → ℝ)) contDiffAt_fst).add ?_
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    exact contDiffAt_const
  · simp only [ite_eq_right h]
    exact contDiffAt_pi.mp (((mat_cd.matrix_inv Valid.transverse).comp
      (f := Prod.fst) (0 : (Fin 2 → ℝ) × (Center → ℝ)) contDiffAt_fst).matrix_mulVec contDiffAt_snd) j

private theorem runReal_balance :
    ∀ᶠ θ in nhds (0 : Fin 2 → ℝ), ∀ b : Center → ℝ,
      balance Ridge.offset (runReal (θ,b)) = b := by
  have e := mat_cd.matrix_det.continuousAt.eventually_ne Valid.transverse
  filter_upwards [e,Valid.balanced] with θ h g b
  rw [runReal,displace_balance,g,zero_add,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

end

variable [TransferTheory]
variable {θ : KV 2} {b : Center → K}

private theorem run_reads (h : Shadows θ 0) (g : Shadows b 0)
    {u : Hy (Fin 2 → ℝ)} {v : Hy (Center → ℝ)}
    (e : Reads θ u) (f : Reads b v) :
    Reads (run θ b) (runReal (u,v)) :=
  (h.pair g).reads_shadowZ runReal_cd (e.pair f)

theorem run_balance (h : Shadows θ 0) (g : Shadows b 0) :
    balance offset (run θ b) = b := by
  have e := Reads.rep θ
  have f := Reads.rep b
  refine ((balance_reads (run_reads h g e f)).congr ?_).uniq f
  exact ((e.shadows_iff.mp h).eventually runReal_balance).mono (fun _ w => w _)

theorem run_zero (h : Shadows θ 0) : run θ 0 = goal θ := by
  have e := Reads.rep θ
  refine ((run_reads h .zero e .zero).congr ?_).uniq (goal_reads h e)
  apply Filter.Eventually.of_forall
  intro
  funext j i
  simp [runReal,displace]

theorem run_prograde (h : Shadows θ 0) (g : Shadows b 0) (j : Center) :
    run θ b j 0 = goal θ j 0 := by
  have e := Reads.rep θ
  refine ((((run_reads h g e (.rep b)).apply j).apply 0).congr ?_).uniq
    (((goal_reads h e).apply j).apply 0)
  apply Filter.Eventually.of_forall
  intro
  simp [runReal,displace]

theorem run_hol : Hol (fun z : KV 2 × (Center → K) => run z.1 z.2) (disc 0 0) :=
  Shadows.zero.hol_shadowZ_disc runReal_cd

theorem run_lifts : LiftsOn (fun z : KV 2 × (Center → K) => run z.1 z.2) (disc 0 0) :=
  ModelsOn.lifts (g := runReal)
    (fun _ hz _ e => (Shadows.zero.on_disc hz).reads_shadowZ runReal_cd e)

theorem run_price [ArcTheory] {p : ℝ} (h : High 0 θ) (hp : 0 < p) (g : Price p b) :
    Price p (run θ b - goal θ) := by
  have m : (θ,b) ∈ disc 0 (0 : KV 2 × (Center → K)) := by
    simpa [disc] using h.pair (g.high hp)
  have m₀ : (θ,0) ∈ disc 0 (0 : KV 2 × (Center → K)) := by
    simpa [disc] using h.pair (High.zero (A := Center → K))
  have t : Price p ((θ,b) - (θ,0)) := by
    simpa [Prod.mk_sub_mk] using (Price.zero (A := KV 2)).pair g
  have e := run_hol.price_sub_disc
    (fun _ hz => ((Shadows.zero.on_disc hz).shadowZ_map runReal_cd).price) m m₀ t
  simpa [run_zero h.shadows] using e

end Round

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
