module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Perch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread

/-!
# Fan center geometry

The central rays sit on circular tori in their ruling planes. This file
measures distances and plane projections there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## Quarter-turn and orientation estimates

The real diameter of a ray under axial spin has two transverse spinor directions:
through a point w and through its quarter-turn. When w is near the axial torus
(up to errors of size o(relative)), these directions are a complex basis too.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin
open scoped FastAdd

variable [Zoom]

theorem spin_quarter (z : Sp) :
    asSpin (quarter z) = arr2 (-asSpin z 1) (asSpin z 0) := by
  ext j
  all_goals fin_cases j <;> simp [quarter, asSpin]

theorem quarter_spC (c) (z) : quarter (spC c z) = spC c (quarter z) := by
  apply asSpin_injective
  funext j
  fin_cases j <;> simp [spin_quarter]

theorem quarter_twice (z) : quarter (quarter z) = -z := by
  apply asSpin_injective
  funext j
  fin_cases j <;> simp [spin_quarter]

theorem quarter_skew (z w) : spIP (quarter z) w = -spIP z (quarter w) := by
  simp [spIP,dotProduct, Fin.sum_univ_two, spin_quarter]

theorem orth_quarter : KOrth quarter := by
  intro z w
  simp only [pairZ_spIP]
  rw [quarter_skew, quarter_twice]
  simp

theorem pair_quarter (z) : pairZ z (quarter z) = 0 := by
  have h := pairZ_comm (quarter z) z
  rw [pairZ_spIP, quarter_skew, KC.neg_re, ← pairZ_spIP] at h
  exact neg_eq_self.mp h

theorem spin_lon (t : K) :
    asSpin (lonSp t 0) = arr2 (K.cos (t/2) : KC) (K.sin (t/2)) := by
  norm_num [lonSp,asSpin]
  congr 1 <;> ext <;> simp

theorem spindle (t : K) (z : Sp) :
    spin (KS3.az t) z = K.cos (t/2) • z + K.sin (t/2) • quarter z := by
  have ha : qa (KS3.az t).1 = K.cos (t/2) := by ext <;> simp [qa, KS3.val_az]
  have hb : qb (KS3.az t).1 = K.sin (t/2) := by ext <;> simp [qb, KS3.val_az]
  apply asSpin_injective
  rw [spin_eq, asSpin_spMat, qmat_eq, ha, hb, asSpin_add, asSpin_smul, asSpin_smul, spin_quarter]
  funext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, KC.smul_def, mat2, add_comm]

/-- Quarter-turn points in complex antipodal direction, modulo subpower errors. -/
def Oriented (z : Sp) : Prop :=
  ∃ c, Price 0 c ∧ Price 0 (antip z - spC c (quarter z))

namespace Oriented

variable {z w : Sp}

theorem move (hz : Oriented z) (h : Price 0 (w-z)) : Oriented w := by
  obtain ⟨c,pc,r⟩ := hz
  refine ⟨c,pc, ?_⟩
  have f := kOrth_antip.free
  have g := (free_spC.left pc).comp orth_quarter.free
  refine ((show Price 0 (antip w-antip z) by rw [← f.sub]; exact f.price h).sub_trans r).sub_trans ?_
  simpa only [g.sub] using g.price h.sub_symm

theorem polar (r φ α : K) : Oriented (r • phase α (lonSp φ 0)) := by
  let z := lonSp φ 0
  have az : antip z = -quarter z := by
    apply asSpin_injective
    funext j
    fin_cases j <;> simp [antip, z, spin_lon, spin_quarter]
  let c := -KC.phase (-α - α)
  refine ⟨c, (Price.phase _).neg, ?_⟩
  rw [orth_quarter.free.smul, spC_smul, kOrth_antip.free.smul,
    phase_eq_spC, quarter_spC, antip_spC, az, ← mul_spC]
  unfold c
  rw [spC_neg, neg_mul, ← KC.phase_add, sub_add_cancel,
    neg_spC, KC.conj_phase, sub_self]
  exact Price.zero

variable {p q : ℝ}

theorem det (hz : Oriented z) (hw : Price q w)
    (h : Price q (spIP (quarter z) w)) : Price q (spdet z w) := by
  obtain ⟨c,pc,r⟩ := hz
  rw [spdet_eq]
  have d := free_spIP.price r hw
  rw [free_spIP.sub_left, spIP_spC_left] at d
  zprice [pc,h,d]

theorem basis (hz : Oriented z) (pz : ExactPrice p z)
    (hw : Price q w) (h : Price q (spIP z w)) (h' : Price q (spIP (quarter z) w)) :
    Price (q-p) w := by
  have r := (free_spC.price h pz.price).sub
    (free_spC.price (hz.det hw h') (kOrth_antip.free.price pz.price))
  rw [spdet_expansion] at r
  have e := low_erg.mpr pz.low
  rw [erg] at e
  zprice [r,e]

/-- If the same pairing is also small after axial spin, that angle is restricted. -/
theorem limits (hz : Oriented z) (pz : ExactPrice p z)
    (hw : Price q w) (h : Price q (spIP z w)) (t)
    (ht : Price q (spIP (spin (KS3.az t) z) w)) :
    Price (q-p) (K.sin (t/2) • w) := by
  rw [spindle, spIP_add_left, spIP_smul_left, spIP_smul_left] at ht
  refine hz.basis pz (by zprice [hw]) ?_ ?_
  · rw [spIP_smul_right]; zprice [h]
  · rw [spIP_smul_right]; zprice [h,ht]

end Oriented

variable {p : ℝ}

theorem orth_floor {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {e : A → A} (he : KOrth e) {z} (l : Low p z) : Low p (e z) := by
  rwa [← low_knorm_iff, he.knorm, low_knorm_iff]

theorem Oriented.azimuth {z} (hz : Oriented z) (pz : ExactPrice p z)
    (t) {c} (h : Price 0 (spin (KS3.az t) z - spC c z)) :
    Price (-p) (K.sin (t/2)) := by
  have e : spIP z (antip z) = 0 := by rw [← conj_spIP, spIP_antip_self, map_zero]
  have pa := kOrth_antip.free.price pz.price
  have d := free_spIP.price h pa
  rw [free_spIP.sub_left, spIP_spC_left, e, mul_zero, sub_zero, zero_add] at d
  zprice [hz.limits pz pa (by rw [e]; exact Price.zero) t d, orth_floor kOrth_antip pz.low]

theorem knorm_spC (c z) : knorm (spC c z) = c.abs * knorm z := by
  apply (sq_eq_sq₀ (knorm_nonneg _) (mul_nonneg c.abs_nonneg (knorm_nonneg _))).mp
  rw [mul_pow, knorm_sq, pairZ_spIP, spIP_spC_right, spIP_spC_left,
    ← mul_assoc, KC.mul_conj, KC.mul_re]
  simp
  rw [KC.sq_abs, knorm_sq, pairZ_spIP]

theorem phase_arc {z} (low : Low p z) {a b}
    (h : Price 0 (phase a z - phase b z)) : Price (-p) (K.sin (a-b)) := by
  rw [phase_eq_spC, phase_eq_spC, ← free_spC.sub_left,
    ← price_knorm_iff, knorm_spC] at h
  have e : Price (-p) (KC.phase a - KC.phase b) := by zprice [h, low_knorm_iff.mpr low]
  replace e := e.mul (Price.phase (-b))
  rw [sub_mul, ← KC.phase_add, ← KC.phase_add, add_neg_cancel, KC.phase_zero] at e
  simpa [sub_eq_add_neg] using e.im

/-- Axial spin by φ followed by scalar phase α. -/
def yaw (φ α : K) (z : Sp) : Sp := phase α (spin (KS3.az φ) z)

theorem orth_yaw (φ α : K) : KOrth (yaw φ α) :=
  (kOrth_phase _).comp (kOrth_spin _)

theorem yaw_zero (z) : yaw 0 0 z = z := by
  simp [yaw, KS3.az_zero]

theorem yaw_add (φ α ψ β z) :
    yaw (φ+ψ) (α+β) z = yaw φ α (yaw ψ β z) := by
  simp only [yaw, phase_add, KS3.az_add, spin_phase, spin_mul]

theorem yaw_erase (φ α z) :
    yaw (-φ) (-α) (yaw φ α z) = z := by
  rw [← yaw_add, neg_add_cancel, neg_add_cancel, yaw_zero]

theorem Oriented.yaw_arc {z} (hz : Oriented z) (pz : ExactPrice p z)
    {φ α ψ β} (h : Price 0 (yaw φ α z - yaw ψ β z)) :
    Price (-p) (K.sin ((φ-ψ)/2)) := by
  replace h := (orth_yaw (-ψ) (-α)).free.price h
  rw [(orth_yaw _ _).free.sub, ← yaw_add, ← yaw_add, neg_add_cancel,
    neg_add_cancel, add_comm (-ψ), ← sub_eq_add_neg φ] at h
  unfold yaw at h
  rw [phase_zero, KS3.az_zero, spin_one, phase_eq_spC] at h
  exact hz.azimuth pz _ h

variable {D R : Type} [Reps D R] {s : Set D} {φ α : D → K} {z : D → Sp}

theorem lifts_azimuth (hφ : LiftsOn φ s) (hz : LiftsOn z s) :
    LiftsOn (fun t => spin (KS3.az (φ t)) (z t)) s := by
  simp only [spindle, div_eq_mul_inv]
  have h := hφ.mul (.const 2⁻¹)
  exact (h.cos.smul hz).add (h.sin.smul (orth_quarter.free.lifts hz))

theorem lifts_yaw (hφ : LiftsOn φ s) (hα : LiftsOn α s) (hz : LiftsOn z s) :
    LiftsOn (fun t => yaw (φ t) (α t) (z t)) s :=
  free_spC.lifts hα.phase (lifts_azimuth hφ hz)

end

/-!
## Central rays
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

theorem p_bounds : 0.999 < p⋆ ∧ p⋆ < 1 := by
  unfold a₀
  constructor <;> price []

variable {s t : ℝ} {i j : Side} {z w : Sp} {Z W : Zond}

theorem tau_price (i) : Price 0 (line i).τ := by
  change Price 0 (pose.T _)
  have d := haze_price.price.of_abs_le
    ((PrimeLaws.valid.time i.1).trans (le_abs_self _))
  zprice [d]

theorem free_plane (i) : FreeLin (plane i) where
  add x y := by
    simp only [plane, orth_quarter.free.add, smul_add]
    exact add_add_add_comm ..
  smul t x := by
    simp only [plane, orth_quarter.free.smul, smul_add]
    rw [smul_comm _ t, smul_comm (_/_) t]
  price h := by
    unfold plane
    zprice [h,orth_quarter.free.price h,tau_price i,beta_price i]

theorem free_defect (i) : FreeLin (defect i) where
  add x y := by
    simp only [defect,Prod.fst_add,Prod.snd_add,(free_plane _).add]
    exact add_sub_add_comm ..
  smul t x := by simp [defect, (free_plane _).smul, smul_sub]
  price h := h.snd.sub ((free_plane i).price h.fst)

/-- Opposite-impact partner. -/
def mate (i : Side) : Side := (i.1,!i.2)

theorem mate_ne (i) : mate i ≠ i := by rcases i with ⟨j,_|_⟩ <;> simp [mate]

theorem mate_beta (i) : beta (mate i) = -beta i := by
  rcases i with ⟨j,_|_⟩ <;> simp [mate,beta]

theorem spIP_plane (i z w) :
    spIP (plane (mate i) z) w = spIP z (plane i w) := by
  have e : (line (mate i)).τ = (line i).τ := rfl
  simp only [plane, e, mate_beta, spIP_add_left, spIP_add_right, spIP_smul_left,
    spIP_smul_right, quarter_skew, neg_div, KC.ofK_neg, neg_mul_neg]

theorem plane_spC (i b z) : plane i (spC b z) = spC b (plane i z) := by
  simp only [plane, quarter_spC, spC_add, spC_smul]

theorem lon_base (φ : K) :
    lonSp φ 0 = spin (KS3.az φ) (lonSp 0 0) := by
  apply asSpin_injective
  rw [spindle,asSpin_add,asSpin_smul,asSpin_smul,spin_quarter,spin_lon,spin_lon]
  funext j
  fin_cases j <;> simp [KC.smul_def]

theorem norm_lon (φ α : K) :
    knorm (phase α (lonSp φ 0)) = 1 := by
  rw [lon_base, (kOrth_phase _).knorm, (kOrth_spin _).knorm]
  apply (sq_eq_sq₀ (knorm_nonneg _) zero_le_one).mp
  rw [knorm_sq,pairZ_spIP]
  simp [spIP, spin_lon, dotProduct, Fin.sum_univ_two]

theorem norm_locus (i k φ α) :
    knorm (locus i k φ α) = 2 * K.sqrt ((row i k).F 0) := by
  rw [locus,knorm_smulK,norm_lon,mul_one,abs_of_nonneg]
  exact mul_nonneg zero_le_two (K.sqrt_nonneg _)

theorem locus_yaw (i k φ α) :
    locus i k φ α = yaw φ α (locus i k 0 0) := by
  rw [locus,locus,(orth_yaw _ _).free.smul,phase_zero,lon_base φ,yaw]

theorem F_zero (i) : (row i 0).F 0 = f i / plank := by
  change (Pose.omega i + 0) / beta i = _
  rw [add_zero,← f_eq, mul_div_cancel_left₀ _ (beta_price i).ne_zero]
  rfl

theorem center_pos (i) : 0 < (row i 0).F 0 :=
  F_zero i ▸ div_pos (f_pos i) plank_pos

theorem center_price (i) : ExactPrice (-2*p⋆) ((row i 0).F 0) := by
  rw [F_zero]
  zprice [f_price i, plank_price]

theorem root_price (i) : ExactPrice (-p⋆) (K.sqrt ((row i 0).F 0)) := by
  have h := center_price i
  rw [← K.sq_sqrt (center_pos i).le] at h
  zprice [h]

theorem locus_price (i φ α) : ExactPrice (-p⋆) (locus i 0 φ α) := by
  have h : ExactPrice (-p⋆) (knorm (locus i 0 φ α)) := by
    rw [norm_locus]; zprice [root_price i]
  exact ⟨price_knorm_iff.mp h.price, low_knorm_iff.mp h.low⟩

theorem locus_sq (i φ α) :
    plank * ((knorm (locus i 0 φ α))^2 / 4) = f i := by
  rw [norm_locus,mul_pow,K.sq_sqrt (center_pos i).le,F_zero]
  field_simp [plank_pos.ne']
  ring

variable {k : K}

theorem F_price (i) (hk : GoodK k) :
    Price (-1.93) ((row i k).F 0 - (row i 0).F 0) := by
  change Price _ ((Pose.omega i + k) / _ - (Pose.omega i + 0)/ _)
  rw [← sub_div, add_zero, add_sub_cancel_left]
  zprice [hk.price, beta_price i]

theorem F_pos (i) (hk : GoodK k) : 0 < (row i k).F 0 := by
  zprice +sign [F_price i hk,center_price i,center_pos i,p_bounds.1]

theorem locus_sub (i) (hk : GoodK k) (φ α) :
    Price (-0.95) (locus i k φ α - locus i 0 φ α) := by
  have h := F_price i hk
  rw [← K.sq_sqrt (F_pos i hk).le,← K.sq_sqrt (center_pos i).le, sq_sub_sq] at h
  have l : Low (-p⋆) (K.sqrt ((row i k).F 0) + K.sqrt ((row i 0).F 0)) := by
    zprice +sign [K.sqrt_nonneg ((row i k).F 0),K.sqrt_nonneg ((row i 0).F 0),root_price i]
  rw [locus,locus,← sub_smul,← mul_sub,← price_knorm_iff,knorm_smulK,norm_lon]
  zprice [h,l,p_bounds.1]

/-- Near the ground ray torus in position. -/
structure Dwell (s : ℝ) (i : Side) (z : Sp) : Prop where
  lower : 0 ≤ s
  upper : s ≤ 0.95
  near : ∃ φ α, Price (-s) (z - locus i 0 φ α)

/-- Near the ground ray torus in phase space. -/
structure Nest (s : ℝ) (i : Side) (Z : Zond) : Prop extends Dwell s i Z.1 where
  offset : Price (-s) (defect i Z)

theorem Dwell.move (hz : Dwell s i z) (h : Price (-s) (w-z)) : Dwell s i w :=
  let ⟨φ,α,d⟩ := hz.near
  ⟨hz.lower,hz.upper,φ,α,h.sub_trans d⟩

theorem Dwell.cost (hz : Dwell s i z) : ExactPrice (-p⋆) z := by
  obtain ⟨φ,α,d⟩ := hz.near
  zprice [d,locus_price i φ α,hz.upper,p_bounds.1]

theorem Dwell.weaken (hz : Dwell s i z) (le : s ≤ t) (hi : t ≤ 0.95) : Dwell t i z :=
  let ⟨φ,α,d⟩ := hz.near
  ⟨hz.lower.trans le,hi,φ,α,d.mono (neg_le_neg le)⟩

theorem Dwell.oriented (hz : Dwell 0 i z) : Oriented z :=
  let ⟨_,_,d⟩ := hz.near
  (Oriented.polar ..).move (neg_zero (G := ℝ) ▸ d)

theorem Nest.weaken (hz : Nest s i Z) (le : s ≤ t) (hi : t ≤ 0.95) : Nest t i Z :=
  ⟨hz.toDwell.weaken le hi, hz.offset.mono (neg_le_neg le)⟩

theorem Nest.move (hz : Nest s i Z) (h : Price (-s) (W-Z)) : Nest s i W := by
  have d := (free_defect i).price h
  rw [(free_defect i).sub] at d
  exact ⟨hz.toDwell.move h.fst, by zprice [d,hz.offset]⟩

theorem Nest.price (hz : Nest s i Z) : Price (-p⋆) Z := by
  have a := hz.cost
  have b := (free_plane i).price a.price
  have d := hz.offset
  unfold defect at d
  exact ⟨a.price, by zprice [b,d,hz.upper,p_bounds.1]⟩

theorem price_knorm_diff
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {u v : A} (h : Price s (u-v)) : Price s (knorm u - knorm v) := by
  have aux (x y : A) : knorm x - knorm y ≤ knorm (x-y) := by
    simpa only [sub_add_cancel] using (sub_le_iff_le_add.mpr (knorm_add_le (x-y) y))
  apply (price_knorm_iff.mpr h).of_abs_le
  rw [abs_of_nonneg (knorm_nonneg _), abs_sub_le_iff]
  refine ⟨aux u v,?_⟩
  simpa only [← neg_sub u v,knorm_neg] using aux v u

theorem Dwell.energy (hz : Dwell s i z) : Price (p⋆-s) (plank * erg z - f i) := by
  obtain ⟨φ,α,d⟩ := hz.near
  have e : erg z = (knorm z)^2 / 4 := by rw [knorm_sq,pairZ_spIP,spIP_re]; rfl
  rw [e,← locus_sq i φ α,← mul_sub, ← sub_div, sq_sub_sq]
  zprice [price_knorm_diff d, price_knorm_iff.mpr hz.cost.price,
    price_knorm_iff.mpr (locus_price i φ α).price, plank_price]

theorem Dwell.sep (hz : Dwell s i z) (hj : Dwell t j z) : i = j := by
  by_contra n
  have d : Price 0.04 (f i - f j) := (hz.energy.sub_symm.mono (by
    linarith [hz.upper,p_bounds.1])).sub_trans (hj.energy.mono (by linarith [hj.upper,p_bounds.1]))
  zprice [d,f_apart n]

/-! ## Plane projections -/

theorem plane_apart (i j z) :
    (knorm (plane i z - plane j z))^2 = pose.apart i j * ((knorm z)^2 / 4) := by
  rw [plane,plane,add_sub_add_comm,← sub_smul,← sub_smul,
    ← sub_div,← sub_div,knorm_sq, knorm_sq]
  simp only [pairZ_add_left,pairZ_add_right,pairZ_smul_left,pairZ_smul_right]
  rw [pairZ_comm (quarter z) z,pair_quarter,orth_quarter z z]
  simp only [line,Pose.apart]
  ring

theorem price_plane_apart (ne : i ≠ j) (hz : Price t (plane i z - plane j z)) : Price t z := by
  have h := (price_knorm_iff.mpr hz).pow 2
  rw [plane_apart] at h
  rw [← price_knorm_iff]
  zprice [h,apart PrimeLaws.valid ne]

theorem price_defects (ne : i ≠ j) (hi : Price t (defect i Z)) (hj : Price t (defect j Z)) :
    Price t Z := by
  unfold defect at hi hj
  have h := price_plane_apart ne (hi.sub_symm.sub_trans hj)
  exact ⟨h, by zprice [hi,(free_plane i).price h]⟩

/-- Plane-gap for a point of side i measured from plane j. -/
def gap (i j : Side) : K := K.sqrt (pose.apart i j * f i)

theorem gap_sq (i j) : (gap i j)^2 = pose.apart i j * f i :=
  K.sq_sqrt (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (f_pos i).le)

theorem gap_cost (ne : i ≠ j) : ExactPrice 0 (gap i j) := by
  have h := (apart PrimeLaws.valid ne).mul (f_price i)
  rw [← gap_sq] at h
  zprice [h]

theorem gap_self (i) : gap i i = 0 := by simp [gap,Pose.apart]

theorem gap_price (i j) : Price 0 (gap i j) := by
  by_cases n : i = j
  · rw [n,gap_self]; exact Price.zero
  exact (gap_cost n).price

/-- Normalized projection. -/
def radius (i : Side) (Z : Zond) := plume * knorm (defect i Z)

theorem radius_near (i : Side) (h : Price t (defect i Z - defect i W)) :
    Price (p⋆+t) (radius i Z - radius i W) := by
  rw [radius,radius,← mul_sub]
  exact plume_price.price.mul (price_knorm_diff h)

theorem gap_exact (i j φ α) :
    let z := locus i 0 φ α
    radius j (z, plane i z) = gap i j := by
  dsimp [radius,defect]
  apply (sq_eq_sq₀ (mul_nonneg plume_pos.le (knorm_nonneg _)) (show 0 ≤ gap i j from K.sqrt_nonneg _)).mp
  rw [gap_sq,mul_pow,plane_apart, mul_left_comm, ← locus_sq i φ α]
  rfl

theorem Nest.project (hz : Nest s i Z) (j) : Price (p⋆-s) (radius j Z - gap i j) := by
  obtain ⟨φ,α,d⟩ := hz.near
  rw [← gap_exact i j φ α, sub_eq_add_neg p⋆]
  apply radius_near
  rw [← (free_defect _).sub]
  have p := (free_plane i).price d
  rw [(free_plane i).sub] at p
  exact (free_defect _).price ⟨d,hz.offset.sub_trans p⟩

theorem Nest.cross (hz : Nest s i Z) (ne : i ≠ j) : Low (-p⋆) (defect j Z) := by
  have h : Low 0 (radius j Z) := by zprice [hz.project j,gap_cost ne,p_bounds.1,hz.upper]
  unfold radius at h
  rw [← low_knorm_iff]
  zprice [h,plume_price]

/-! ## Bracket mismatch -/

theorem paired_twX (Z W j) :
    spIP (defect (mate j) Z) W.1 = spIP Z.1 (defect j W) - 2 * twX Z W := by
  rw [defect,defect,free_spIP.sub_left,free_spIP.sub_right,spIP_plane,twX]
  unfold spIP
  ring

theorem Nest.paired (hw : Nest 0 j W) (hz : Price (-p⋆) Z)
    (ht : p⋆ ≤ t) (hb : Price (-t) (twX Z W)) :
    Price (-t) (spIP (defect (mate j) Z) W.1) := by
  rw [paired_twX]
  zprice [free_spIP.price hz.fst hw.offset,hb,ht]

/-- Angular restriction from a small mixing moment at two azimuths. -/
theorem Nest.angle (hw : Nest 0 j W) (hz : Price (-p⋆) Z) (hl : Low (-s) (defect (mate j) Z))
    (ht : p⋆ ≤ t) (hb : Price (-t) (twX Z W))
    {V} (hv : Nest 0 j V) (hb' : Price (-t) (twX Z V))
    {a} (e : spin (KS3.az a) W.1 = V.1) :
    Price (p⋆+s-t) (K.sin (a/2)) := by
  have d := hw.oriented.limits hw.cost (((free_defect (mate j)).price hz).mono (neg_le_neg ht))
    (by rw [← conj_spIP]; zprice [hw.paired hz ht hb]) a
    (by rw [e,← conj_spIP]; zprice [hv.paired hz ht hb'])
  zprice [d,hl]

theorem defect_mate (i Z) :
    defect (mate i) Z = defect i Z + beta i • quarter Z.1 := by
  have e : (line (mate i)).τ = (line i).τ := rfl
  rw [defect,defect,plane,plane,e,mate_beta,neg_div,neg_smul]
  conv_rhs =>
    rhs
    rw [← add_halves (beta i), add_smul]
  abel

/-- Small angular momentum forces the determinant weight small
for two packets on the same ground ray. -/
theorem Nest.small_det (hz : Nest 0 i Z) (hw : Nest 0 i W)
    (ht : p⋆ ≤ t) (hb : Price (-t) (twX Z W)) :
    Price (-t) (spdet Z.1 W.1) := by
  have h := hw.paired hz.price ht hb
  rw [defect_mate,spIP_add_left,spIP_smul_left] at h
  apply hz.oriented.det (hw.price.fst.mono (neg_le_neg ht))
  zprice [h,free_spIP.price hz.offset hw.price.fst,beta_price i,ht]

end

/-!
## Fan mixing incidence

Rotating two phase-space points and observing one output. If both inputs
and that output are near ruling tori, the side at that output cannot have
changed; furthermore if the sides are distinct we can recover the mixing
latitude even without knowing either input. Use transverse defect norms
and Pose's algebraic exclusion.
-/

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

local notation "c(" θ ")" => K.cos (θ/2)
local notation "s(" θ ")" => K.sin (θ/2)

variable {q t : ℝ} {i j k : Side}
variable {θ ψ : K} {b e : KC} {Z W C D : Zond}

structure Gate (θ : K) : Prop where
  lo : 0 ≤ θ
  hi : θ ≤ K.pi
  cos : 1/2 ≤ c(θ)

theorem Gate.sin (h : Gate θ) : 0 ≤ s(θ) :=
  K.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.lo]) (by linarith [h.lo,h.hi])

theorem Gate.pos (h : Gate θ) : 0 < c(θ) := lt_of_lt_of_le (by norm_num) h.cos

theorem Gate.floor (h : Gate θ) : Low 0 c(θ) := by zprice +sign [h.cos]

theorem Gate.from_sin (h : Gate θ) (hs : Price t s(θ)) : Price t θ := by
  have d : |θ/2| ≤ K.pi/2 := by rw [abs_le]; constructor <;> linarith [h.lo,h.hi]
  zprice [hs.of_sin d]

theorem Gate.low_sin (h : Gate θ) (hs : Low t θ) : Low t s(θ) := by
  by_contra n
  obtain ⟨r,lt,d⟩ := not_low_iff.mp n
  zprice [lt,h.from_sin d,hs]

theorem Gate.near (h : Gate θ) (h' : Gate ψ)
    (hs : Price t (s(θ) - s(ψ))) (hc : Price t (c(θ) - c(ψ))) :
    Price t (θ-ψ) := by
  have e : K.sin ((θ-ψ)/2) = (s(θ)-s(ψ))*c(ψ) - (c(θ)-c(ψ))*s(ψ) := by
    rw [sub_div,K.sin_sub]
    ring
  have d : Price t ((θ-ψ)/2) := by
    apply Price.of_sin
    · rw [abs_le]; constructor <;> linarith [h.lo,h.hi,h'.lo,h'.hi]
    · rw [e]; zprice [hs,hc]
  zprice [d]

theorem price_cos_err (p : Price t θ) : Price (2*t) (c(θ) - 1) := by
  have h : Price (2*t) ((θ/2)^2 / 2) := by zprice [p]
  exact (h.of_abs_le ((K.abs_one_sub_cos_le (θ/2)).trans (le_abs_self _))).sub_symm

def twScale (b : KC) (Z : Zond) : Zond := (spC b Z.1, spC b Z.2)

theorem twScale_price (pb : Price q b) (pz : Price t Z) :
    Price (q+t) (twScale b Z) := ⟨free_spC.price pb pz.fst,free_spC.price pb pz.snd⟩

theorem twScale_sub (b Z W) : twScale b (Z-W) = twScale b Z - twScale b W :=
  Prod.ext (free_spC.sub_right ..) (free_spC.sub_right ..)

structure Joint (θ : K) (b : KC) (Z W D : Zond) : Prop extends Gate θ where
  rad : b.abs = s(θ)
  eqn : D = twScale b Z + c(θ) • W

theorem defect_twScale (i b Z) :
    defect i (twScale b Z) = spC b (defect i Z) := by
  simp [twScale,defect,plane_spC,free_spC.sub_right]

namespace Joint

variable (h : Joint θ b Z W D)
include h

theorem defect_eq (i) :
    defect i D = spC b (defect i Z) + c(θ) • defect i W := by
  rw [h.eqn,(free_defect _).add,(free_defect _).smul,defect_twScale]

theorem cost : Price 0 b := by
  have pb : Price 0 b.abs := h.rad.symm ▸ Price.sin _
  zprice [pb]

theorem price (hz : Price t Z) (hw : Price t W) : Price t D := by
  rw [h.eqn]; zprice [twScale_price h.cost hz,hw]

theorem offset (hz : Price t (defect i Z)) (hw : Price t (defect i W)) :
    Price t (defect i D) := by
  rw [h.defect_eq]; zprice [free_spC.price h.cost hz,hw]

theorem movement (hz : Price (-p⋆) Z) (hw : Price (-p⋆) W)
    (small : Price t θ) : Price (t-p⋆) (D-W) := by
  rw [h.eqn,add_sub_assoc, show c(θ) • W - W = (c(θ)-1) • W by rw [sub_smul,one_smul]]
  have pb : Price t b.abs := by rw [h.rad]; exact Price.sin_of (by zprice [small])
  have pc := price_cos_err small
  zprice [twScale_price (show Price t b by zprice [pb]) hz,hw,pc]

theorem small (ne : i ≠ j) (hz : Nest t i Z)
    (hw : Price (-q) (defect j W)) (hd : Price (-q) (defect j D)) :
    Price (p⋆-q) θ := by
  rw [h.defect_eq] at hd
  have d : Price (-q) (spC b (defect j Z)) := by zprice [hw,hd]
  rw [← price_knorm_iff, knorm_spC,h.rad] at d
  apply h.toGate.from_sin
  zprice [d,low_knorm_iff.mpr (hz.cross ne)]

theorem cross_cos (hz : Nest t i Z) (hw : Nest t j W) :
    Price (p⋆-t) (radius i D - c(θ)*gap j i) := by
  have d := radius_near i (Z := D) (W := c(θ) • W) (t := -t) (by
    rw [h.defect_eq,(free_defect _).smul,add_sub_cancel_right]
    zprice [free_spC.price h.cost hz.offset])
  have e : radius i (c(θ) • W) = c(θ)*radius i W := by
    rw [radius,radius,(free_defect _).smul, knorm_smulK, abs_of_pos h.toGate.pos,mul_left_comm]
  rw [e] at d
  refine d.sub_trans ?_
  rw [← mul_sub]
  zprice [hw.project i]

theorem cross_sin (hz : Nest t i Z) (hw : Nest t j W) :
    Price (p⋆-t) (radius j D - s(θ)*gap i j) := by
  have d := radius_near j (Z := D) (W := twScale b Z) (t := -t) (by
    rw [h.defect_eq,defect_twScale,add_sub_cancel_left]
    zprice [hw.offset])
  have e : radius j (twScale b Z) = s(θ)*radius j Z := by
    rw [radius,radius,defect_twScale,knorm_spC,h.rad,mul_left_comm]
  rw [e] at d
  refine d.sub_trans ?_
  rw [← mul_sub]
  zprice [hz.project j]

/-- For fixed output, the latitude has very little room to vary. -/
theorem latitude (ne : i ≠ j)
    {V Y} (g : Joint ψ e V Y D)
    (hz : Nest t i Z) (hw : Nest t j W) (hv : Nest t i V) (hy : Nest t j Y) :
    Price (p⋆-t) (θ-ψ) := by
  apply h.toGate.near g.toGate
  · have d := (h.cross_sin hz hw).sub_symm.sub_trans (g.cross_sin hv hy)
    rw [← sub_mul] at d
    zprice [d,gap_cost ne]
  · have d := (h.cross_cos hz hw).sub_symm.sub_trans (g.cross_cos hv hy)
    rw [← sub_mul] at d
    zprice [d,gap_cost ne.symm]

theorem sub {V Y P} (g : Joint θ b V Y P) : Joint θ b (Z-V) (W-Y) (D-P) :=
  ⟨h.toGate,h.rad,by rw [h.eqn,g.eqn,add_sub_add_comm,twScale_sub,smul_sub]⟩

theorem recover (ne : i ≠ j)
    (hz : Price 0 (defect i Z)) (hw : Price 0 (defect j W))
    (hd : Price 0 D) (ht : 0 ≤ t) (low : Low t θ) :
    Price (-t) Z ∧ Price (-t) W := by
  have pj := (free_defect j).price hd
  rw [h.defect_eq] at pj
  have d : Price 0 (spC b (defect j Z)) := by zprice [pj,hw]
  rw [← price_knorm_iff,knorm_spC,h.rad] at d
  have e : Price (-t) (defect j Z) := by
    rw [← price_knorm_iff]; zprice [d,h.toGate.low_sin low]
  have p := price_defects ne (hz.mono (neg_nonpos.mpr ht)) e
  rw [h.eqn] at hd
  exact ⟨p,by zprice [hd,twScale_price h.cost p,h.toGate.floor,ht]⟩

/-- Either output determines the other, to high accuracy. -/
theorem span (ne : i ≠ j) {V Y P} (g : Joint θ b V Y D)
    (h' : Joint θ e W Z C) (g' : Joint θ e Y V P)
    (hz : Nest 0 i Z) (hw : Nest 0 j W) (hv : Nest 0 i V) (hy : Nest 0 j Y)
    (ht : 0 ≤ t) (low : Low t θ) :
    Price (-t) (C-P) := by
  obtain ⟨p,r⟩ := (h.sub g).recover ne
    (by rw [(free_defect _).sub]; zprice [hz.offset,hv.offset])
    (by rw [(free_defect _).sub]; zprice [hw.offset,hy.offset])
    (by rw [sub_self]; exact Price.zero) ht low
  exact (h'.sub g').price r p

omit h in
private theorem ratio (i j k : Side) {m : K} (pm : Price 0 m)
    (d : Price q (gap k j - m*gap i j)) :
    Price q (f k * (pose.apart k j / f i) - m^2 * pose.apart i j) := by
  have e : Price q ((gap k j)^2 - (m*gap i j)^2) := by
    rw [sq_sub_sq]; zprice [d,gap_price k j,gap_price i j,pm]
  rw [mul_pow,gap_sq,gap_sq,← mul_assoc, mul_comm _ (f k)] at e
  rw [← mul_div_assoc, div_sub' (f_pos i).ne', mul_comm (f i)]
  zprice [e,f_price i]

/-- At the observed output its side cannot have changed. -/
theorem side (hz : Nest t i Z) (hw : Nest t j W) (hd : Nest t k D) :
    j = k := by
  have ds := (hd.project j).sub_symm.sub_trans (h.cross_sin hz hw)
  have dc := (hd.project i).sub_symm.sub_trans (h.cross_cos hz hw)
  by_contra n
  by_cases hij : i = j
  · rw [hij,gap_self,mul_zero,sub_zero] at ds
    zprice [ds,gap_cost (Ne.symm n),p_bounds.1,hz.upper]
  by_cases hik : i = k
  · subst k
    rw [gap_self] at dc
    zprice [dc,h.toGate.floor,gap_cost (Ne.symm hij),p_bounds.1,hz.upper]
  have a := ratio _ _ _ (Price.sin _) ds
  have b := ratio _ _ _ (Price.cos _) dc
  have sym : pose.apart j i = pose.apart i j := by
    rw [Pose.apart,Pose.apart,sub_sq_comm _ (pose.T i.1), sub_sq_comm _ (beta i)]
  rw [sym] at b
  have e := a.add b
  rw [sub_add_sub_comm,← mul_add,← add_mul, K.sin_sq_add_cos_sq, one_mul] at e
  zprice [e.sub_symm,p_bounds.1,hz.upper, PoseTheory.exclude PrimeLaws.valid hij hik n]

theorem propagate (h' : Joint θ e W Z C) (hz : Nest t i Z) (hw : Nest t j W)
    (uz : Price (-q) (defect i Z)) (uw : Price (-q) (defect j W))
    (ud : Price (-q) (defect j D)) :
    Price (-q) (defect i C) := by
  by_cases n : i = j
  · subst j; exact h'.offset uw uz
  have d := h'.movement hw.price hz.price (h.small n hz uw ud)
  have p := (free_defect i).price d
  rw [(free_defect _).sub] at p
  zprice [p,uz]

end Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
