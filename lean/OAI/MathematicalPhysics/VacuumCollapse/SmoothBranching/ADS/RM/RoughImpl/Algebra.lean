module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.RoughImpl.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoTools
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The filtered algebra

Completes the proof of `RoughAPI`. Also proves `SmoothInverseAPI`.

Implementation of probes, the full test domain, and shift operator
bounds for `RoughAPI`. A useful criterion here is that temporal-to-temporal
shifts can be verified at a single temporal exponent, provided the bounds
persist after taking commutators with the time derivative.

We also implement the conormal core. To justify commutator products
rigorously, we use an intermediate finite alphabet of wall-tangent
fields generating the conormal regularity. Their momenta are banded
first-order operators in spectral coordinates, hence have weak integration
by parts even on the maximal L² graph domain (see `GraphIBP.band`).
By testing commutators with these generators, we verify that an operator
carries the conormal domain to itself. Precise domain action (`Ready`)
then gives an associative calculus.

We use test domains to justify the commutator Leibniz rule. In
particular, all rough probes, including tangential momenta, preserve
the conormal test domain: for momenta we decompose tangential fields
over a fixed finite alphabet and rewrite as sums of
products. The product rule for a truncated number of commutators will
also help in two bootstraps: for the inverse and lane-switching rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.RoughImpl

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

section

open MeasureTheory Filter Micro Ultra RoughCore
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff

sb_fix_matrix

variable {I J K : Type} {b c : Budget} {A B : Hy ℝ} {m n : ℝ} {i j r : Lane}

/-! ## Probe adjoints -/

section

variable [Vector] [HPeriod] [UIdx]

theorem dag_probe (p : Probe) : p.dag.op (I := I) = (p.op)† := by
  cases p with
  | vector v => exact (dag_momOp _).symm
  | scalar f => exact (dag_scalarOp _).symm
  | clock d =>
    have h := dag_scalarOp (I := I) (clockFn d)
    simp only [conj_clockFn] at h
    exact h.symm

theorem dag_ad (p : Probe) (X : COp I J) : (p.ad X)† = -p.dag.ad X† := by
  simp only [Probe.ad, MatOp.dag_sub, MatOp.dag_mul, dag_probe, neg_sub]

end

theorem makeProbes [Coefficient] [Operations] [Vector] [Tangency] : Probes where
  mono_budget {_ p _ _ _} h hb := by
    cases p with
    | vector _ => exact ⟨h.1.mono_budget hb, h.2⟩
    | scalar _ => exact Coeff.mono_budget h hb
    | clock _ => trivial
  dag {_ p _ _} h := by
    cases p with
    | vector _ => exact h
    | scalar _ => exact Coeff.«conj» h
    | clock _ => trivial
  op_dag := dag_probe
  dag_ad := dag_ad
  valid_omegaProbe i := ⟨coeff_omegaV i, fun _ => Ev.of_forall (isTangent_omegaV i)⟩
  dag_adWord l X := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [adWord_cons, dag_ad, ih, Probe.ad_smul, List.map_cons, adWord_cons, List.length_cons,
        pow_succ, mul_neg_one, neg_smul]

/-! ## Full domain -/

def volumeFactor : ℝ := 2 * Real.pi * area3.real Set.univ

theorem cylVol_mass [Period] : cylVol.real Set.univ = Period.rad * volumeFactor := by
  unfold volumeFactor
  have e : cylVol.real Set.univ = Period.len * area3.real Set.univ := by
    change ((timeVol.prod area3) Set.univ).toReal = _
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp [Measure.real, timeVol, Period.len_pos.le]
  rw [e, Period.len]
  ring

theorem lp_const [Period] (C : ℝ) :
    lpNorm (fun _ => C) 2 cylVol = |C| * (√Period.rad * √volumeFactor) := by
  rw [lpNorm_const' (by simp) (by simp), cylVol_mass,
    ← Real.sqrt_mul Period.rad_pos.le, Real.sqrt_eq_rpow]
  norm_num

section

variable [HPeriod]

theorem full_dom : TestDom (Full (I := I)) where
  fin h _ := h.mono fun hx => hx.fits _
  congr h e s := by
    filter_upwards [h s, e] with _ hx he; rw [← he]; exact hx
  add h k s := by filter_upwards [h s, k s] with _ hx hy using hx.add hy
  smul c h s := (h s).mono fun hx => hx.smul _

theorem full_l2 {x : Hy (CField I)} (h : Full x) : Ev (Fits 1 x) := by simpa using h 0

variable [BaseAPI] [Fintype I] {f : Hy (ESU → Arr I)}

theorem full_coeff (hp : Ev (Per f)) (hc : ∀ k : ℕ, Ev (Cm ESU k f)) :
    Full (coeff f) := by
  intro s
  filter_upwards [hp, hc ⌈s⌉₊] with _ hp hc
  exact (fits_full_coeff hp hc).wmono (full.mono (Nat.le_ceil _))

theorem full_oball [Coefficient] (hf : Coeff b A f) (s : ℝ) :
    OBall b (full s) (coeff f) (A * √Period.rad) := by
  let k := ⌈s⌉₊
  obtain ⟨C, hC, hb⟩ := hf.bound_unif k
  have h : Ev (Ball (full s) (coeff f)
      (3 ^ k * √(Fintype.card I) * (|C| * (√Period.rad * √volumeFactor)))) := by
    filter_upwards [hf.per, hf.cm k, hb] with _ hp hc hd
    refine (ball_full_coeff hp hc ?_).wmono (full.mono (Nat.le_ceil _))
    intro l hl
    rw [← lp_const]
    exact lpNorm_mono_real (memLp_const _) (hd l hl)
  exact (RBall.of_ball h).trans
    (.mul_left (.const _) (hC.abs.mul (.mul_right .rfl (.const _))))

end

theorem makeFullDomain [BaseAPI] [Coefficient] : FullDomain where
  testDom := full_dom
  l2 := full_l2
  of_coeff := full_coeff
  rep h := (full_l2 h).mono fun hx => CRep.to_fn hx
  cm h k := (h (k+3)).mono fun hx => cm_toFn hx
  full_coeff h := full_coeff h.per h.cm
  oball := full_oball

/-! ## Shift arithmetic -/

variable {X : Hy (COp I J)}

section

variable [HPeriod]

theorem omb {s t : ℝ} (h : Shift b A m i j X) (hs : t + m ≤ s) :
    OMB b (i.wt s) (j.wt t) X A :=
  (h.bound t).wmono_ev (.of_forall (i.wt_mono hs)) (.of_forall le_rfl)

theorem omb_one (h : Shift b A m i j X) :
    OMB b (i.wt m) 1 X A := by simpa using h.bound 0

theorem adjust_shift (h : Shift b A m i j X) (hA : A ≲[b] B) (hm : m ≤ n) :
    Shift b B n i j X :=
  ⟨fun _ => (omb h (by gcongr)).trans hA⟩

theorem dag_shift (h : Shift b A m i j X) : Shift b A m j i X† := by
  constructor
  intro s
  simpa using (h.bound (-(s + m))).dag

theorem mul_shift {Y : Hy (COp J K)} (hy : Shift b A m j r Y) (hx : Shift b B n i j X) :
    Shift b (A * B) (m + n) i r (Y ⊚ X) :=
  ⟨fun s => by simpa only [add_assoc] using (hy.bound s).mul (hx.bound (s + m))⟩

theorem one_shift : Shift (I := I) (J := I) b 1 0 i i 1 :=
  ⟨fun _ => by simp only [add_zero]; exact RMB.one⟩

theorem full_ap (h : Shift b A m .F .F X) {x : Hy (CField I)} (hx : Full x) :
    Full (X x) := by
  intro s
  filter_upwards [(h.bound s).maps, hx (s + m)] with _ h hx using h.ap hx

theorem full_ready (h : Shift b A m .F .F X) : Ready Full Full X where
  left := full_dom
  right := full_dom
  ap := full_ap h
  adj := full_ap (dag_shift h)
  law hx hy := by
    filter_upwards [(omb_one h).maps, hx m, full_l2 hy] with _ hm hx hy
    exact hm.law hx (by simpa using hy)

theorem vanish_shift (h : Shift b A m i j X) (hz : Ev (A = 0)) : Ev (X = 0) := by
  obtain ⟨C, -, -, hc⟩ := (omb_one h).out
  filter_upwards [hc, hz] with _ hc hz
  ext u v
  have := hc.get_le' u v
  rw [hz] at this
  change _ = (0 : ℂ)
  simpa using this

end

theorem makeShiftAlgebra : ShiftAlgebra where
  adjust := adjust_shift
  mono h hA := adjust_shift h hA le_rfl
  order h := adjust_shift h .rfl
  mono_budget h hb := ⟨fun s => (h.bound s).mono hb⟩
  congr h he := ⟨fun s => (h.bound s).congr he⟩
  zero := ⟨fun _ => RMB.zero⟩
  one := one_shift
  add hx hy := ⟨fun s => (hx.bound s).add (hy.bound s)⟩
  neg hx := ⟨fun s => (hx.bound s).neg⟩
  sub hx hy := ⟨fun s => (hx.bound s).sub (hy.bound s)⟩
  smul hx _ := ⟨fun s => (hx.bound s).smul .rfl⟩
  rsmul hx _ := ⟨fun s => (hx.bound s).rsmul .rfl⟩
  sum hx := ⟨fun s => RMB.sum fun p hp => (hx p hp).bound s⟩
  dag := dag_shift
  vanishes := vanish_shift
  mul := mul_shift
  pow hx k := by
    induction k with
    | zero =>
      simp only [MatOp.pow_zero, Nat.cast_zero, pow_zero, zero_mul]
      exact one_shift
    | succ k ih =>
      simpa only [MatOp.pow_succ, pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
        using mul_shift hx ih
  omb := omb
  omb_one := omb_one
  one_omb {_ _ _ _ _ _ _ m _ _ _} h := by simpa using h.bound (-m)
  l2 h := by simpa using h.bound 0
  ready := full_ready

/-! ## Criteria for verifying shifts -/

theorem mix_wt [Period] (i : Lane) (s t θ : ℝ) :
    (i.wt (I := I) s).mix (i.wt t) θ = i.wt (s * (1 - θ) + t * θ) := by
  rw [Lane.wt_eq, Wt.mix, SobWt.add, SobWt.mul, SobWt.mul]

theorem shift_grid [HPeriod] (s : ℝ)
    (h : ∀ z : ℤ, OMB b (i.wt (s + z + m)) (j.wt (s + z)) X A) :
    Shift b A m i j X := by
  constructor
  intro t
  let z := ⌊t - s⌋
  let θ := Int.fract (t - s)
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have ht : t = s + z + θ := by
    dsimp [θ, z]
    linarith [Int.floor_add_fract (t - s)]
  have e : (s + z) * (1 - θ) + (s + (z + 1)) * θ = t := by rw [ht]; ring
  have e' : (s + z + m) * (1 - θ) + (s + (z + 1) + m) * θ = t + m := by rw [ht]; ring
  simpa only [Int.cast_add, Int.cast_one, mix_wt, e, e'] using (h z).interp_const (h (z + 1)) hθ

theorem omega_time [Physical] [Period] [Fintype I] :
    omegaOp (I := I) .time = -Complex.I • frameOp 0 :=
  momOp_frameV 0

section

variable [BaseAPI] [Physical] [HPeriod] [Fintype I] [Fintype J] {s t : ℝ}

omit [BaseAPI] in
theorem frame_comm_time [UIdx] (Y : COp I J) :
    frameOp 0 ⊚ Y - Y ⊚ frameOp 0 = Complex.I • timeProbe.ad Y := by
  simp only [timeProbe, Probe.ad, Probe.op_omegaProbe, omega_time,
    MatOp.smul_mul, MatOp.mul_smul, ← smul_sub, smul_smul]
  simp

theorem time_step_up (h : OMB b (temp s) (temp t) X A)
    (hc : OMB b (temp s) (temp t) (timeProbe.ad X) A) :
    OMB b (temp (s+1)) (temp (t+1)) X A := by
  obtain ⟨C, hx, hC⟩ := h
  obtain ⟨D, hy, hD⟩ := hc
  refine ⟨(1 + 2 * √(Fintype.card Unit)) * (C + D), ?_,
    .mul_left (.const _) (hC.add hD)⟩
  filter_upwards [hx, hy] with _ hx hy
  change MBd _ _ X C at hx
  change MBd _ _ (timeProbe.ad X) D at hy
  refine mbd_energy_step (energy_temp s) (energy_temp t)
    (hx.mono (le_add_of_nonneg_right hy.nonneg)) (fun _ => ?_)
  rw [frame_comm_time]
  have g := hy.wmono (temp.mono (show s ≤ s+1 from by linarith)) le_rfl
  refine MBd.mono ?_ (le_add_of_nonneg_left hx.nonneg)
  simpa using g.smul Complex.I

variable [Probes]

theorem time_step_down (h : OMB b (temp s) (temp t) X A)
    (hc : OMB b (temp s) (temp t) (timeProbe.ad X) A) :
    OMB b (temp (s-1)) (temp (t-1)) X A := by
  apply RMB.of_dag
  simp only [SobWt.inv, sub_eq_add_neg, neg_add, neg_neg]
  apply time_step_up
  · simpa using h.dag
  · have e : timeProbe.dag = timeProbe := rfl
    simpa only [SobWt.inv, Probe.dag_ad, e, neg_neg] using hc.dag.neg

theorem shift_time
    (h : ∀ n : ℕ, OMB b (temp (s + m)) (temp s) (adWord (List.replicate n timeProbe) X) A) :
    Shift b A m .T .T X := by
  have H (z : ℤ) (n : ℕ) :
      OMB b (temp (s + z + m)) (temp (s + z)) (adWord (List.replicate n timeProbe) X) A := by
    induction z using Int.induction_on generalizing n with
    | zero => simpa using h n
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, add_right_comm _ 1 m]
      apply time_step_up (ih n)
      simpa only [List.replicate_succ, adWord_cons] using ih (n+1)
    | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, sub_add_eq_add_sub]
      apply time_step_down (ih n)
      simpa only [List.replicate_succ, adWord_cons] using ih (n+1)
  exact shift_grid s (fun z => by simpa using H z 0)

end

theorem little_mb [HPeriod] {T : Hy (COp I I)}
    (hx : Shift b A 0 i i T) (hA : A ≺[b] 1) (s : ℝ) :
    RMB b.Little (i.wt s) (i.wt s) T 1 := by
  apply RMB.trans_rel _ hA.little
  simpa using hx.bound s

theorem makeShiftCriteria [BaseAPI] [Physical] [Probes] : ShiftCriteria where
  of_int h := shift_grid 0 fun z => by simpa using h z
  of_time := shift_time
  neumann hx hA := ⟨fun s => by simpa using (little_mb hx hA s).neumann⟩
  neumann_mul hx hA := (little_mb hx hA 0).neumann_mul
  mul_neumann hx hA := (little_mb hx hA 0).mul_neumann

/-! ## Shifts of generators -/

section

variable [BaseAPI] [HPeriod]

theorem shift_frame (a : Fin 4) : Shift (I := I) b 1 1 .F .F (frameOp a) :=
  ⟨fun s => RMB.of_mbd (.of_forall (mbd_frameOp a s))⟩

variable [Coefficient] [Fintype I]

theorem shift_mat [Fintype J] {M : Hy (ESU → Matrix J I ℂ)} (h : Coeff b A M) :
    Shift b A 0 .F .F (matrixOp M) := by
  constructor
  intro s
  simp only [add_zero]
  let k := ⌈|s|⌉₊
  obtain ⟨C, hC, hd⟩ := h.bound_unif k
  refine ⟨_, ?_, .mul_left (.const (5 ^ k)) (.mul_left (.const (dimCost I J)) hC)⟩
  filter_upwards [h.per, h.cm k, hd] with _ hp hc hd
  exact mbd_matrixOp_full hp hc hd (Nat.le_ceil _)

variable [Operations]

theorem shift_scalar {f : Hy (ESU → ℂ)} (h : Coeff b A f) :
    Shift (I := I) b A 0 .F .F (scalarOp f) := by
  exact shift_mat h.scalarMat

variable [ShiftAlgebra] {v : Hy (ESU → V 4)}

theorem shift_diff (h : Coeff b A v) : Shift (I := I) b A 1 .F .F (diffOp v) := by
  simp only [diffOp_def]
  refine Shift.sum fun a _ => ?_
  simpa using (shift_scalar (I := I) (h.apply a).ofReal).mul (shift_frame a)

theorem shift_mom (h : Coeff b A v) : Shift (I := I) b A 1 .F .F (momOp v) := by
  have hd := shift_diff (I := I) h
  exact ((hd.sub hd.dag).smul (-Complex.I / 2)).mono (.mul_left (.const _) .rfl)

end

theorem makeShiftGenerators [BaseAPI] [Coefficient] [Operations] [ShiftAlgebra] :
    ShiftGenerators where
  weight m := ⟨fun _ => by simp only [Lane.wt_add]; exact RMB.weight _ _⟩
  frameOp := shift_frame
  shift_matrixOp := shift_mat
  shift_scalarOp := shift_scalar
  shift_diffOp := shift_diff
  shift_momOp := shift_mom

namespace Core

/-! ## Conormal generators: bands and integration by parts -/

open S3 (deg)

theorem omega_coord (a : Omega) (k : Fin 4) :
    ∃ f, SPoly 1 f ∧ (fun p => (omegaV a p k : ℂ)) = fun p => f p.2 := by
  refine ⟨fun q => (omegaV a (0, q) k : ℂ), ?_, ?_⟩
  · cases a with
    | time => simp only [omegaV]; exact SPoly.const _
    | wall u =>
      simp only [omegaV]
      split
      · exact SPoly.coord 3
      · exact SPoly.const _
    | cross u v =>
      have h (u v : Fin 3) :
          SPoly 1 (fun q =>
            ((if k = v.succ then Ederiv u.succ ESU.z (0, q) else 0 : ℝ) : ℂ)) := by
        split
        · simp only [Ederiv_z, vecT_succ, Pi.neg_apply, Complex.ofReal_neg]
          exact (SPoly.coord u.castSucc).neg
        · exact SPoly.const _
      simp only [omegaV, Complex.ofReal_sub]
      exact (h u v).sub (h v u)
  · cases a with
    | time | wall _ => rfl
    | cross _ _ => simp [omegaV, Ederiv_z]

def NearBand (q p : CIdx × I) : Prop :=
  q.1.1 = p.1.1 ∧ deg q.1.2 ≤ deg p.1.2 + 1 ∧ deg p.1.2 ≤ deg q.1.2 + 1 ∧ q.2 = p.2

theorem NearBand.symm {q p : CIdx × I} : NearBand q p → NearBand p q
  | ⟨h, j, k, l⟩ => ⟨h.symm, k, j, l.symm⟩

section

variable [BaseAPI] [Period]

theorem diff_band (a : Omega) {p q : CIdx × I} (h : ¬NearBand q p) :
    (diffOp (omegaV a)).get q p = 0 := by
  rw [diffOp_def, MatOp.sum_get]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨f, hf, he⟩ := omega_coord a k
  rw [he, MatOp.mul_get, ← (hf.rowFin.hasSum _ _).tsum_eq]
  refine (tsum_congr (g := fun _ => 0) (fun w => ?_)).trans tsum_zero
  rw [MatOp.col_apply]
  by_contra hh
  have hh := mul_ne_zero_iff.mp hh
  have hq := hf.band hh.1
  obtain ⟨ht, hd, hi⟩ : w.1.1 = p.1.1 ∧ deg w.1.2 = deg p.1.2 ∧ w.2 = p.2 := by
    simpa only [cBlock, Prod.mk.injEq] using frameOp_support k hh.2
  exact h (by simpa only [ht, hd, hi, NearBand] using hq)

theorem band (a : Omega) {p q : CIdx × I}
    (h : (omegaOp a).get q p ≠ 0) : NearBand q p := by
  by_contra hn
  have hm : ¬NearBand p q := fun h => hn h.symm
  apply h
  simp [omegaOp, momOp, MatOp.smul_get, MatOp.sub_get, MatOp.dag_get,
    diff_band a hn, diff_band a hm]

omit [BaseAPI] in
theorem lam_near {q p : CIdx × I} (h : NearBand q p) : lam q.1 ≤ lam p.1 + 1 := by
  have hs : slam q.1.2 ≤ slam p.1.2 + 1 := by
    unfold slam
    gcongr
    exact_mod_cast h.2.1
  apply le_of_sq_le_sq _ (add_nonneg (lam_pos _).le zero_le_one)
  rw [lam_sq, add_sq, lam_sq, h.1]
  have hsq := pow_le_pow_left₀ (slam_pos _).le hs 2
  linarith [slam_le_lam p.1]

variable [Fintype I]

theorem col_fin (a : Omega) : (omegaOp (I := I) a).ColFin := by
  intro p
  refine (finite_full_le (I := I) (lam p.1 + 1)).subset fun q h => ?_
  exact lam_near (band a h)

theorem row_fin (a : Omega) : (omegaOp (I := I) a).RowFin := by
  simpa using (col_fin (I := I) a).dag

end

section

variable [Fintype I]

theorem omega_shift [Vector] [ShiftGenerators] [HPeriod] (a : Omega) :
    Shift (I := I) .base 1 1 .F .F (omegaOp a) :=
  (coeff_omegaV a).shift_momOp

theorem ibp [BaseAPI] [Vector] [ShiftGenerators] [p : Period] (a : Omega) :
    GraphIBP (omegaOp (I := I) a) := by
  have hm : MMaps (full 1) 1 (omegaOp (I := I) a) := by
    let : HPeriod := ⟨p⟩
    exact ev_const.mp (omb_one (omega_shift (I := I) a)).maps
  refine GraphIBP.band hm 1 fun q p h => ?_
  rw [full.one, full.one]
  have hn := band a h
  change |lam q.1 - lam p.1| ≤ 1
  rw [abs_le]
  constructor <;> linarith [lam_near hn, lam_near hn.symm]

theorem word_append_ap [BaseAPI] [Period] (l : List Omega) (a : Omega) (x : CField I) :
    wordsOp ((l ++ [a]).map omegaOp) x = wordsOp (l.map omegaOp) (omegaOp a x) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.cons_append, List.map_cons, wordsOp_cons, (row_fin k).mul_ap, ih]

end

/-! ## The conormal domain -/

variable [HPeriod] {x y : Hy (CField I)} {k : ℕ}

def Depth (k : ℕ) (x : Hy (CField I)) : Prop :=
  ∀ l : List Omega, l.length ≤ k → Ev (Fits 1 (wordsOp (l.map omegaOp) x))

namespace Depth

theorem all_iff : (∀ k : ℕ, Depth k x) ↔ Conorm x :=
  ⟨fun h l => h _ l le_rfl, fun h _ l _ => h l⟩

theorem add (hx : Depth k x) (hy : Depth k y) : Depth k (x + y) := by
  intro l hl
  filter_upwards [hx l hl, hy l hl] with _ hx hy
  rw [map_add]
  exact hx.add hy

theorem congr (hx : Depth k x) (he : Ev (x = y)) : Depth k y := by
  intro l hl
  filter_upwards [hx l hl, he] with _ hx he
  rw [← he]
  exact hx

theorem drop (hx : Depth (k + 1) x) : Depth k x :=
  fun l hl => hx l (Nat.le_succ_of_le hl)

theorem l2 (hx : Depth k x) : Ev (Fits 1 x) := by simpa using hx [] (by simp)

theorem start (h : Ev (Fits 1 x)) : Depth 0 x := by
  rintro (_ | _) hl
  · simpa
  · simp at hl

variable [BaseAPI] [Fintype I]

theorem step (hx : Depth (k + 1) x) (a : Omega) : Depth k (omegaOp a x) := by
  intro l hl
  simpa only [word_append_ap] using hx (l ++ [a]) (by simpa)

theorem succ (hx : Depth k x) (hs : ∀ a : Omega, Depth k (omegaOp a x)) :
    Depth (k+1) x := by
  intro l hl
  induction l using List.reverseRecOn with
  | nil => exact hx [] (by simp)
  | append_singleton l a _ =>
    simpa only [word_append_ap] using hs a l (by simpa using hl)

end Depth

theorem conorm_l2 (h : Conorm x) : Ev (Fits 1 x) := (Depth.all_iff.mpr h 0).l2

section

variable [BaseAPI] [Fintype I]

theorem conorm_step (h : Conorm x) (a : Omega) : Conorm (omegaOp a x) :=
  Depth.all_iff.mp fun _ => (Depth.all_iff.mpr h _).step a

theorem conorm_fits [Physical] (h : Conorm x) (s : ℝ) : Ev (Fits (temp s) x) := by
  suffices H : ∀ k : ℕ, Ev (Fits (temp k) x) from
    (H ⌈s⌉₊).mono fun h => h.wmono (temp.mono (Nat.le_ceil s))
  intro k
  induction k generalizing x with
  | zero => simpa using conorm_l2 h
  | succ k ih =>
    filter_upwards [ih h, ih (conorm_step h .time)] with _ hx ht
    rw [Nat.cast_succ, (energy_temp _).fits]
    refine ⟨hx, fun _ => ?_⟩
    rw [omega_time, MatOp.smul_ap] at ht
    simpa [smul_smul] using ht.smul Complex.I

variable [Vector] [ShiftGenerators]

theorem of_full (h : Full x) : Conorm x := by
  apply Depth.all_iff.mp
  intro k
  induction k generalizing x with
  | zero => exact Depth.start (full_l2 h)
  | succ k ih =>
    exact (ih h).succ fun a => ih (full_ap (omega_shift a) h)

theorem conorm_dom : TestDom (Conorm (I := I)) where
  fin h := of_full (full_dom.fin h)
  congr h e := Depth.all_iff.mp fun k => (Depth.all_iff.mpr h k).congr e
  add hx hy := Depth.all_iff.mp fun k => (Depth.all_iff.mpr hx k).add (Depth.all_iff.mpr hy k)
  smul c h l := (h l).mono fun hx => by rw [map_smul]; exact hx.smul _

theorem conorm_ready (a : Omega) :
    Ready (Conorm (I := I)) Conorm (omegaOp a) where
  left := conorm_dom
  right := conorm_dom
  ap hx := conorm_step hx a
  adj hx := by simpa using conorm_step hx a
  law hx hy := by
    filter_upwards [conorm_l2 hx, conorm_l2 hy, conorm_l2 (conorm_step hx a),
      conorm_l2 (conorm_step hy a)] with _ hx hy hx' hy'
    exact ibp a hx hy hx' (by simpa)

theorem lane_dom (i : Lane) : TestDom (i.dom (I := I)) := by
  cases i
  · exact full_dom
  · exact conorm_dom

theorem lane_step (hx : i.dom x) (a : Omega) : i.dom (omegaOp a x) := by
  cases i
  · exact full_ap (omega_shift a) hx
  · exact conorm_step hx a

omit [RoughCore.Vector] [ShiftGenerators] in
theorem lane_fits [Physical] (hx : i.dom x) (s : ℝ) : Ev (Fits (i.wt s) x) := by
  cases i
  · exact hx s
  · exact conorm_fits hx s

end

/-! ## Commutator tests on the conormal domain -/

theorem adWord_dag [Probes] [UIdx] (l : List Probe) (Y : COp I J) :
    adWord l Y† = (-1 : ℂ) ^ l.length • (adWord (l.map Probe.dag) Y)† := by
  rw [← MatOp.dag_dag (adWord l Y†), dag_adWord, MatOp.dag_dag, MatOp.dag_smul]
  simp

theorem adWord_dag_omega [Probes] [UIdx] (l : List Omega) (Y : COp I J) :
    adWord (l.map omegaProbe) Y† = (-1 : ℂ) ^ l.length • (adWord (l.map omegaProbe) Y)† := by
  rw [adWord_dag, List.length_map, List.map_map]; rfl

def BasicTest (X : Hy (COp I J)) : Prop :=
  ∀ l : List Omega, Ev (MMaps 1 1 (adWord (l.map omegaProbe) X))

def ShiftTest (i j : Lane) (X : Hy (COp I J)) : Prop :=
  ∀ l : List Omega, ∃ (b : Budget) (A : Hy ℝ) (m : ℝ),
    Shift b A m i j (adWord (l.map omegaProbe) X)

namespace BasicTest

theorem maps (h : BasicTest X) : Ev (MMaps 1 1 X) := by simpa using h []

theorem ad (h : BasicTest X) (a : Omega) : BasicTest ((omegaProbe a).ad X) :=
  fun l => by simpa [adWord_append] using h (l ++ [a])

theorem dag [Probes] (h : BasicTest X) : BasicTest X† := by
  intro l
  refine (h l).mono fun hx => ?_
  rw [adWord_dag_omega]
  apply MMaps.smul
  simpa using hx.dag

variable [BaseAPI] [Vector] [ShiftGenerators] [Fintype I] [Fintype J]

theorem ap_depth (h : BasicTest X) (hx : Depth k x) : Depth k (X x) := by
  induction k generalizing X x with
  | zero =>
    apply Depth.start
    filter_upwards [h.maps, hx.l2] with _ h hx using h.ap hx
  | succ k ih =>
    refine (ih h hx.drop).succ fun a => ?_
    refine ((ih h (hx.step a)).add (ih (h.ad a) hx.drop)).congr ?_
    filter_upwards [h.maps, (h.ad a).maps, hx.l2, (hx.step a).l2] with _ h hc hx hx'
    exact ((ibp a).comm_ap (row_fin a) h hc hx hx').symm

theorem ap (h : BasicTest X) (hx : Conorm x) : Conorm (X x) :=
  Depth.all_iff.mp fun _ => h.ap_depth (Depth.all_iff.mpr hx _)

theorem ready [Probes] (h : BasicTest X) : Ready Conorm Conorm X where
  left := conorm_dom
  right := conorm_dom
  ap := h.ap
  adj := h.dag.ap
  law hx hy := by
    filter_upwards [h.maps, conorm_l2 hx, conorm_l2 hy] with _ h hx hy
    exact h.law hx (by simpa)

variable {T : Hy (COp I I)}

theorem neumann_ap (h : BasicTest T) (hs : Ev (∃ c < 1, MBd 1 1 T c))
    (hx : Conorm x) : Conorm (T.neumann x) := by
  suffices H : ∀ k : ℕ, ∀ y : Hy (CField I), Depth k y → Depth k (T.neumann y) from
    Depth.all_iff.mp fun k => H k x (Depth.all_iff.mpr hx k)
  intro k
  induction k with
  | zero =>
    intro y hy
    apply Depth.start
    filter_upwards [hs, hy.l2] with _ hm hy
    obtain ⟨c, hc, hb⟩ := hm
    exact (hb.neumann hc).maps.ap hy
  | succ k ih =>
    intro y hy
    have hd := ih y hy.drop
    refine hd.succ fun a => ?_
    refine ((ih _ (hy.step a)).add (ih _ ((h.ad a).ap_depth hd))).congr ?_
    filter_upwards [hs, (h.ad a).maps, hy.l2, (hy.step a).l2] with _ hm hg hy hy'
    obtain ⟨c, hc, hb⟩ := hm
    exact ((ibp a).neumann_ap (row_fin a) hb hc hg hy hy').symm

theorem ready_neumann [Probes] (h : BasicTest T) (hs : Ev (∃ c < 1, MBd 1 1 T c)) :
    Ready Conorm Conorm T.neumann where
  left := conorm_dom
  right := conorm_dom
  ap := h.neumann_ap hs
  adj hy := by
    refine conorm_dom.congr (h.dag.neumann_ap ?_ hy) ?_
    · refine hs.mono ?_
      rintro _ ⟨c, hc, hb⟩
      exact ⟨c, hc, by simpa using hb.dag⟩
    · refine hs.mono ?_
      rintro _ ⟨c, hc, hb⟩
      rw [hb.dag_neumann hc]
  law hx hy := by
    filter_upwards [hs, conorm_l2 hx, conorm_l2 hy] with _ hm hx hy
    obtain ⟨c, hc, hb⟩ := hm
    exact (hb.neumann hc).maps.law hx (by simpa)

end BasicTest

namespace ShiftTest

theorem loose (h : ShiftTest i j X) :
    ∃ (b : Budget) (A : Hy ℝ) (m : ℝ), Shift b A m i j X := by simpa using h []

theorem ad (h : ShiftTest i j X) (a : Omega) : ShiftTest i j ((omegaProbe a).ad X) :=
  fun l => by simpa [adWord_append] using h (l ++ [a])

variable [Fintype I] [Fintype J]

theorem dag [Probes] [ShiftAlgebra] (h : ShiftTest i j X) : ShiftTest j i X† := by
  intro l
  obtain ⟨b, A, m, hx⟩ := h l
  simp only [adWord_dag_omega]
  exact ⟨_, _, _, hx.dag.smul _⟩

variable [BaseAPI] [Physical]

omit [Fintype J] in
theorem ap_fits (h : ShiftTest i j X) (hx : i.dom x) (s : ℝ) : Ev (Fits (j.wt s) (X x)) := by
  obtain ⟨_, _, _, hb⟩ := h.loose
  filter_upwards [(hb.bound s).maps, lane_fits hx _] with _ hm hx using hm.ap hx

variable [Vector] [ShiftGenerators]

-- For weak commutation the operator and commutator need only act from
-- L² into *some* Sobolev space. Then the graph-domain pairing lemma applies.

theorem comm (h : ShiftTest i j X) (hx : i.dom x) (a : Omega) :
    Ev (omegaOp a (X x) = X (omegaOp a x) + ((omegaProbe a).ad X) x) := by
  obtain ⟨b, _, m, hb⟩ := h.loose
  obtain ⟨c, _, n, hc⟩ := (h.ad a).loose
  let u := -max m n
  have hm : Ev (MMaps 1 (j.wt u) X) := by
    simpa using (omb hb (s := 0) (t := u) (by dsimp [u]; linarith [le_max_left m n])).maps
  have hk : Ev (MMaps 1 (j.wt u) ((omegaProbe a).ad X)) := by
    simpa using (omb hc (s := 0) (t := u) (by dsimp [u]; linarith [le_max_right m n])).maps
  filter_upwards [hm, hk, lane_fits hx 0, lane_fits (lane_step hx a) 0] with _ hm hk hx hx'
  exact (ibp a).comm_ap (row_fin a) hm hk (by simpa using hx) (by simpa using hx')

theorem ap (h : ShiftTest i j X) (hx : i.dom x) : j.dom (X x) := by
  cases j with
  | F => exact h.ap_fits hx
  | T =>
    apply Depth.all_iff.mp
    intro k
    induction k generalizing X x with
    | zero => exact Depth.start (by simpa using h.ap_fits hx 0)
    | succ k ih =>
      refine (ih hx h).succ fun a => ?_
      refine ((ih (lane_step hx a) h).add (ih hx (h.ad a))).congr ?_
      exact (h.comm hx a).mono fun hh => hh.symm

theorem ready [Probes] [ShiftAlgebra] (h : ShiftTest i j X) : Ready i.dom j.dom X where
  left := lane_dom i
  right := lane_dom j
  ap := h.ap
  adj := h.dag.ap
  law hx hy := by
    obtain ⟨_, _, m, hb⟩ := h.loose
    filter_upwards [(omb_one hb).maps, lane_fits hx m, lane_fits hy 0] with _ hm hx hy
    exact hm.law hx (by simpa using hy)

end ShiftTest

end Core

open Core in
theorem makeOmegaCore [BaseAPI] [Physical] [Vector] [Probes] [ShiftAlgebra] [ShiftGenerators] :
    OmegaCore where
  omegaOp_band := band
  rowFin_omegaOp := row_fin
  colFin_omegaOp := col_fin
  ibp_omegaOp := ibp
  omegaOp_time := omega_time
  testDom := conorm_dom
  l2 := conorm_l2
  fits := conorm_fits
  ready_omegaOp_full a := full_ready (omega_shift a)
  ready_omegaOp := conorm_ready
  conorm := of_full
  ready_of_omega := ShiftTest.ready
  ready_conorm_of_omega := BasicTest.ready
  ready_conorm_neumann := BasicTest.ready_neumann

end

section

open Micro Ultra RoughCore
open scoped Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable {I J K : Type} {b c : Budget} {A B : Hy ℝ}
variable {i j r : Lane} {m n : ℝ} {t : Bool} {p : Probe}

variable {X X' : Hy (COp I J)}

/-! ## Elementary filtration properties -/

section

variable [HPeriod]

theorem adWord_one [UIdx] (l : List Probe) (hl : l ≠ []) :
    adWord l (1 : COp I I) = 0 := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton => simp [adWord_append]

theorem adWord_rsmul [UIdx] (l : List Probe) (d : ℝ) (Y : COp I J) :
    adWord l (d • Y) = d • adWord l Y :=
  map_smul ((adWordLin l).restrictScalars ℝ) d Y

theorem shift_adic (h : Adic t b A m i j X) : Shift b A m i j X := by
  simpa using h.test le_rfl [] (by simp)

theorem word_adic [Probes] (h : Adic t b A m i j X) {l : List Probe}
    (hl : ∀ g ∈ l, Probe.Valid t b g) :
    Adic t b A (m - gainWord l) i j (adWord l X) where
  test hb l' hl' := by
    rw [sub_sub, add_comm, ← gainWord_append]
    simp only [← adWord_append]
    apply h.test hb
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hl' _ hg
    · exact (hl _ hg).mono_budget hb

variable [Fintype I] [Fintype J]

theorem adjust_adic [ShiftAlgebra] (h : Adic t b A m i j X)
    (ha : A ≲[b] B) (hm : m ≤ n) : Adic t b B n i j X where
  test hb l hl := (h.test hb l hl).adjust (ha.mono hb) (by gcongr)

variable [Probes] [ShiftCriteria]

/-- It is enough to give one temporal bound per test word, as long as
the shift does not depend on the number of extra time commutators. -/
theorem temporal (s : ℝ → ℝ)
    (h : ∀ {c}, b ≤ c → ∀ l, (∀ g ∈ l, Probe.Valid t c g) →
      OMB c (temp (s (m - gainWord l) + (m - gainWord l))) (temp (s (m - gainWord l)))
        (adWord l X) A) :
    Adic t b A m .T .T X where
  test hb l hl := by
    apply Shift.of_time (s := s (m - gainWord l))
    intro k
    have e : gainWord (List.replicate k timeProbe) = 0 := by
      induction k <;> simp_all only [List.replicate_zero, gainWord_nil, List.replicate_succ,
        gainWord_cons, gain_timeProbe, zero_add]
    have hh := h hb (List.replicate k timeProbe ++ l) (by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · rw [(List.mem_replicate.mp hg).2]
        exact valid_omegaProbe _
      · exact hl _ hg)
    simpa only [gainWord_append, e, zero_add, adWord_append] using hh

theorem migrate [ShiftAlgebra] (h : Adic t b A m i j X) (hm : i = .F → j = .F → m ≤ 0) :
    Adic t b A m .T .T X := by
  cases i with
  | T =>
    exact temporal (fun _ => 0) fun hb l hl => by
      simp only [zero_add, SobWt.zero]
      exact (h.test hb l hl).omb_one
  | F =>
    apply temporal (fun s => -s)
    intro c hb l hl
    simp only [neg_add_cancel, SobWt.zero]
    refine (h.test hb l hl).one_omb.wmono_ev (.of_forall le_rfl) ?_
    cases j
    · have : 0 ≤ -(m - gainWord l) :=
        neg_nonneg.mpr (sub_nonpos.mpr ((hm rfl rfl).trans (gainWord_nonneg _)))
      exact .of_forall (temp_le_full this)
    · exact .of_forall le_rfl

end

theorem makeFiltration [Probes] [ShiftCriteria] [ShiftAlgebra] [OmegaCore] :
    Filtration where
  adjust := adjust_adic
  mono h ha := adjust_adic h ha le_rfl
  order h := adjust_adic h .rfl
  mono_budget h hb := ⟨fun hc => h.test (hb.trans hc)⟩
  congr h he := ⟨fun hb l hl => (h.test hb l hl).congr (by
    filter_upwards [he] with _ he using congrArg (adWord l) he)⟩
  zero := ⟨fun _ _ _ => by simp only [adWord_zero]; exact Shift.zero⟩
  one := ⟨fun _ l _ => by
    by_cases e : l = []
    · simp only [e, gainWord_nil, sub_zero, adWord_nil]
      exact Shift.one
    · exact Shift.zero.congr (.of_forall (adWord_one _ e).symm)⟩
  add hx hy := ⟨fun hb l hl => by
    simp only [adWord_add]
    exact (hx.test hb l hl).add (hy.test hb l hl)⟩
  neg hx := ⟨fun hb l hl => by
    simp only [adWord_neg]
    exact (hx.test hb l hl).neg⟩
  sub hx hy := ⟨fun hb l hl => by
    simp only [adWord_sub]
    exact (hx.test hb l hl).sub (hy.test hb l hl)⟩
  smul hx _ := ⟨fun hb l hl => by
    simp only [adWord_smul]
    exact (hx.test hb l hl).smul _⟩
  rsmul hx _ := ⟨fun hb l hl => by
    simp only [adWord_rsmul]
    exact (hx.test hb l hl).rsmul _⟩
  sum hx := ⟨fun hb l hl => by
    simp only [adWord_sum]
    exact Shift.sum fun p hp => (hx p hp).test hb l hl⟩
  dag hx := ⟨fun hb l hl => by
    simp only [Core.adWord_dag]
    have h := hx.test hb (l.map Probe.dag) (by
      intro g hg
      obtain ⟨_, hg', rfl⟩ := List.mem_map.mp hg
      exact (hl _ hg').dag)
    simpa using h.dag.smul ((-1 : ℂ) ^ l.length)⟩
  vanishes hx := (shift_adic hx).vanishes
  shift := shift_adic
  ready h := ready_of_omega fun _ =>
    ⟨_, _, _, h.test le_rfl _ (by
      intro g hg
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
      exact valid_omegaProbe _)⟩
  rough h := ⟨fun hb l hl => h.test hb l (fun g hg => (hl g hg).of_true)⟩
  ad {_ _ _ _ _ _ _ _ _ _ _ _ p} h hp := by
    simpa using word_adic h (l := [p]) (by simpa)
  word h hl := word_adic h hl
  toTT := migrate
  of_omb h := temporal (fun _ => 0) fun hb l hl => by
    simp only [zero_add, SobWt.zero]
    exact h hb l hl

/-- The tests at a fixed budget with a bounded number of commutators. -/
structure Short [HPeriod] (t : Bool) (d : ℕ) (b : Budget) (A : Hy ℝ) (m : ℝ)
    (i j : Lane) (X : Hy (COp I J)) : Prop where
  test (l : List Probe) (len : l.length ≤ d) (hl : ∀ g ∈ l, Probe.Valid t b g) :
    Shift b A (m - gainWord l) i j (adWord l X)

variable {d : ℕ}

namespace Short

variable [HPeriod]

theorem cut (h : Adic t b A m i j X) : Short t d b A m i j X :=
  ⟨fun l _ => h.test le_rfl l⟩

theorem all (h : ∀ {c}, b ≤ c → ∀ d, Short t d c A m i j X) : Adic t b A m i j X where
  test hb l := (h hb _).test l le_rfl

theorem shift (h : Short t d b A m i j X) : Shift b A m i j X := by
  simpa using h.test [] (by simp) (by simp)

theorem pred (h : Short t (d + 1) b A m i j X) : Short t d b A m i j X :=
  ⟨fun l len => h.test l (by omega)⟩

theorem ad (h : Short t (d + 1) b A m i j X) (hp : p.Valid t b) :
    Short t d b A (m - p.gain) i j (p.ad X) where
  test l len hl := by
    have g := h.test (l ++ [p]) (by simpa) (by
      intro q hq
      rcases List.mem_append.mp hq with hl' | hp'
      · exact hl _ hl'
      · simpa [List.mem_singleton.mp hp'])
    rw [sub_sub, add_comm]
    simpa only [gainWord_append, adWord_append, gainWord_cons, adWord_cons,
      gainWord_nil, adWord_nil, add_zero] using g

theorem base (h : Shift b A m i j X) : Short t 0 b A m i j X where
  test l len _ := by
    have e : l = [] := by simpa using len
    simpa [e]

theorem step (h : Shift b A m i j X)
    (g : ∀ {p : Probe}, p.Valid t b → Short t d b A (m - p.gain) i j (p.ad X)) :
    Short t (d + 1) b A m i j X where
  test l len hl := by
    cases l using List.reverseRecOn with
    | nil => simpa
    | append_singleton l p =>
      simp only [gainWord_append, adWord_append, gainWord_cons, adWord_cons,
        gainWord_nil, adWord_nil, add_zero]
      rw [add_comm, ← sub_sub]
      exact (g (hl p (by simp))).test l (by simpa using len)
        (fun q hq => hl q (by simp [hq]))

variable [Fintype I] [Fintype J] [ShiftAlgebra]

theorem congr (h : Short t d b A m i j X) (he : Ev (X' = X)) : Short t d b A m i j X' where
  test l len hl := (h.test l len hl).congr (by
    filter_upwards [he] with _ he using congrArg _ he.symm)

theorem add (h : Short t d b A m i j X) (g : Short t d b A m i j X') :
    Short t d b A m i j (X + X') where
  test l len hl := by simp only [adWord_add]; exact (h.test l len hl).add (g.test l len hl)

theorem neg (h : Short t d b A m i j X) : Short t d b A m i j (-X) where
  test l len hl := by simp only [adWord_neg]; exact (h.test l len hl).neg

theorem zero : Short (I := I) (J := J) t d b A m i j 0 where
  test _ _ _ := by simp only [adWord_zero]; exact Shift.zero

theorem phase (h : Short t d b A m i j X) : Short t d b A m i j ((-Complex.I) • X) where
  test l len hl := by simp only [adWord_smul]; simpa using (h.test l len hl).smul (-Complex.I)

end Short

/-! ## Smooth multipliers and vector fields -/

variable {v : Hy (ESU → V 4)} {f : Hy (ESU → ℂ)} {M : Hy (ESU → Matrix J I ℂ)}

def halfDiv (w : ESU → V 4) (x : ESU) : ℂ := (vfDiv w x : ℂ) / 2

section

variable [HPeriod] [Fintype I] [Fintype J]

theorem coeff_halfDiv [Coefficient] [Operations] [RoughCore.Vector] (h : Coeff b A v) :
    Coeff b A (halfDiv v) := by
  unfold halfDiv
  simpa only [div_eq_mul_inv, mul_one] using h.div.ofReal.mul (Coeff.const_std (2 : ℂ)⁻¹)

theorem diff_eq [Physical] (h : Coeff b A v) :
    Ev (Complex.I • momOp v - scalarOp (halfDiv v) = diffOp (I := I) v) := by
  filter_upwards [h.mom_eq (I := I)] with _ he
  rw [he, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact add_sub_cancel_right _ _

variable [BaseAPI] [Coefficient] [ShiftAlgebra]

theorem scalar_mat (h : Coeff b A M) (hf : Coeff b B f) :
    Short false d b A m .F .F (scalarOp f ⊚ matrixOp M - matrixOp M ⊚ scalarOp f) := by
  apply Short.zero.congr
  filter_upwards [hf.left_scalarOp h, h.right_scalarOp hf] with _ h₁ h₂
  rw [h₁, h₂, sub_self]

variable [Physical] [RoughCore.Vector] [ShiftGenerators]

theorem short_mat (h : Coeff b A M) : Short false d b A 0 .F .F (matrixOp M) := by
  induction d generalizing M with
  | zero => exact .base h.shift_matrixOp
  | succ d ih =>
    apply Short.step h.shift_matrixOp
    intro p hp
    cases p with
    | scalar _ => exact scalar_mat h hp
    | clock _ => exact scalar_mat h (coeff_clockFn _)
    | vector w =>
      have hw : Coeff b 1 w := hp.1
      have hh : Coeff b A (vfDer w M) := by simpa using hw.der h
      rw [Probe.gain_vector, sub_zero]
      exact (ih hh).phase.congr (hw.mom_comm_matrix h)

theorem smooth_mat (h : Coeff b A M) : Smooth b A 0 (matrixOp M) :=
  Short.all fun hb _ => short_mat (h.mono_budget hb)

variable [Operations]

theorem smooth_scalar (h : Coeff b A f) : Smooth (I := I) b A 0 (scalarOp f) :=
  smooth_mat h.scalarMat

theorem scalar_mom (h : Coeff b A v) (hf : Coeff b B f)
    (hd : ∀ a, Coeff b 1 (Ederiv a f)) :
    Short (I := I) false d b A 0 .F .F (scalarOp f ⊚ momOp v - momOp v ⊚ scalarOp f) := by
  have hv : Coeff b A (vfDer v f) := by
    change Coeff b A (fun p => ∑ a, v p a • Ederiv a f p)
    exact Coeff.sum fun a _ => by simpa using (h.apply a).smul (hd a)
  have hh : Short (I := I) false d b A 0 .F .F (scalarOp (vfDer v f)) :=
    .cut (smooth_scalar hv)
  apply hh.phase.neg.congr
  filter_upwards [h.mom_comm_scalar (I := I) hf] with _ he
  rw [← he, neg_sub]

theorem short_mom (h : Coeff b A v) : Short (I := I) false d b A 1 .F .F (momOp v) := by
  induction d generalizing v with
  | zero => exact .base h.shift_momOp
  | succ d ih =>
    apply Short.step h.shift_momOp
    intro p hp
    cases p with
    | scalar _ =>
      rw [Probe.gain_scalar, sub_self]
      exact scalar_mom h hp (Coeff.ederiv hp)
    | clock _ =>
      rw [Probe.gain_clock, sub_self]
      exact scalar_mom h (coeff_clockFn _) (coeff_ederiv_clockFn _)
    | vector w =>
      have hw : Coeff b 1 w := hp.1
      have hh : Coeff b A (vfBracket w v) := by simpa using hw.bracket h
      rw [Probe.gain_vector, sub_zero]
      exact (ih hh).phase.congr (hw.mom_comm h)

theorem smooth_mom (h : Coeff b A v) : Smooth (I := I) b A 1 (momOp v) :=
  Short.all fun hb _ => short_mom (h.mono_budget hb)

variable [Filtration]

theorem smooth_diff (h : Coeff b A v) : Smooth (I := I) b A 1 (diffOp v) := by
  have hh : Smooth (I := I) b A 1 (Complex.I • momOp v) := by
    simpa using (smooth_mom (I := I) h).smul Complex.I
  exact (hh.sub ((smooth_scalar (coeff_halfDiv h)).order zero_le_one)).congr (diff_eq h)

omit [Operations] in
theorem rough_mat (h : Coeff b A M) : Rough b A 0 i i (matrixOp M) := by
  cases i
  · exact (smooth_mat h).rough
  · exact (smooth_mat h).tt le_rfl

theorem rough_scalar (h : Coeff b A f) : Rough (I := I) b A 0 i i (scalarOp f) :=
  rough_mat h.scalarMat

theorem scalar_ready (h : Coeff b A f) : Ready (Conorm (I := I)) Conorm (scalarOp f) :=
  (rough_scalar (i := .T) h).ready

variable [OmegaCore]

theorem mom_ready (h : Coeff b A v) (ht : Ev (IsTangent v)) :
    Ready (Conorm (I := I)) Conorm (momOp v) := by
  obtain ⟨a, f, ha, hf, he⟩ := h.mom_split (I := I) ht
  exact Ready.congr
    ((Ready.sum Conorm.testDom Conorm.testDom
      (fun u _ => (scalar_ready (ha u)).mul (ready_omegaOp u))).add (scalar_ready hf))
    (by filter_upwards [he] with _ he using he.symm)

theorem diff_ready (h : Coeff b A v) (ht : Ev (IsTangent v)) :
    Ready (Conorm (I := I)) Conorm (diffOp v) :=
  (((mom_ready h ht).smul Complex.I).sub (scalar_ready (coeff_halfDiv h))).congr (diff_eq h)

omit [OmegaCore] in
theorem probe_full (h : p.Valid t b) : Ready (Full (I := I)) Full p.op := by
  cases p with
  | vector _ => exact (smooth_mom h.1).ready
  | scalar _ => exact (smooth_scalar h).ready
  | clock _ => exact (smooth_scalar (coeff_clockFn (b := b) _)).ready

theorem probe_rough (h : p.Valid true b) (i : Lane) : Ready (i.dom (I := I)) i.dom p.op := by
  cases i with
  | F => exact probe_full h
  | T =>
    cases p with
    | vector _ => exact mom_ready h.1 (h.2 rfl)
    | scalar _ => exact scalar_ready h
    | clock _ => exact scalar_ready (coeff_clockFn (b := b) _)

end

theorem makeGenerators [BaseAPI] [Coefficient] [Operations] [RoughCore.Vector]
    [Physical] [ShiftAlgebra] [ShiftGenerators] [OmegaCore] [Filtration] :
    Generators where
  smooth_matrixOp := smooth_mat
  smooth_scalarOp := smooth_scalar
  smooth_momOp := smooth_mom
  smooth_diffOp := smooth_diff
  rough_matrixOp := rough_mat
  rough_scalarOp := rough_scalar
  ready_momOp := mom_ready
  ready_diffOp := diff_ready
  ready_full := probe_full
  ready := probe_rough
  frameOp a := (smooth_diff (coeff_frameV a)).congr (.of_forall (diffOp_frameV a))
  omegaOp a := smooth_mom (coeff_omegaV a)
  wallOp := smooth_scalar coeff_z.ofReal

/-! ## Leibniz and inverse rules -/

def Allowed (t : Bool) (i : Lane) : Prop := t = true ∨ i = .F

variable {Y : Hy (COp J K)} {T : Hy (COp I I)}
variable [Fintype I] [Fintype J] [Fintype K]

section

variable [Generators] [HPeriod]

theorem Allowed.ready (hi : Allowed t i) (hp : p.Valid t b) :
    Ready (i.dom (I := I)) i.dom p.op := by
  rcases hi with e | e
  · subst t
    exact hp.ready i
  · subst i
    exact hp.ready_full

variable [ShiftAlgebra]

/-- Leibniz for a truncated number of commutators. The test domains
used to justify associativity need not align with the shift bounds. -/
theorem Short.mul {i' j' r' : Lane}
    (hy : Short t d b A m j r Y) (hx : Short t d b B n i j X)
    (hi : Allowed t i') (hj : Allowed t j') (hr : Allowed t r')
    (ry : Ready j'.dom r'.dom Y) (rx : Ready i'.dom j'.dom X) :
    Short t d b (A * B) (m + n) i r (Y ⊚ X) := by
  induction d generalizing X Y m n with
  | zero => exact .base (hy.shift.mul hx.shift)
  | succ d ih =>
    apply Short.step (hy.shift.mul hx.shift)
    intro p hp
    have h₁ := ih (hy.ad hp) hx.pred (p.ready_ad (hj.ready hp) (hr.ready hp) ry) rx
    have h₂ := ih hy.pred (hx.ad hp) ry (p.ready_ad (hi.ready hp) (hj.ready hp) rx)

    rw [show m - p.gain + n = m + n - p.gain by ring] at h₁
    rw [← add_sub_assoc] at h₂
    exact (h₁.add h₂).congr (p.ad_mul (hi.ready hp) (hj.ready hp) (hr.ready hp) ry rx)

variable [Filtration]

theorem mul_adic (hi : Allowed t i) (hj : Allowed t j) (hr : Allowed t r)
    (hy : Adic t b A m j r Y) (hx : Adic t b B n i j X) :
    Adic t b (A * B) (m + n) i r (Y ⊚ X) :=
  Short.all fun hb _ =>
    (Short.cut (hy.mono_budget hb)).mul (Short.cut (hx.mono_budget hb)) hi hj hr hy.ready hx.ready

theorem pow_adic (hi : Allowed t i) (h : Adic t b A m i i T) (k : ℕ) :
    Adic t b (A ^ k) (k * m) i i (T ^ k) := by
  induction k with
  | zero =>
    simp only [MatOp.pow_zero, Nat.cast_zero, pow_zero, zero_mul]
    exact Adic.one
  | succ k ih =>
    simpa only [MatOp.pow_succ, pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
      using mul_adic hi hi hi h ih

theorem inverse_adic (hi : Allowed t i) {Z : Hy (COp J I)}
    (hx : Adic t b 1 0 i i X) (hz : Shift b 1 0 i i Z) (rz : Ready i.dom i.dom Z)
    (hxz : Ev (X ⊚ Z = 1)) (hzx : Ev (Z ⊚ X = 1)) :
    Adic t b 1 0 i i Z := by
  apply Short.all
  intro c hb d
  induction d with
  | zero => exact .base (hz.mono_budget hb)
  | succ d ih =>
    apply Short.step ih.shift
    intro p hp
    have h := (hx.mono_budget hb).ad hp
    have hh : Short t d c 1 (0 - p.gain) i i (-(Z ⊚ (p.ad X ⊚ Z))) := by
      simpa only [one_mul, zero_add, add_zero] using
        (ih.mul ((Short.cut h).mul ih hi hi hi h.ready rz) hi hi hi rz (h.ready.mul rz)).neg
    apply hh.congr
    filter_upwards [hxz, hzx,
      p.ad_mul (hi.ready hp) (hi.ready hp) (hi.ready hp) hx.ready rz,
      rz.mul_assoc hx.ready (p.ready_ad (hi.ready hp) (hi.ready hp) rz)]
      with _ hxz hzx he ha
    rw [hxz, Probe.ad_one] at he
    rw [eq_neg_of_add_eq_zero_left he.symm, MatOp.mul_neg, ← ha, hzx, MatOp.one_mul, neg_neg]

theorem neumann_adic [Probes] [OmegaCore] [ShiftCriteria] (hi : Allowed t i)
    (h : Adic t b A 0 i i T) (hA : A ≺[b] 1) :
    Adic t b 1 0 i i T.neumann := by
  have hz := h.shift.neumann hA
  refine inverse_adic hi (Adic.one.sub (h.mono hA.bound)) hz ?_
    (h.shift.mul_neumann hA) (h.shift.neumann_mul hA)
  cases i
  · exact hz.ready
  · apply ready_conorm_neumann
    · intro l
      have hl := h.test le_rfl (l.map omegaProbe) (by
        intro g hg
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
        exact valid_omegaProbe _)
      rw [gainWord_omegaProbe, sub_zero] at hl
      exact hl.l2.maps
    · have hhalf := (little_mb h.shift hA 0).half
      simp only [Lane.wt_zero] at hhalf
      exact hhalf.mono fun hh => ⟨_, by norm_num, hh⟩

end

/-! ## Commutators with scaled generators -/

section

variable [Coefficient] [Filtration] [HPeriod]

theorem scalar_comm_adic (hx : Adic t b A m i j X) (h : Coeff b B f) :
    Adic t b (B * A) (m - 1) i j (scalarOp f ⊚ X - X ⊚ scalarOp f) := by
  apply ((hx.ad (p := .scalar (B⁻¹ • f)) h.normalize).rsmul B).congr
  filter_upwards [h.recover] with _ he
  change B • (scalarOp (B⁻¹ • f) ⊚ X - X ⊚ scalarOp (B⁻¹ • f)) = _
  rw [smul_sub, ← MatOp.smul_mul, ← MatOp.mul_smul]
  rw [← LinearMap.map_smul_of_tower, ← LinearMap.map_smul_of_tower, he]

theorem wall_comm_adic [Operations] [RoughCore.Vector] (hx : Adic t b A m i j X) :
    Adic t b A (m - 1) i j (wallOp ⊚ X - X ⊚ wallOp) := by
  simpa only [one_mul, wallOp] using scalar_comm_adic hx coeff_z.ofReal

variable [Physical] [Tangency]

theorem mom_comm_adic (hx : Adic t b A m i j X) (h : Coeff b B v)
    (ht : t = true → Ev (IsTangent v)) :
    Adic t b (B * A) m i j (momOp v ⊚ X - X ⊚ momOp v) := by
  have hp : (Probe.vector (B⁻¹ • v)).Valid t b :=
    ⟨h.normalize, fun he => (ht he).mono (fun hv => hv.smul (fun _ => _))⟩
  have had := (hx.ad hp).rsmul B
  rw [Probe.gain_vector, sub_zero] at had
  apply had.congr
  filter_upwards [h.recover] with _ he
  change B • (momOp (B⁻¹ • v) ⊚ X - X ⊚ momOp (B⁻¹ • v)) = _
  rw [smul_sub, ← MatOp.smul_mul, ← MatOp.mul_smul]
  rw [← momOp_smul, ← momOp_smul, he]

theorem diff_comm_adic [Operations] [RoughCore.Vector]
    (hx : Adic t b A m i j X) (h : Coeff b B v) (ht : t = true → Ev (IsTangent v)) :
    Adic t b (B * A) m i j (diffOp v ⊚ X - X ⊚ diffOp v) := by
  have h₁ := (mom_comm_adic hx h ht).smul Complex.I
  simp only [Complex.norm_I, one_mul] at h₁
  apply (h₁.sub ((scalar_comm_adic hx (coeff_halfDiv h)).order (by linarith))).congr
  filter_upwards [diff_eq (I := I) h, diff_eq (I := J) h] with _ hi hj
  rw [← hi, ← hj, MatOp.sub_mul, MatOp.mul_sub, MatOp.smul_mul, MatOp.mul_smul, smul_sub]
  abel

end

theorem rough_allowed : Allowed true i := .inl rfl
theorem smooth_allowed : Allowed false .F := .inr rfl

section

variable [Coefficient] [Operations] [RoughCore.Vector] [Tangency] [Physical]
variable [Probes] [ShiftAlgebra] [ShiftCriteria] [OmegaCore] [Filtration] [Generators]

theorem makeRoughAlgebra : RoughAlgebra where
  mul := mul_adic rough_allowed rough_allowed rough_allowed
  pow := pow_adic rough_allowed
  neumann := neumann_adic rough_allowed
  comm_momOp hx hv ht := mom_comm_adic hx hv (fun _ => ht)
  comm_diffOp hx hv ht := diff_comm_adic hx hv (fun _ => ht)
  comm_scalarOp := scalar_comm_adic
  comm_wallOp := wall_comm_adic

theorem makeSmoothAlgebra : SmoothAlgebra where
  mul := mul_adic smooth_allowed smooth_allowed smooth_allowed
  pow := pow_adic smooth_allowed
  neumann := neumann_adic smooth_allowed
  comm_momOp hx hv := mom_comm_adic hx hv (by simp)
  comm_diffOp hx hv := diff_comm_adic hx hv (by simp)
  comm_scalarOp := scalar_comm_adic
  comm_wallOp := wall_comm_adic

end

/-! ## Switching with a cutoff

Instead of actually inserting many copies of the cutoff, we use
an inductive bootstrap allowing an error in the cutoff equation.
This allows applying the induction hypothesis even after one probe.
-/

section

variable [ShiftAlgebra] [Filtration] [Generators] [HPeriod]

theorem switch_short (ht : Rough b 1 0 .F .F T) (hs : Shift b 1 0 .T .F T)
    (hx : Rough b A m .F j X)
    (he : Short true d b A m .T j (X - X ⊚ T)) :
    Short true d b A m .T j X := by
  induction d generalizing m X with
  | zero =>
    have h : Shift b A m .T j (X ⊚ T) := by simpa using hx.shift.mul hs
    exact .base (by simpa using he.shift.add h)
  | succ d ih =>
    have lower := ih hx he.pred
    apply Short.step lower.shift
    intro p hp
    apply ih (hx.ad hp)
    have crossed : Short true d b A (m - p.gain) .T j (X ⊚ p.ad T) := by
      have h := (ht.tt le_rfl).ad hp
      simpa only [mul_one, ← add_sub_assoc, add_zero] using
        lower.mul (.cut h) rough_allowed rough_allowed rough_allowed hx.ready (ht.ad hp).ready
    apply ((he.ad hp).add crossed).congr
    filter_upwards [p.ad_mul (hp.ready _) (hp.ready _) (hp.ready _) hx.ready ht.ready] with _ h
    rw [Probe.ad_sub, h]
    abel

theorem switch (hx : Rough b A m .F j X)
    (ht : Rough b 1 0 .F .F T) (hs : Shift b 1 0 .T .F T) (he : Ev (X ⊚ T = X)) :
    Rough b A m .T j X := by
  apply Short.all
  intro c hb d
  apply switch_short (ht.mono_budget hb) (hs.mono_budget hb) (hx.mono_budget hb)
  apply Short.zero.congr
  filter_upwards [he] with _ he using sub_eq_zero.mpr he.symm

end

theorem makeLaneSwitch [ShiftAlgebra] [Filtration] [Generators] : LaneSwitch where
  of_full_source_cut := switch
  of_full_target_cut hx ht hs he := by
    simpa using (switch hx.dag ht.dag hs.dag (by
      filter_upwards [he] with _ he
      rw [← MatOp.dag_mul, he])).dag

/-! ## Contracts -/

public theorem makeRoughAPI [DivisionAPI] [BaseAPI] [LocalGeoAPI] [TimeAPI] : RoughAPI := by
  have := makeCoefficient
  have := makeOperations
  have := makeVector
  have := makeTangency
  have := makePhysical
  have := makeProbes
  have := makeFullDomain
  have := makeShiftAlgebra
  have := makeShiftCriteria
  have := makeShiftGenerators
  have := makeOmegaCore
  have := makeFiltration
  have := makeGenerators
  have := makeRoughAlgebra
  have := makeSmoothAlgebra
  have := makeLaneSwitch
  constructor <;> assumption

public theorem makeSmoothInverseAPI [RoughAPI] : SmoothInverseAPI where
  inverse hx hy := inverse_adic smooth_allowed hx hy hy.ready

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.RoughImpl.makeRoughAPI
  SmoothBranching.ADS.RM.RoughImpl.makeSmoothInverseAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.RoughImpl
