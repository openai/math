module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build.BaseProofTimeNorm
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Time-local operators

Row paths allow exact multiplication and application identities: we first
fix an output coordinate; there are only finitely many intermediate spatial
indices, while summation in time-frequency is just a Parseval pair.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build

set_option autoImplicit false

public section
noncomputable section

section
open Micro MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate

attribute [local instance] scalar eachTheory tL2Theory cSlicing cParseval elementary instant

variable {I J K : Type}

namespace Local

/-! ## Finite spatial rows -/

private theorem sum_by_spatial {f : CField I} {g : SField I}
    (B : Finset (S3.Freq × I))
    (hf : ∀ p : CIdx × I, (p.1.2,p.2) ∉ B → f p = 0)
    (hg : ∀ i, HasSum (fun k => f ((k,i.1),i.2)) (g i)) :
    HasSum f (∑ i ∈ B, g i) := by
  classical
  have h (i) : HasSum (fun p : CIdx × I => if (p.1.2,p.2) = i then f p else 0) (g i) := by
    have hj : Function.Injective (fun k : ℤ => ((k,i.1),i.2)) :=
      fun _ _ h => congrArg (fun p => p.1.1) h
    refine (hj.hasSum_iff ?_).mp ((hg i).congr_fun fun _ => ite_eq_left rfl)
    intro p hp
    exact ite_eq_right fun e => hp ⟨p.1.1, by rw [← e]⟩
  refine (hasSum_sum (s := B) fun i _ => h i).congr_fun fun p => ?_
  by_cases hp : (p.1.2,p.2) ∈ B
  · simp [hp]
  · simp [hf _ hp]

section
variable [Period] {S : ℝ → SOp I J} (h : RowPath S)
include h

private theorem off {j i} (hi : i ∉ (h.finite j).toFinset) (t) : (S t).get j i = 0 :=
  not_ne_iff.mp (fun hn => hi ((h.finite j).mem_toFinset.mpr ⟨_, hn⟩))

private theorem ap_eq (f : ℝ → SField I) (j) :
    (fun t => S t (f t) j) =
      ∑ i ∈ (h.finite j).toFinset, (fun t => (S t).get j i * f t i) :=
  funext fun t => by rw [Finset.sum_apply]; exact row_sum _ _ (fun _ hi => off h hi t) _

theorem mem (j i) {p} : MemLp (fun t => (S t).get j i) p timeVol :=
  memLp_timeVol (h.cont j i)

theorem each {f} (hf : EachL2 f) : EachL2 (fun t => S t (f t)) := by
  intro j
  rw [ap_eq h]
  exact memLp_finsetSum' _ fun i _ => (mem (p := ⊤) h ..).fun_mul (hf i)

theorem ap_cont (x : SField I) (j) : Continuous (fun t => S t x j) := by
  rw [ap_eq h (fun _ => x), Finset.sum_fn]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact (h.cont j i).mul continuous_const

theorem mul {U : ℝ → SOp K I} (g : RowPath U) : RowPath (fun t => S t ⊚ U t) where
  periodic t := by dsimp; rw [h.periodic, g.periodic]
  cont j i := by
    simp only [MatOp.mul_get]
    rw [ap_eq h, Finset.sum_fn]
    refine continuous_finsetSum _ (fun k _ => ?_)
    exact (h.cont j k).mul (g.cont k i)
  finite j := by
    refine (((h.finite j).toFinset).finite_toSet.biUnion (fun k _ => g.finite k)).subset ?_
    rintro i ⟨t,ht⟩
    by_contra hn
    rw [MatOp.mul_get, row_sum _ _ (fun _ hk => off h hk t)] at ht
    refine ht (Finset.sum_eq_zero fun k hk => mul_eq_zero_of_right _ (not_ne_iff.mp fun nz => hn ?_))
    exact mem_iUnion₂.mpr ⟨k,hk,t,nz⟩

variable [Time.Instant]

/-- Parseval in time at a fixed matrix entry. -/
private theorem sum_time (n j i) {g : ℝ → ℂ} (hg : MemLp g 2 timeVol) :
    HasSum (fun k => (instantOp S).get ((n,j.1),j.2) ((k,i.1),i.2) * tcoeff g k)
      (tcoeff (fun t => (S t).get j i * g t) n) := by
  let f := fun t => tmode n t * conj ((S t).get j i)
  have hf : MemLp f 2 timeVol := memLp_timeVol ((contDiff_tmode n).continuous.mul (h.cont j i).star)
  have e : pair (tcoeff f) (tcoeff g) = tcoeff (fun t => (S t).get j i * g t) n := by
    rw [pair_tcoeff hf hg, tcoeff_apply (memLp_one_iff_integrable.mp ((mem (p := 2) h ..).fun_mul hg))]
    simp only [f, map_mul, starRingEnd_self_apply, mul_assoc]
  rw [← e]
  refine ((fits_tcoeff hf).hasSum_pair_one (fits_tcoeff hg)).congr_fun fun k => ?_
  rw [← MatOp.dag_dag (instantOp S), MatOp.dag_get, ← MatOp.col_apply, dag_instantOp, instantOp_col,
    ← fiber_apply k (byTime _) i, fiber_byTime]
  simp only [Pi.smul_apply, smul_eq_mul, MatOp.col_apply, MatOp.dag_get]
  rfl

variable {f : ℝ → SField I} {u : CField I}

private theorem sum (hf : EachL2 f) (q) :
    HasSum (fun p => (instantOp S).get q p * byTime f p)
      (byTime (fun t => S t (f t)) q) := by
  rcases q with ⟨⟨n,l⟩,j⟩
  rw [← fiber_apply n (byTime _) (l,j), fiber_byTime, ap_eq h, map_sum, Finset.sum_apply]
  apply sum_by_spatial
  · intro p hp
    have hz : (fun t => (S t).get (l,j) (p.1.2,p.2)) = 0 := funext (off h hp)
    rw [instantOp_get]
    dsimp only
    rw [hz, map_zero, Pi.zero_apply, mul_zero, zero_mul]
  · intro i
    exact (sum_time h n (l,j) i (hf i)).congr_fun fun k => by
      rw [← fiber_apply k (byTime _) i, fiber_byTime]

theorem ok (hu : Sliceable u) : (instantOp S).AppOK u := by
  rw [← byTime_atTime hu]
  exact fun q => (sum h (each_atTime hu) q).summable

theorem by_time [BaseAPI] (hf : EachL2 f) :
    instantOp S (byTime f) = byTime (fun t => S t (f t)) :=
  funext fun q => ((ok h (sliceable_byTime hf)).hasSum q).unique (sum h hf q)

theorem act [BaseAPI] (hu : Sliceable u) :
    instantOp S u = byTime (fun t => S t (atTime u t)) := by
  rw [← by_time h (each_atTime hu), byTime_atTime hu]

theorem exact_slice [BaseAPI] (hd : ∀ j i, Differentiable ℝ (fun t => (S t).get j i))
    (hu : Sliceable u) (t) :
    atTime (instantOp S u) t = S t (atTime u t) := by
  funext j
  simp only [act h hu, atTime_apply, fiber_byTime]
  rw [ap_eq h, map_sum, map_sum, Finset.sum_apply, row_sum _ _ (fun _ hi => off h hi t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : tcoeff (fun t => atTime u t i) = fun k => fiber k u i :=
    funext fun k => by rw [← fiber_byTime, byTime_atTime hu]
  exact (ttoFn_tcoeff_mul (each_atTime hu i)
    (h.periodic.comp (fun M => M.get j i)) (hd j i) t).trans (by rw [e, atTime_apply]; rfl)

end

section
variable [Period] {S : ℝ → SOp I J} {U : ℝ → SOp K I}

private theorem col (g : ∀ j i, MemLp (fun t => (U t).get j i) 2 timeVol) (l q) :
    EachL2 (fun t => tmode l t • (U t).col q) :=
  fun j => (memLp_timeVol (p := ⊤) (contDiff_tmode l).continuous).fun_mul (g j q)

theorem comp [Time.Instant] [BaseAPI] (h : RowPath S)
    (g : ∀ j i, MemLp (fun t => (U t).get j i) 2 timeVol) :
    (instantOp S).CompOK (instantOp U) ∧
    instantOp S ⊚ instantOp U = instantOp (fun t => S t ⊚ U t) := by
  constructor
  · intro p
    rw [instantOp_col]
    exact ok h (sliceable_byTime (col g _ _))
  · refine MatOp.ext_col fun p => ?_
    rw [MatOp.mul_col, instantOp_col, instantOp_col, by_time h (col g _ _)]
    simp only [MatOp.mul_col, map_smul]

end

/-! ## Spacetime norm characterization

For the lower bound, apply the spacetime bound to a fixed input vector
times an arbitrary measurable cutoff in time.
-/

section
variable [Period]

omit [Period] in
private theorem w_indicator {w : Wt I} (s : Set ℝ) (f : ℝ → Arr I) :
    (fun t => wnorm w (s.indicator f t) ^ 2) =
      s.indicator (fun t => wnorm w (f t) ^ 2) :=
  funext fun t => by by_cases h : t ∈ s <;> simp [h]

private theorem tl_indicator {w : Wt I} {f} (hf : TL2 w f) {s} (hs : MeasurableSet s) :
    TL2 w (s.indicator f) := by
  classical
  refine ⟨fun i => ?_, ?_, by rw [w_indicator]; exact hf.integrable.indicator hs⟩
  · convert (hf.each i).indicator hs using 1
    ext t
    by_cases h : t ∈ s <;> simp [h]
  · filter_upwards [hf.ae] with t ht
    by_cases h : t ∈ s
    · simpa [h]
    · rw [indicator_of_notMem h]
      exact .zero

variable [Time.Instant] [BaseAPI] [Countable I] [Countable J]
  {S : ℝ → SOp I J} (h : RowPath S)
  {w z A} (hb : MBd (spread w) (spread z) (instantOp S) A)
include h hb

private theorem mbd_l2 {f} (hf : TL2 w f) : TL2 z (fun t => S t (f t)) ∧
    (∫ t, wnorm z (S t (f t)) ^ 2 ∂timeVol) ≤ A^2 * ∫ t, wnorm w (f t) ^ 2 ∂timeVol := by
  have hh := hb.ap (fits_byTime hf).self
  rw [by_time h hf.each] at hh
  have ht := (fits_byTime_iff (each h hf.each)).mp hh.fits
  refine ⟨ht, ?_⟩
  rw [← wnorm_byTime_sq ht, ← wnorm_byTime_sq hf, ← mul_pow]
  exact pow_le_pow_left₀ (wnorm_nonneg ..) hh.wnorm_le _

private theorem mbd_ae {f} (hf : TL2 w f) :
    ∀ᵐ t ∂timeVol, Ball z (S t (f t)) (A * wnorm w (f t)) := by
  have ht := (mbd_l2 h hb hf).1
  have le : (fun t => wnorm z (S t (f t))^2) ≤ᵐ[timeVol] fun t => A^2 * wnorm w (f t)^2 := by
    refine ae_le_of_forall_setIntegral_le ht.integrable (hf.integrable.const_mul _) fun s hs _ => ?_
    have hh := (mbd_l2 h hb (tl_indicator hf hs)).2
    have e (t) : S t (s.indicator f t) = s.indicator (fun t => S t (f t)) t := by
      by_cases hx : t ∈ s <;> simp [hx]
    simp only [e] at hh
    rw [integral_const_mul]
    rwa [w_indicator, w_indicator, integral_indicator hs, integral_indicator hs] at hh
  filter_upwards [ht.ae, le] with t ht hh
  rw [← mul_pow] at hh
  exact ht.self.mono (le_of_sq_le_sq hh (mul_nonneg hb.nonneg (wnorm_nonneg ..)))

private theorem slice_bound (t) : MBd w z (S t) A := by
  refine ⟨hb.nonneg, fun {x r} hx => ?_⟩
  have ae : ∀ᵐ t ∂volume, Ball z (S t x) (A * wnorm w x) :=
    time_ae (fun t => by rw [h.periodic]) (mbd_ae h hb (.of_bound continuous_const fun _ _ => hx))
  have hat : Ball z (S t x) (A * wnorm w x) :=
    ((isClosed_ball _ _).preimage (continuous_pi (ap_cont h x))).closure_subset
      (Measure.dense_of_ae ae t)
  exact hat.mono (mul_le_mul_of_nonneg_left hx.wnorm_le hb.nonneg)

omit hb

theorem mbd (w z A) :
    MBd (spread w) (spread z) (instantOp S) A ↔ ∀ t, MBd w z (S t) A := by
  refine ⟨slice_bound h, fun hh => ?_⟩
  have ha := (hh 0).nonneg
  refine ⟨ha, fun {x r} hx => ?_⟩
  have ht := tl2_atTime hx.fits
  rw [act h (sliceable_of_fits hx.fits)]
  refine ball_byTime (each h ht.each) (ht.ae.mono fun t hx => (hh t).ap hx.self) ?_
    (mul_nonneg ha hx.nonneg) ?_
  · simp only [mul_pow]
    exact ht.integrable.const_mul _
  · simp only [mul_pow]
    rw [integral_const_mul, ← wnorm_sq_eq_atTime hx.fits]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wnorm_nonneg ..) hx.wnorm_le _) (sq_nonneg _)

end

end Local

theorem timeRow [BaseAPI] [PeterAPI] : Time.Row where
  const h := ⟨fun _ => rfl, fun _ _ => continuous_const, fun j =>
    (h.row j).subset fun _ ⟨_,ht⟩ => ht⟩
  rowFin h t := .of_row fun j => (h.finite j).subset fun _ hi => ⟨_,hi⟩
  each h _ hf := Local.each h hf
  appOK h _ hu := Local.ok h hu
  ap_byTime h _ hf := Local.by_time h hf
  ap h _ hu := by rw [Local.act h hu]; exact sliceable_byTime (Local.each h (each_atTime hu))
  exact_slice h hd _ hu := Local.exact_slice h hd hu
  slice_ae h _ _ hu := by
    rw [Local.act h hu]
    exact atTime_byTime_ae_per (fun t => by rw [h.periodic, atTime_per])
      (Local.each h (each_atTime hu))
  mbd_iff h _ _ := Local.mbd h
  mbd_one_iff h _ _ := Local.mbd h 1 1
  smul h _ hp hc :=
    { periodic := fun t => by dsimp; rw [hp, h.periodic]
      cont := fun j i => by simp only [MatOp.smul_get]; exact hc.smul (h.cont j i)
      finite := fun j => (h.finite j).subset fun _ ⟨t,ht⟩ => ⟨t,fun h => ht (by
        rw [MatOp.smul_get, h, smul_zero])⟩ }
  mul h g := Local.mul h g
  compOK h g := (Local.comp h g).1
  mul_left h g := (Local.comp h g).2
  mul_eq h g := (Local.comp h (fun j i => Local.mem g j i)).2

attribute [local instance] timeRow

/-! ## Temporal scalar cutoffs -/

section
variable [BaseAPI] [PeterAPI] [Period] {a : ℝ → ℂ}

private theorem cutoff_eq (hc : Continuous a) :
    scalarOp (I := I) (fun x => a x.1) = instantOp (fun t => a t • 1) :=
  scalarOp_time (memLp_one_iff_integrable.mp (memLp_timeVol hc))

private theorem row_cutoff (hp : Function.Periodic a Period.len) (hc : Continuous a) :
    RowPath (I := I) (J := I) (fun t => a t • 1) :=
  (RowPath.const .one).smul hp hc

private theorem cutoff_left (hp : Function.Periodic a Period.len) (hc : Continuous a)
    {S : ℝ → SOp I J} (h : ∀ j i, MemLp (fun t => (S t).get j i) 2 timeVol) :
    scalarOp (fun x => a x.1) ⊚ instantOp S = instantOp (fun t => a t • S t) := by
  rw [cutoff_eq hc, (row_cutoff hp hc).mul_left h]
  simp only [MatOp.smul_mul, MatOp.one_mul]

end

theorem cutoff [BaseAPI] [PeterAPI] : Time.Cutoff where
  scalarOp_time_byTime hp hc _ hf := by
    rw [cutoff_eq hc, (row_cutoff hp hc).ap_byTime hf]
    simp only [MatOp.smul_ap, MatOp.one_ap]
  atTime_scalarOp_time hp hd _ hu t := by
    rw [cutoff_eq hd.continuous, (row_cutoff hp hd.continuous).exact_slice _ hu,
      MatOp.smul_ap, MatOp.one_ap]
    intro j i
    simp only [MatOp.smul_get]
    exact hd.smul (differentiable_const _)
  sliceable_scalarOp_time hp hc _ hu := by rw [cutoff_eq hc]; exact (row_cutoff hp hc).ap hu
  scalarOp_time_instantOp := cutoff_left
  instantOp_scalarOp_time hp hc _ h := by
    apply MatOp.dag_injective
    rw [MatOp.dag_mul, dag_scalarOp, dag_instantOp, dag_instantOp]
    simp only [MatOp.dag_smul]
    exact cutoff_left (hp.comp conj) hc.star fun j i => by
      simp only [MatOp.dag_get]; exact (h _ _).star

attribute [local instance] cutoff

/-! ## Read instantaneous paths from Toeplitz data -/

namespace Local
open scoped Real

section
variable [Period] {X : COp I J} {S : ℝ → SOp I J}

private def v (X : COp I J) (j : S3.Freq × J) (i : S3.Freq × I) : Arr ℤ :=
  (√Period.len : ℂ) • (fun k => (fiberBlock k 0 X).get j i)

omit [Period] in
private theorem finite (hc : X.ColFin) (j i) :
    FinSupp (fun k => (fiberBlock k 0 X).get j i) := by
  simp only [fiberBlock_get]
  exact (hc ((0,i.1),i.2)).reindex (f := fun k => ((k,j.1),j.2))
    (fun _ _ e => congrArg (fun p => p.1.1) e)

private theorem fit (hc : X.ColFin) (j i z) : Fits z (v X j i) :=
  ((finite hc j i).fits z).smul _

private theorem has (hc : X.ColFin) (t j i) :
    HasSum (fun k => tchar k t * (fiberBlock k 0 X).get j i) (ttoFn (v X j i) t) :=
  (hasSum_ttoFn (fit hc j i _) t).congr_fun fun k => by
    rw [v, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (tmode ..), root_mode]

private theorem eq_read (hc : X.ColFin) (j i) :
    (fun t => (readSlice X t).get j i) = ttoFn (v X j i) :=
  funext fun t => (hsum_eq (has hc t j i).summable).trans (has hc t j i).tsum_eq

theorem make (h : TimeToeplitz X) (hr : X.RowFin) (hc : X.ColFin) :
    LocalTime X (readSlice X) where
  periodic t := MatOp.ext fun j i => by
    simp only [show ∀ s, (readSlice X s).get j i = _ from congrFun (eq_read hc j i)]
    exact ttoFn_per _ _
  cont j i := by rw [eq_read hc]; exact continuous_ttoFn (fit hc j i _)
  eq := fiberBlock_ext fun k l => by
    rw [h k l]
    refine MatOp.ext fun j i => ?_
    rw [fiberBlock_get k l, instantOp_get, eq_read hc, tcoeff_ttoFn (fit hc ..),
      v, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ lenRoot_ne]
  rowFin := hr
  colFin := hc

variable (h : LocalTime X S)
include h

private theorem entry (j i) : (fun t => (S t).get j i) = ttoFn (v X j i) := by
  have e : v X j i = tcoeff (fun t => (S t).get j i) := by
    funext k
    rw [v, Pi.smul_apply, smul_eq_mul, h.eq, fiberBlock_get, instantOp_get,
      mul_inv_cancel_left₀ lenRoot_ne]
    simp only [sub_zero]
  rw [e, ttoFn_tcoeff _ (h.cont j i)]
  exact h.periodic.comp (fun M => M.get j i)

theorem read : readSlice X = S :=
  funext fun _ => MatOp.ext fun j i => congrFun ((eq_read h.colFin j i).trans (entry h j i).symm) _

theorem sum_entry (t j i) :
    HasSum (fun k => tchar k t * (fiberBlock k 0 X).get j i) ((S t).get j i) := by
  simpa only [← entry h] using has h.colFin t j i

theorem eq_entry (t j i) (B : Finset ℤ) (hb : ∀ k, (fiberBlock k 0 X).get j i ≠ 0 → k ∈ B) :
    (S t).get j i = ∑ k ∈ B, tchar k t * (fiberBlock k 0 X).get j i :=
  (sum_entry h t j i).unique (hasSum_sum_of_ne_finset_zero fun k hk =>
    mul_eq_zero_of_right _ (not_ne_iff.mp (mt (hb k) hk)))

theorem contDiff (j i) : ContDiff ℝ ∞ (fun t => (S t).get j i) := by
  have hf := finite h.colFin j i
  simp only [eq_entry h _ j i hf.finset (fun k h => by_contra fun hk => h (hf.zero_off k hk))]
  exact ContDiff.sum fun k _ => (contDiff_tchar k).mul contDiff_const

theorem support (j i) :
    (∃ t, (S t).get j i ≠ 0) ↔ ∃ k, (fiberBlock k 0 X).get j i ≠ 0 := by
  apply not_iff_not.mp
  push Not
  constructor
  · intro hz k
    rw [h.eq, fiberBlock_get, instantOp_get, show (fun t => (S t).get j i) = 0 from funext hz,
      map_zero, Pi.zero_apply, mul_zero]
  · intro hz t
    simpa using eq_entry h t j i ∅ (fun k hk => (hk (hz k)).elim)

theorem finite_col (i) : {j | ∃ t, (S t).get j i ≠ 0}.Finite := by
  refine ((h.colFin ((0,i.1),i.2)).image (fun p => (p.1.2,p.2))).subset ?_
  intro j hj
  obtain ⟨k,hk⟩ := (support h j i).mp hj
  rw [fiberBlock_get] at hk
  exact ⟨((k,j.1),j.2), hk, rfl⟩

theorem row : RowPath S where
  periodic := h.periodic
  cont := h.cont
  finite j := by
    refine ((h.rowFin.row ((0,j.1),j.2)).image (fun p => (p.1.2,p.2))).subset ?_
    intro i hi
    obtain ⟨k,hk⟩ := (support h j i).mp hi
    have e := h.toeplitz 0 (-k)
    rw [zero_sub, neg_neg] at e
    rw [← e, fiberBlock_get] at hk
    exact ⟨((-k,i.1),i.2), hk, rfl⟩

end

section
variable [Period] {X : COp I J} {S : ℝ → SOp I J} (h : LocalTime X S)

theorem zero : LocalTime (0 : COp I J) 0 :=
  ⟨fun _ => rfl, fun _ _ => continuous_const, (map_zero _).symm, .zero, .zero⟩

include h

theorem smul (c : ℂ) : LocalTime (c • X) (c • S) :=
  ⟨h.periodic.comp (c • ·),
   fun j i => by simp only [Pi.smul_apply, MatOp.smul_get]; exact (h.cont j i).const_smul c,
   by rw [map_smul, ← h.eq],
   h.rowFin.smul c, h.colFin.smul c⟩

theorem neg : LocalTime (-X) (-S) := by simpa using smul h (-1)

theorem add {Y T} (g : LocalTime Y T) : LocalTime (X + Y) (S + T) :=
  ⟨h.periodic.add g.periodic, fun j i => (h.cont j i).add (g.cont j i),
   by rw [map_add, ← h.eq, ← g.eq],
   h.rowFin.add g.rowFin, h.colFin.add g.colFin⟩

variable [BaseAPI] [PeterAPI]

theorem mbd_local [Countable I] [Countable J] (w z A) :
    MBd (spread w) (spread z) X A ↔ ∀ t, MBd w z (S t) A := by
  rw [h.eq]; exact (row h).mbd_iff ..

omit h in
theorem const {T : SOp I J} (hr : T.RowFin) (hc : T.ColFin) :
    LocalTime (fiberOp fun _ => T) (fun _ => T) :=
  ⟨fun _ => rfl, fun _ _ => continuous_const, (instantOp_const T).symm,
   rowFin_fiberOp.mpr (fun _ => hr), colFin_fiberOp.mpr (fun _ => hc)⟩

theorem diff : LocalTime (frameOp 0 ⊚ X - X ⊚ frameOp 0) (pathDiff S) := by
  have hd (j i) := (contDiff h j i).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  refine ⟨fun t => MatOp.ext fun j i => ?_, fun j i => (hd j i).continuous_deriv_one,
    by rw [h.eq, comm_frameOp_zero_instantOp h.periodic hd],
    .sub ((rowFin_frameOp 0).mul h.rowFin) (h.rowFin.mul (rowFin_frameOp 0)),
    .sub ((colFin_frameOp 0).mul h.colFin) (h.colFin.mul (colFin_frameOp 0))⟩
  have d := (hd j i).differentiable (by simp)
  have e := (d _).hasDerivAt.scomp t ((hasDerivAt_id' t).add_const Period.len)
  simp only [Function.comp_def, h.periodic _, one_smul] at e
  exact e.deriv.symm

theorem shift (a) : LocalTime (shiftOp a ⊚ X ⊚ shiftOp (-a)) (fun t => S (t+a)) where
  periodic t := by dsimp; rw [add_right_comm, h.periodic]
  cont j i := (h.cont j i).comp (continuous_id.add continuous_const)
  eq := by
    have hr : (shiftOp (I := J) a).RowFin := .diag _
    have hc : (shiftOp (I := I) (-a)).ColFin := .diag _
    rw [← hr.mul_assoc, h.eq, shiftOp_instantOp h.periodic h.cont, hc.mul_assoc,
      ← shiftOp_add, add_neg_cancel, shiftOp_zero, MatOp.mul_one]
  rowFin := .mul (.diag _) (h.rowFin.mul (.diag _))
  colFin := .mul (.diag _) (h.colFin.mul (.diag _))

end

end Local

theorem timeLocal [BaseAPI] [PeterAPI] : Time.LocalTheory where
  row := Local.row
  finite_col := Local.finite_col
  slice_colFin h t i := (Local.finite_col h i).subset fun _ hj => ⟨_,hj⟩
  slice_rowFin h := (Local.row h).rowFin
  contDiff := Local.contDiff
  ap h _ hu := by rw [h.eq]; exact (Local.row h).ap hu
  exact_slice h _ hu t := by
    rw [h.eq]
    exact (Local.row h).exact_slice (fun j i => (Local.contDiff h j i).differentiable (by simp)) hu t
  ap_byTime h _ hf := by rw [h.eq]; exact (Local.row h).ap_byTime hf
  dag h := ⟨h.periodic.comp MatOp.dag,
    fun j i => by simp only [MatOp.dag_get]; exact (h.cont i j).star,
    by rw [h.eq, dag_instantOp],
    h.colFin.dag, h.rowFin.dag⟩
  bar h := ⟨h.periodic.comp sbarMat,
    fun j i => by
      simp only [sbarMat, Signed.bars_get]
      exact continuous_const.mul (h.cont ..).star,
    by rw [h.eq, barMat_instantOp],
    Signed.bars_rowFin _ _ h.rowFin, Signed.bars_colFin _ _ h.colFin⟩
  mul h _ _ _ g :=
    let hr := (Local.row h).mul (Local.row g)
    ⟨hr.periodic, hr.cont, by rw [h.eq, g.eq]; exact (Local.row h).mul_eq (Local.row g),
     h.rowFin.mul g.rowFin, h.colFin.mul g.colFin⟩
  smul := Local.smul
  neg := Local.neg
  add := Local.add
  sub h _ _ g := by simp only [sub_eq_add_neg]; exact Local.add h (Local.neg g)
  diff h := Local.diff h
  shift h := Local.shift h
  comm_scalar h _ hp hc := by
    rw [h.eq, instantOp_scalarOp_time hp hc (fun j i => memLp_timeVol (h.cont j i)),
      scalarOp_time_instantOp hp hc (fun j i => memLp_timeVol (h.cont j i))]
  read := Local.read
  iff_eq h _ _ g :=
    ⟨fun e => by rw [← Local.read h, ← Local.read g, e]; exact fun _ => rfl,
     fun e => by rw [h.eq, g.eq, funext e]⟩
  support := Local.support
  hasSum := Local.sum_entry
  eq_sum := Local.eq_entry
  mbd_iff h _ _ := Local.mbd_local h
  mbd_one_iff h _ _ := Local.mbd_local h 1 1
  mbd_spat_iff h _ _ r s := Local.mbd_local h (spat r) (spat s)
  localTime := Local.make
  timeToeplitz_iff := toeplitz_iff
  const := Local.const
  zero := Local.zero
  sum s _ _ h := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Local.zero
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact Local.add (h a (Finset.mem_insert_self ..)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
  one {_ _} := by rw [← fiberOp_one]; exact Local.const .one .one
  localTime_frameOp_succ i := by
    rw [frameOp_succ]
    exact Local.const (rowFin_sframeOp _) (colFin_sframeOp _)
  localTime_mirrorOp := Local.const rowFin_smirrorOp colFin_smirrorOp
  localTime_oppositeOp := Local.const (.diag _) (.diag _)
  localTime_tchar {i _} k :=
    let hc := (contDiff_tchar k).continuous
    let h := row_cutoff (I := i) (periodic_tchar k) hc
    ⟨h.periodic, h.cont, cutoff_eq hc, rowFin_scalarOp_tchar k, colFin_scalarOp_tchar k⟩

/-! ## Time API -/

theorem buildTime [BaseAPI] [PeterAPI] : TimeAPI where
  scalar := scalar
  eachTheory := eachTheory
  tL2Theory := tL2Theory
  reassoc := reassoc
  tSlicing := tSlicing
  cSlicing := cSlicing
  tParseval := tParseval
  cParseval := cParseval
  tEval := tEval
  cEval := cEval
  timeDeriv := timeDerivTheory
  tDeriv := tDeriv
  cDeriv := cDeriv
  joint := joint
  physical := physical
  band := band
  elementary := elementary
  instant := instant
  row := timeRow
  cutoff := cutoff
  localTheory := timeLocal

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Build.buildTime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build
