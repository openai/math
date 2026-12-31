module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughInverse

/-!
# Stationary algebra and inversion criterion

Proof of the `StationAPI` contract; compare ADS “Free waves and the regular part of the inverse” (in particular the
order-zero inversion of an elliptic normal operator).

Our criterion starts from a stationary selfadjoint family, a one-sided
parametrix uniform over all periods, and absence of exact smooth kernel.
This is enough to recover uniform smooth estimates for the inverse, within
the same Beals-type calculus. We first prove an estimate with one order
gain, use weak compactness to pass from kernel to almost-kernel control
via the continuous-frequency fibers, and construct the fiber inverses as
geometric series. Stationarity of the inverse (including continuity)
again uses weak compactness; operator regularity follows by bootstrapping
the parametrix estimate and using inverse commutators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra Filter
open scoped ContDiff Topology

namespace StationProof

variable {I J K : Type} {m n : ℝ}

lemma uniform {P : [Period] → ℝ → Prop}
    (mon : ∀ [Period] {a b : ℝ}, a ≤ b → P a → P b)
    (h : ∀ [HPeriod], ∃ C : ℝ, 0 < C ∧ Ev (P C)) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period], P C := by
  by_contra! hn
  choose p hp using fun n : ℕ => hn (n + 1) (by positivity)
  let : HPeriod := ⟨p UIdx.index⟩
  obtain ⟨C, _, hb⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hb' : Ev False := by
    filter_upwards [hb, ev_index n] with i hC hi
    exact hp _ (mon ((hn.trans_le (Nat.cast_le.mpr hi)).le.trans (le_add_of_nonneg_right
      zero_le_one)) hC)
  exact ev_const.mp hb'

lemma standard_bound {w : Hy (Wt I)} {z : Hy (Wt J)} {T : Hy (MatOp I J)}
    (h : OMB .base w z T 1) : ∃ C : ℝ, 0 < C ∧ Ev (MBd w z T C) := by
  obtain ⟨B, hB, _, hb⟩ := h.out
  obtain ⟨C, hC, hc⟩ := Budget.bound_base.mp hB
  refine ⟨C, hC, ?_⟩
  simp only [abs_one, mul_one] at hb hc
  filter_upwards [hb, hc] with i hb hc using hb.mono ((le_abs_self _).trans hc)

lemma uniform_station [RoughAPI] [Fintype I] [Fintype J] {T : PerOp I J}
    (h : Station m T) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Period], MBd (full (s + m)) (full s) T C :=
  uniform (fun le hb => hb.mono le) (fun [_] => standard_bound (h.smooth.shift.bound s))

/-! ### Fibers -/

structure Family (m : ℝ) (f : ℝ → SOp I J) : Prop where
  cont q p : Continuous (fun t => (f t).get q p)
  bound (s : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t, MBd (slice t (s + m)) (slice t s) (f t) C

lemma family_station [BaseAPI] [RoughAPI] [Fintype I] [Fintype J] {T : PerOp I J}
    (h : Station m T) :
    ∃ f, Family m f ∧ ∀ [Period], T = fiberOp fun k => f (tau k) := by
  obtain ⟨f, c, e⟩ := h.coherent
  refine ⟨f, ⟨c, fun s => ?_⟩, e⟩
  obtain ⟨C, hC, hb⟩ := uniform_station h s
  refine ⟨C, hC, fun t => ?_⟩
  obtain ⟨r, k, rfl⟩ := exists_tau t
  have hbr := @hb r
  change ∀ [Period], T = _ at e
  rw [e, mbd_full_fiberOp_iff] at hbr
  exact hbr k

namespace Family

variable {f : ℝ → SOp I J}

lemma dag (hf : Family m f) : Family m (fun t => (f t)†) where
  cont q p := by
    simp only [MatOp.dag_get]
    exact (hf.cont p q).star
  bound s := by
    obtain ⟨C, hC, h⟩ := hf.bound (-(s + m))
    rw [show -(s + m) + m = -s by ring] at h
    exact ⟨C, hC, fun t => by simpa only [SobWt.neg, inv_inv] using (h t).dag⟩

lemma tendsto_col (hf : Family m f) (t : ℝ) (p) :
    Tendsto (fun s => (f s).col p) (𝓝 t) (𝓝 ((f t).col p)) := by
  apply tendsto_pi_nhds.mpr
  intro q
  simpa only [MatOp.col_apply] using (hf.cont q p).tendsto t

lemma ball_col (hf : Family m f) (t : ℝ) (p) {s : ℝ} (hs : 0 ≤ s) :
    ∃ R : ℝ, ∀ᶠ u in 𝓝 t, Ball (spat s) ((f u).col p) R := by
  obtain ⟨C, _, hb⟩ := hf.bound s
  have hc : Continuous (fun u => C * slice u (s + m) p) := by
    simp only [slice_apply]
    refine continuous_const.mul (Continuous.rpow_const ?_ (fun u => .inl (lamAt_pos ..).ne'))
    unfold lamAt
    fun_prop
  obtain ⟨R, hR⟩ := exists_gt (C * slice t (s + m) p)
  refine ⟨R, ?_⟩
  filter_upwards [(hc.tendsto t).eventually (gt_mem_nhds hR)] with u hu
  exact (((hb u).col p).mono (le_of_lt hu)).wmono (spat_le_slice u hs)

lemma tendsto_ap [BaseAPI] [Finite I] {α : Type*} {l : Filter α}
    (hf : Family m f) {g : α → ℝ} {t : ℝ} (hg : Tendsto g l (𝓝 t))
    {x : α → SField I} {y : SField I} (hx : Tendsto x l (𝓝 y)) {R : ℝ}
    (hb : ∀ᶠ a in l, Ball 1 (x a) R) :
    Tendsto (fun a => f (g a) (x a)) l (𝓝 (f t y)) := by
  refine tendsto_pi_nhds.mpr fun q => ?_
  simp only [MatOp.ap_eq]
  obtain ⟨S, hb'⟩ := hf.dag.ball_col t q zero_le_one
  apply WTendsto.pair_weak _ _ hx hb
  · simpa only [SobWt.zero, inv_one, Function.comp_def] using (compactWt_spat zero_lt_one).tendsto
      ((hf.dag.tendsto_col t q).comp hg) (hg.eventually hb')
  · obtain ⟨_, h⟩ := hf.dag.ball_col t q (le_refl 0)
    simpa only [SobWt.zero, inv_one] using h.self_of_nhds.fits

lemma cont_mul [BaseAPI] [Finite I] (hf : Family m f) {g : ℝ → SOp K I} (hg : Family n g)
    (q p) : Continuous (fun t => (f t ⊚ g t).get q p) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨R, h⟩ := hg.ball_col t p (le_refl 0)
  rw [SobWt.zero] at h
  simp only [MatOp.mul_get]
  exact tendsto_pi_nhds.mp (hf.tendsto_ap tendsto_id (hg.tendsto_col t p) h) q

end Family

lemma mul [RoughAPI] [BaseAPI] [Fintype I] [Fintype J] [Fintype K]
    {S : PerOp J K} {T : PerOp I J} (hs : Station m S) (ht : Station n T) :
    Station (m + n) (S ⊚ T) where
  smooth := by
    intro r
    simpa only [mul_one] using hs.smooth.mul ht.smooth
  coherent := by
    obtain ⟨f, hf, ef⟩ := family_station hs
    obtain ⟨g, hg, eg⟩ := family_station ht
    obtain ⟨_, _, hmb⟩ := hf.bound 0
    obtain ⟨_, _, hnb⟩ := hg.bound (0 + m)
    refine ⟨_, hf.cont_mul hg, ?_⟩
    intro r
    change ∀ [Period], S = _ at ef
    change ∀ [Period], T = _ at eg
    change S ⊚ T = _
    rw [ef, eg]
    exact fiberOp_mul_fiberOp (fun k => .of_mmaps (hmb _).maps (hnb _).maps)

/-! ### Elliptic regularity -/

/-- A uniform estimate with gain from order `l` to order `s`. -/
def Gain (T : PerOp I I) (l s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ [Period] {x} {r R}, Ball (full l) x r → Ball (full s) (T x) R →
    Ball (full s) x (C * (r + R))

lemma gain_one [RoughAPI] [Fintype I] {T : PerOp I I} (h : Station 0 T)
    (hell : ∀ [HPeriod], ∃ L : Hy (COp I I), Smooth .base 1 0 L ∧
      Smooth .base 1 (-1) (1 - L ⊚ T))
    (s : ℝ) : Gain T (s - 1) s := by
  apply uniform
  · intro _ a b le h x r R hx hy
    exact (h hx hy).mono (mul_le_mul_of_nonneg_right le (add_nonneg hx.nonneg hy.nonneg))
  intro _
  obtain ⟨L, hL, hK⟩ := hell
  obtain ⟨C, hC, hb⟩ := standard_bound (hL.shift.bound s)
  obtain ⟨D, _, hd⟩ := standard_bound (hK.shift.bound s)
  obtain ⟨_, _, hb'⟩ := standard_bound (hL.shift.bound (s - 1))
  obtain ⟨_, _, ht⟩ := standard_bound (h.smooth.shift.bound (s - 1))
  simp only [add_zero] at hb hb' ht
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
  filter_upwards [hb, hd, hb', ht] with i hb hd hb' ht
  intro x r R hx hy
  have hz := ((hd.mono (le_max_right C D)).ap hx).add ((hb.mono (le_max_left C D)).ap hy)
  rw [MatOp.sub_ap, MatOp.one_ap, hb'.maps.mul_ap ht.maps hx.fits,
    sub_add_cancel, ← mul_add] at hz
  exact hz

lemma gain_all {T : PerOp I I} (g : ∀ s, Gain T (s - 1) s) (s : ℝ) : Gain T 0 s := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero] at hn
    refine ⟨1, one_pos, ?_⟩
    intro _ x r R hx hy
    rw [one_mul]
    exact (hx.wmono (full.mono hn)).mono (le_add_of_nonneg_right hy.nonneg)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨C, hC, k⟩ := ih (s - 1) (by linarith)
    obtain ⟨D, hD, l⟩ := g s
    refine ⟨D * (C + 1), by positivity, ?_⟩
    intro _ x r R hx hy
    refine (l (k hx (hy.wmono (full.mono (sub_le_self _ zero_le_one)))) hy).mono ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.nonneg]) hD.le

/-- Fiber-level consequences for a selfadjoint order-zero family. -/
structure Regular (f : ℝ → SOp I I) : Prop extends Family 0 f where
  herm (t) : (f t)† = f t
  inj (t) {x} : Fits 1 x → f t x = 0 → x = 0
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) {x r R}, Fits 1 x →
    Ball (slice t (-1)) x r → Ball 1 (f t x) R → Ball 1 x (C * (r + R))

lemma Family.l2 {f : ℝ → SOp I I} (hf : Family 0 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, MBd 1 1 (f t) C := by
  simpa using hf.bound 0

lemma regular [BaseAPI] {T : PerOp I I} (g : ∀ s, Gain T (s - 1) s)
    (hd : ∀ [Period], T† = T)
    (hinj : ∀ [Period] (x : CField I), (∀ s, Fits (full s) x) → T x = 0 → x = 0)
    {f : ℝ → SOp I I} (hf : Family 0 f)
    (e : ∀ [Period], T = fiberOp fun k => f (tau k)) : Regular f := by
  obtain ⟨_, _, hb⟩ := hf.l2
  have ap [Period] (k) {x} (hx : Fits 1 x) :
      T (inject k x) = inject k (f (tau k) x) := by
    rw [e]
    exact fiberOp_inject (.of_mmaps (hb _).maps hx)
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨p, k, rfl⟩ := exists_tau t
    have eq := @hd p
    rw [e, dag_fiberOp] at eq
    exact congrFun (fiberOp_injective eq) k
  · intro t x hx hfx
    obtain ⟨p, k, rfl⟩ := exists_tau t
    have hz : T (inject k x) = 0 := by rw [ap k hx, hfx, map_zero]
    have hx' : Fits (full 0) (inject k x) := fits_inject.mpr (by simpa)
    have hix : inject k x = 0 := by
      refine hinj _ (fun s => ?_) hz
      obtain ⟨_, _, l⟩ := gain_all g s
      exact (l (R := 0) hx'.self (by rw [hz]; exact .zero)).fits
    rw [← fiber_inject k x, hix, map_zero]
  · obtain ⟨C, hC, l⟩ := g 0
    simp only [zero_sub, SobWt.zero] at l
    refine ⟨C, hC, ?_⟩
    intro t x r R hx hb hy
    obtain ⟨p, k, rfl⟩ := exists_tau t
    have hix : Ball 1 (inject k x) (C * (r + R)) := by
      refine l (ball_inject.mpr hb) ?_
      rw [ap k hx]
      exact ball_inject.mpr hy
    exact ball_inject.mp hix

namespace Regular
variable {f : ℝ → SOp I I}

/-- No almost-kernel anywhere on the frequency line. Large temporal
frequencies are ruled out by the one-order gain; on bounded intervals
pass to a weak limit, which is strong in negative order. -/
lemma gap [BaseAPI] [Finite I] (h : Regular f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t x, Ball 1 x 1 → Ball 1 (f t x) ε → Ball 1 x (1 / 2) := by
  obtain ⟨C, c, l⟩ := h.estimate
  let δ := (4 * C)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  by_contra! hn
  choose t x hx hy hz using fun n : ℕ => hn (min δ (1 / (n + 1))) (by positivity)
  have bad (n) (hw : Ball (slice (t n) (-1)) (x n) δ) : False := by
    apply hz n
    have hz := l _ (hx n).fits hw ((hy n).mono (min_le_left ..))
    rwa [show C * (δ + δ) = 1 / 2 by unfold δ; field_simp; ring] at hz
  have ht (n) : t n ∈ Set.Icc (-δ⁻¹) δ⁻¹ := by
    apply abs_le.mp
    by_contra! hn
    apply bad n
    rw [← mul_one δ]
    apply (hx n).wmono_mul hδ.le
    intro i
    have hi : |t n| ≤ lamAt (t n) i.1 :=
      le_of_sq_le_sq (by rw [sq_abs, lamAt_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) (lamAt_pos ..).le
    simp only [slice_apply, Real.rpow_neg_one]
    simpa using (one_div_le_one_div_of_le (inv_pos.mpr hδ) (hn.le.trans hi))
  obtain ⟨⟨s, y⟩, ⟨_, hy0⟩, k, hk, he⟩ :=
    (isCompact_Icc.prod (isCompact_ball _ _)).tendsto_subseq (x := fun n => (t n, x n))
      (fun n => ⟨ht n, hx n⟩)
  change Ball 1 y 1 at hy0
  have hb : ∀ᶠ n in atTop, Ball 1 (x (k n)) 1 := .of_forall fun _ => hx _
  have ht : Tendsto (t ∘ k) atTop (𝓝 s) := (continuous_fst.tendsto _).comp he
  have hx' : Tendsto (x ∘ k) atTop (𝓝 y) := (continuous_snd.tendsto _).comp he
  have hz := h.toFamily.tendsto_ap ht hx' hb
  have eq : y = 0 := h.inj s hy0.fits (Ball.eq_zero (w := 1) (Ball.of_tendsto₂ hz
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop)
    (.of_forall fun n => (hy _).mono (min_le_right ..))))
  subst y
  have hw : CompactWt 1 (spat (I := I) (-1)) := by
    rw [← spat.zero]
    exact compactWt_spat (by norm_num)
  obtain ⟨n, hs⟩ := (hw.tendsto hx' hb δ hδ).exists
  rw [sub_zero] at hs
  apply bad (k n)
  apply hs.wmono
  intro i
  rw [slice_apply, spat_apply, Real.rpow_neg_one, Real.rpow_neg_one]
  exact inv_anti₀ (slam_pos _) (slam_le_lamAt ..)

lemma contraction {A : MatOp I I} (h : MBd 1 1 A 1) (hd : A† = A)
    {c : ℝ} (hc : 0 < c) (gap : ∀ x, Ball 1 x 1 → Ball 1 (A x) c → Ball 1 x (1 / 2)) :
    MBd 1 1 (1 - A ⊚ A) (Real.sqrt (max (1 / 4) (1 - c ^ 2))) := by
  apply MBd.of_test
  intro x _ hx
  have hy := (h.ap hx).fits
  have hz := h.ap hy.self
  rw [MatOp.sub_ap, MatOp.one_ap, h.maps.mul_ap h.maps hx.fits, (hx.fits.sub hz.fits).ball_iff]
  apply Real.le_sqrt_of_sq_le
  rw [hx.fits.wnorm_sub_sq hz.fits, wpair_one, h.maps.law hy (by simpa using hx.fits), hd,
    hy.pair_self, Complex.ofReal_re]
  rw [one_mul] at hz
  have hzy := pow_le_pow_left₀ (wnorm_nonneg ..) hz.wnorm_le 2
  by_cases k : Ball 1 (A x) c
  · refine le_trans ?_ (le_max_left ..)
    have := pow_le_pow_left₀ (wnorm_nonneg ..) (gap x hx k).wnorm_le 2
    linarith [sq_nonneg (wnorm 1 (A x))]
  · refine le_trans ?_ (le_max_right ..)
    rw [hy.ball_iff, not_le] at k
    linarith [pow_le_pow_left₀ hc.le k.le 2, pow_le_pow_left₀ (wnorm_nonneg ..) hx.wnorm_le 2]

lemma right_inverse [BaseAPI] [Finite I] (h : Regular f) :
    ∃ g : ℝ → SOp I I, (∃ B : ℝ, ∀ t, MBd 1 1 (g t) B) ∧ ∀ t, f t ⊚ g t = 1 := by
  obtain ⟨ε, hε, gap⟩ := h.gap
  obtain ⟨C, hC, b⟩ := h.toFamily.l2
  let A t := C⁻¹ • f t
  let c := ε / C
  have a (t) : MBd 1 1 (A t) 1 := by
    simpa [abs_of_pos hC, hC.ne'] using (b t).rsmul C⁻¹
  let r := Real.sqrt (max (1 / 4) (1 - c ^ 2))
  let E t := 1 - A t ⊚ A t
  have hc : 0 < c := div_pos hε hC
  have e (t) : MBd 1 1 (E t) r := by
    refine contraction (a t) (by rw [MatOp.dag_rsmul, h.herm]) hc fun x hx hy => gap t x hx ?_
    unfold c A at hy
    rw [MatOp.smul_ap] at hy
    simpa only [smul_smul, mul_inv_cancel₀ hC.ne', one_smul,
      abs_of_pos hC, mul_div_cancel₀ _ hC.ne'] using hy.rsmul C
  have hr : r < 1 := Real.sqrt_lt' one_pos |>.mpr (max_lt (by norm_num) (by nlinarith))
  refine ⟨fun t => C⁻¹ • (A t ⊚ (E t).neumann),
    ⟨_, fun t => ((a t).mul ((e t).neumann hr)).rsmul C⁻¹⟩, fun t => ?_⟩
  rw [MatOp.mul_smul, ← MatOp.smul_mul]
  rw [← (a t).maps.mul_assoc (a t).maps ((e t).neumann hr).maps,
    show A t ⊚ A t = 1 - E t from (sub_sub_cancel _ _).symm]
  exact (e t).mul_neumann hr

lemma cont_inverse [BaseAPI] [Finite I] (h : Regular f) {g : ℝ → SOp I I}
    {B} (b : ∀ t, MBd 1 1 (g t) B) (e : ∀ t, f t ⊚ g t = 1)
    (q p) : Continuous fun t => (g t).get q p := by
  have k (t) : f t ((g t).col p) = (1 : SOp I I).col p := by rw [← MatOp.mul_col, e]
  refine continuous_iff_continuousAt.mpr fun t => tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨y, hy, j, hj, ht⟩ := (isCompact_ball _ _).tendsto_subseq (x := fun n => (g (s n)).col p)
    (fun n => (b _).col p)
  change Ball 1 y _ at hy
  have e' : f t y = f t ((g t).col p) := by
    refine tendsto_nhds_unique (h.toFamily.tendsto_ap (hs.comp hj.tendsto_atTop) ht
      (.of_forall fun _ => (b _).col p)) ?_
    rw [k]
    exact tendsto_const_nhds.congr (fun n => (k _).symm)
  have : y = (g t).col p := sub_eq_zero.mp (h.inj t (hy.fits.sub ((b t).col p).fits)
    (by rw [map_sub, e', sub_self]))
  subst y
  refine ⟨j, ?_⟩
  simpa only [Function.comp_apply, MatOp.col_apply] using tendsto_pi_nhds.mp ht q

end Regular

/-! ### Return to the cylinder -/

section
variable [Fintype I] [BaseAPI] [RoughAPI]

lemma right_inverse {T : PerOp I I} (h : Station 0 T) (g : ∀ s, Gain T (s - 1) s)
    (hd : ∀ [Period], T† = T)
    (hinj : ∀ [Period] (x : CField I), (∀ s, Fits (full s) x) → T x = 0 → x = 0) :
    ∃ V : PerOp I I, Coherent V ∧ (∃ B : ℝ, ∀ [Period], MBd 1 1 V B) ∧ ∀ [Period], T ⊚ V = 1 := by
  obtain ⟨f, hf, e⟩ := family_station h
  change ∀ [Period], T = _ at e
  have hr := regular g hd hinj hf e
  obtain ⟨v, ⟨B, b⟩, k⟩ := hr.right_inverse
  refine ⟨fun [_] => fiberOp fun j => v (tau j),
    ⟨v, hr.cont_inverse b k, fun [_] => rfl⟩, ⟨B, ?_⟩, ?_⟩
  · exact fun [_] => mbd_fiberOp_iff.mpr fun _ => b _
  · intro _
    obtain ⟨_, _, hb⟩ := hf.l2
    rw [e, fiberOp_mul_fiberOp]
    · simp only [k, fiberOp_one]
    · exact fun _ => .of_mmaps (hb _).maps (b _).maps

lemma inverse_shift {T : PerOp I I} (h : Station 0 T)
    (hd : ∀ [Period], T† = T)
    (hell : ∀ [HPeriod], ∃ L : Hy (COp I I), Smooth .base 1 0 L ∧
      Smooth .base 1 (-1) (1 - L ⊚ T))
    (hinj : ∀ [Period] (x : CField I), (∀ s, Fits (full s) x) → T x = 0 → x = 0) :
    ∃ V : PerOp I I, Coherent V ∧ (∀ [HPeriod], Shift .base 1 0 .F .F V) ∧
      ∀ [Period], V† = V ∧ T ⊚ V = 1 ∧ V ⊚ T = 1 := by
  have g := gain_one h hell
  obtain ⟨V, c, ⟨B, b⟩, e⟩ := right_inverse h g hd hinj
  change ∀ [Period], T ⊚ V = 1 at e
  obtain ⟨_, _, t⟩ := uniform_station h 0
  simp only [add_zero, SobWt.zero] at t
  have a [Period] : V† ⊚ T = 1 := by rw [← hd, ← MatOp.dag_mul, e, MatOp.dag_one]
  have d [Period] : V† = V := by
    rw [← MatOp.mul_one V†, ← e, ← b.dag_one.maps.mul_assoc t.maps b.maps, a, MatOp.one_mul]
  refine ⟨V, c, ?_, fun [_] => ⟨d, e, by change V ⊚ T = 1; rw [← d, a]⟩⟩
  have pos (s : ℝ) (hs : 0 ≤ s) : ∃ D, ∀ [Period], MBd (full s) (full s) V D := by
    obtain ⟨C, _, k⟩ := gain_all g s
    simp only [SobWt.zero] at k
    refine ⟨C * (B * 1 + 1), ?_⟩
    intro _
    apply MBd.of_test
    intro x _ hx
    have hx0 := hx.wmono (full.one_le hs)
    exact k (b.ap hx0) (by rw [← t.maps.mul_ap b.maps hx0.fits, e, MatOp.one_ap]; exact hx)
  have all (s : ℝ) : ∃ D, ∀ [Period], MBd (full s) (full s) V D := by
    rcases le_total 0 s with l|l
    · exact pos _ l
    · obtain ⟨D, hD⟩ := pos _ (neg_nonneg.mpr l)
      refine ⟨D, ?_⟩
      intro _
      simpa only [d, SobWt.neg, inv_inv] using hD.dag
  intro _
  refine ⟨fun s => ?_⟩
  rw [add_zero]
  obtain ⟨D, hD⟩ := all s
  exact RMB.trans_base (RMB.of_mbd (c := D) (.of_forall hD)) (.const _)

end
variable [RoughAPI] [Fintype I] [Fintype J]

lemma zero : Station m (fun [Period] => (0 : COp I J)) :=
  ⟨⟨fun _ => 0, fun _ _ => continuous_const, fun [_] => (map_zero fiberOp).symm⟩, fun [_] => .zero⟩

lemma add {S T : PerOp I J} (hs : Station m S) (ht : Station m T) : Station m (S + T) := by
  refine ⟨?_, fun [_] => hs.smooth.add ht.smooth⟩
  obtain ⟨f, cf, ef⟩ := hs.coherent
  obtain ⟨g, cg, eg⟩ := ht.coherent
  exact ⟨fun t => f t + g t, fun q p => (cf q p).add (cg q p), fun [_] =>
    (congrArg₂ (· + ·) ef eg).trans (map_add fiberOp _ _).symm⟩

lemma neg {S : PerOp I J} (hs : Station m S) : Station m (-S) := by
  refine ⟨?_, fun [_] => hs.smooth.neg⟩
  obtain ⟨f, cf, ef⟩ := hs.coherent
  exact ⟨fun t => -f t, fun q p => (cf q p).neg, fun [_] =>
    (congrArg Neg.neg ef).trans (map_neg fiberOp _).symm⟩

end StationProof

open MeasureTheory
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

public theorem makeStationAPI [BaseAPI] [RoughAPI] [SeamAPI] [SmoothInverseAPI] : StationAPI where
  congr {I J _ _ m S T} h e := by
    have : @S = @T := by funext; exact e
    exact this ▸ h
  mono h e := ⟨h.coherent, fun [_] => h.smooth.order e⟩
  mbd h s := by
    obtain ⟨C, _, k⟩ := StationProof.uniform_station h s
    exact ⟨C, k⟩
  maps h _ s := by
    obtain ⟨_, _, k⟩ := StationProof.uniform_station h s
    exact k.maps
  zero _ := StationProof.zero
  add := StationProof.add
  neg := StationProof.neg
  sub hs ht := by simpa only [sub_eq_add_neg] using StationProof.add hs (StationProof.neg ht)
  sum {I J _ _ α m s T} h := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact StationProof.zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact StationProof.add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
  smul h c := by
    refine ⟨?_, fun [_] => (h.smooth.smul c).mono (Budget.bound_base.mpr (.const _))⟩
    obtain ⟨f, cf, ef⟩ := h.coherent
    exact ⟨fun t => c • f t, fun q p => continuous_const.mul (cf q p), fun [_] =>
      congrArg (c • ·) ef |>.trans (map_smul fiberOp _ _).symm⟩
  mul := StationProof.mul
  dag h := by
    refine ⟨?_, fun [_] => h.smooth.dag⟩
    obtain ⟨f, cf, ef⟩ := h.coherent
    refine ⟨fun t => (f t)†, ?_, fun [_] => (congrArg MatOp.dag ef).trans (dag_fiberOp _)⟩
    intro q p; simp only [MatOp.dag_get]; exact (cf p q).star
  bar h := by
    refine ⟨?_, fun [_] => h.smooth.bar⟩
    obtain ⟨f, cf, ef⟩ := h.coherent
    refine ⟨fun t => sbarMat (f (-t)), ?_, fun [_] => (congrArg barMat ef).trans ?_⟩
    · intro q p
      simp only [sbarMat, Signed.bars_get]
      exact continuous_const.mul (((cf _ _).comp continuous_neg).star)
    · simp only [barMat_fiberOp, tau_neg]
  one := ⟨⟨fun _ => 1, fun _ _ => continuous_const, fun [_] => fiberOp_one.symm⟩, fun [_] => .one⟩
  station_frameOp i := by
    refine ⟨⟨fun t => sliceFrame t i, ?_, fun [_] => frameOp_eq _⟩, fun [_] => .frameOp _⟩
    intro q p
    induction i using Fin.cases with
    | zero => simp only [sliceFrame_zero, MatOp.smul_get]; fun_prop
    | succ => simp only [sliceFrame_succ]; exact continuous_const
  station_matrixOp {I J _ _ f} hf := by
    have h : Cm S3 ∞ f := cm_pi.mpr fun j => cm_pi.mpr (hf j)
    exact ⟨⟨fun _ => smatrixOp f, fun _ _ => continuous_const, fun [_] =>
      matrixOp_space (memLp_one_iff_integrable.mp (memLp_area3 h.continuous))⟩,
      fun [_] => (Coeff.of_spatial h).smooth_matrixOp⟩
  station_scalarOp {I _ f} h :=
    ⟨⟨fun _ => sscalarOp f, fun _ _ => continuous_const, fun [_] =>
      scalarOp_space (memLp_one_iff_integrable.mp (memLp_area3 h.continuous))⟩,
      fun [_] => (Coeff.of_spatial h).smooth_scalarOp⟩
  exists_inverse h hd hell hinj := by
    obtain ⟨V, c, s, e⟩ := StationProof.inverse_shift h hd hell hinj
    refine ⟨V, ⟨c, ?_⟩, e⟩
    intro _
    exact h.smooth.inverse s (.of_forall e.2.1) (.of_forall e.2.2)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeStationAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
