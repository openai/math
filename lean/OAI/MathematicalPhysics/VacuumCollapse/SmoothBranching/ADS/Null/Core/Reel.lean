module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Finale

/-!
# The synthesis reel

A reel takes coefficient paths to movies in the flat model. Here we use
the packet label set at the scale of the cell, project to relevant labels,
multiply by a time cutoff, synthesize, and pull to the patch.
We check the reel criteria of `Ensemble`.

* Exact calculus of the reel: regularity, its signed velocity.
* Solo movie for a single label.
* Chorus: if used on the packet coefficients of a wave, this reel represents
  the physical field (after a spectral cutoff) in a smaller patch.
* Graph pricing.
* The Hamiltonian in the graph estimate is compared to a constant-coefficient
  multiplier. Freeze its spatial action using the snap calculus, then
  perturb the symbol slightly based on flatness at the nearby vertex.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Years Front WGeo

section Recording
/-! ## Trimming -/

section
variable {I : Type} [Fintype I]

def projection (S : Set I) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  open Classical in
  LinearMap.toContinuousLinearMap {
    toFun a := WithLp.toLp 2 (S.indicator a.ofLp)
    map_add' a b := congrArg (WithLp.toLp 2) (Set.indicator_add S a.ofLp b.ofLp)
    map_smul' c a := congrArg (WithLp.toLp 2) (Set.indicator_const_smul S c a.ofLp)
  }

/-- Vanishing off a set. -/
def Plays (S : Set I) (a : EuclideanSpace ℂ I) : Prop :=
  ∀ i, a i ≠ 0 → i ∈ S

variable (S : Set I) (a : EuclideanSpace ℂ I)

theorem project_in {i} (hi : i ∈ S) : projection S a i = a i :=
  Set.indicator_of_mem hi a.ofLp

theorem project_out {i} (hi : i ∉ S) : projection S a i = 0 :=
  Set.indicator_of_notMem hi _

theorem project_norm : ‖projection S a‖ ≤ ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  by_cases hi : i ∈ S
  · rw [project_in S a hi]
  · rw [project_out S a hi, norm_zero]; exact norm_nonneg _

end

namespace Cell

variable [RakePt]

def fade (C : Cell) : ℝ → ℝ := Path.lip C.c.1 (0.0003*C.R) (0.0004*C.R)

abbrev Row (C : Cell) (p : ℝ) := (C.rake p).Fiber
abbrev castList (C : Cell) (p : ℝ) : Set (C.PlayerId p) := C.players p

/-- Trim to a short interval and the relevant labels. -/
def trim (C : Cell) (p : ℝ) (a : Strand (C.rake p)) : Strand (C.rake p) :=
  fun t => C.fade t • projection (C.castList p) (a t)

theorem trim_lin (C : Cell) (p) : Lin (C.trim p) where
  map_add a b := funext fun t => by
    simp only [trim, Pi.add_apply, map_add, smul_add]
  map_smul c a := funext fun t => by
    simp only [trim, Pi.smul_apply, map_smul]; exact smul_comm ..

variable {C : Cell} {p : ℝ} (h : 0 < C.R)
include h

omit [RakePt] in
theorem cut_lt : 0.0003*C.R < 0.0004*C.R := by linarith

omit [RakePt] in
theorem fade_one {t} (ht : |t - C.c.1| ≤ 0.0003*C.R) :
    C.fade t = 1 ∧ C.scale.cutoff t = 1 := by
  refine ⟨Path.lip_one _ (cut_lt h) ht, Real.smoothTransition.one_of_one_le ?_⟩
  have e : |2000 * (t - C.c.1) / C.R| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos h, div_le_iff₀ h]; norm_num; linarith
  change 1 ≤ 2 - (2000 * (t - C.c.1) / C.R)^2
  nlinarith only [(abs_le.mp e).1, (abs_le.mp e).2]

variable (a : Strand (C.rake p))

theorem trim_norm (t) : ‖C.trim p a t‖ ≤ ‖a t‖ := by
  rw [trim, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Path.lip_abs _ (cut_lt h) _)).trans
    (project_norm ..)

omit h in
theorem trim_plays (t) : Plays (C.castList p) (C.trim p a t) := by
  intro i hi
  by_contra hi'
  apply hi
  change C.fade t • projection (C.castList p) (a t) i = _
  rw [project_out _ _ hi', smul_zero]

theorem trim_supp : PathSupp C.c.1 (0.0004*C.R) (C.trim p a) := by
  intro t ht
  exact Path.lip_supp _ (cut_lt h) (by positivity) t fun he =>
    ht (by rw [trim, fade, he, zero_smul])

variable {a : Strand (C.rake p)}

theorem trim_smooth (ha : Tpath a) : ContDiff ℝ 1 (C.trim p a) :=
  (Path.lip_cd _ (cut_lt h)).smul
    (((projection (C.castList p)).restrictScalars ℝ).contDiff.comp ha.diff)

theorem trim_deriv (ha : Tpath a) (t) :
    ‖deriv (C.trim p a) t‖ ≤ 40000*C.R⁻¹ * ‖a t‖ + ‖deriv a t‖ := by
  let L := (projection (C.castList p)).restrictScalars ℝ
  have e := ((Path.lip_cd C.c.1 (cut_lt h)).differentiable one_ne_zero t).hasDerivAt.smul
    (L.hasFDerivAt.comp_hasDerivAt t (ha.diff.differentiable one_ne_zero t).hasDerivAt)
  change HasDerivAt (C.trim p a) _ t at e
  rw [e.deriv, add_comm]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    have d : 4 / (0.0004*C.R - 0.0003*C.R) = 40000*C.R⁻¹ := by
      rw [← sub_mul, div_mul_eq_div_div, div_eq_mul_inv _ C.R]
      norm_num
    exact mul_le_mul ((Path.lip_d _ (cut_lt h) _).trans_eq d)
      (project_norm ..) (norm_nonneg _) (by positivity)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Path.lip_abs _ (cut_lt h) _)).trans
      (project_norm ..)

end Cell

/-! ## Finite band synthesis -/

open Front.Path

section
variable {I : Type} [Fintype I]

def register (p : ℝ) (k : S3.Freq) : Prop :=
  slam k ∈ Set.Icc (p / 2^22) (2^22*p)

def Registered (p : ℝ) (x : SField I) : Prop :=
  ∀ j, x j ≠ 0 → register p j.1

variable [BaseAPI] {p : ℝ} {x : SField I}

theorem Registered.fin (hx : Registered p x) : FinSupp x :=
  (finite_spat_le _).subset fun j hj => (hx j hj).2

theorem Registered.shape (hx : Registered p x) (q i) :
    stoFn x q i = ∑ k ∈ (finite_slam_le (2^22*p)).toFinset, S3.psi k q * x (k,i) := by
  exact (hasSum_stoFn_apply (hx.fin.fits _) q i).unique
    (hasSum_sum_of_ne_finset_zero fun k hk => by
      rw [show x (k,i) = 0 from by
        by_contra h
        exact hk ((finite_slam_le _).mem_toFinset.mpr (hx _ h).2), mul_zero])

theorem joint_shape {u : ℝ → SField I} (hu : Continuous u)
    (hr : ∀ t, Registered p (u t)) :
    Continuous (Function.uncurry fun t => stoFn (u t)) := by
  refine continuous_pi fun i => ?_
  simp only [Function.uncurry, (hr _).shape]
  have c (k) : Continuous (S3.psi k) := by
    have c := (continuous_apply ()).comp (cm_sWave (k, ())).continuous
    exact c.congr (fun q => by simp [Function.comp, sWave])
  exact continuous_finsetSum _ fun k _ => ((c k).comp continuous_snd).mul
    ((continuous_apply _).comp (hu.comp continuous_fst))

theorem shape_deriv {u : ℝ → SField I} (hr : ∀ t, Registered p (u t))
    (hx : Registered p x) {t} (hd : HasDerivAt u x t) (q i) :
    HasDerivAt (fun s => stoFn (u s) q i) (stoFn x q i) t := by
  simp only [(hr _).shape, hx.shape]
  exact HasDerivAt.fun_sum fun _ _ => (hasDerivAt_pi.mp hd _).const_mul _

end

section
variable {p : ℝ} {x : SField WaveIx}

theorem spend_val (x j) : spend x j = Complex.I * j.2.1.val * x j := by
  rw [spend, MatOp.diag_ap]

theorem Registered.spent (hx : Registered p x) : Registered p (spend x) :=
  fun j hj => hx j (fun h => hj (by rw [spend_val,h,mul_zero]))

theorem Registered.spend_shape [BaseAPI] (hx : Registered p x) (q i) :
    stoFn (spend x) q i = Complex.I * i.1.val * stoFn x q i := by
  rw [hx.spent.shape, hx.shape, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [spend_val, mul_left_comm]

theorem spend_joint {u : ℝ → SField WaveIx} (hu : Continuous u) :
    Continuous fun t => spend (u t) := by
  refine continuous_pi fun i => ?_
  simp only [spend_val]
  exact continuous_const.mul ((continuous_apply _).comp hu)

theorem speed_reg {r : Rake} (hr : r.Tight p) (a : Strand r) (t) :
    Registered p (speed r a t) := by
  intro j hj
  rw [speed, Pi.add_apply] at hj
  by_cases h : r.synth t (deriv a t) j = 0
  · rw [h, add_zero] at hj
    exact hr.fiber_deriv_synth_support _ _ _ _ hj
  · exact hr.synth_support _ _ _ h

end

/-! ## Spatial page of a field -/

def placard (C : Cell) (x : SField WaveIx) : V 3 → WaveVal :=
  pagePull C .space (stoFn x)

theorem placard_lin (C : Cell) : Lin (placard C) where
  map_add x y := by rw [placard, map_add, (pagePull_lin ..).map_add]; rfl
  map_smul c x := by rw [placard, map_smul, (pagePull_lin ..).map_smul]; rfl

section
variable [LocalGeoAPI] [BaseAPI]
  {p : ℝ} {u : ℝ → SField WaveIx} (C : Cell) (hr : ∀ t, Registered p (u t))
include hr

theorem placards_movie [Period] (hc : Continuous u)
    (hs : ∀ t, 1/4 < |C.tick t| → u t = 0) :
    Movie C (fun t => placard C (u t)) where
  joint := pagePull_joint _ _ (joint_shape hc hr)
  per t := pagePull_per _ _ _
  short t ht := by rw [hs t ht, (placard_lin _).map_zero]

omit [LocalGeoAPI] in
theorem placard_deriv {t} {x : SField WaveIx} (hx : Registered p x) (hd : HasDerivAt u x t)
    (X i) :
    HasDerivAt (fun s => Complex.I * i.1.val * placard C (u s) X i)
      (placard C (spend x) X i) t := by
  simp only [placard, pagePull, mask, Pi.smul_apply]
  rw [hx.spend_shape, ← mul_smul_comm]
  exact ((shape_deriv hr hx hd _ _).const_smul _).const_mul _

end

/-! ## Reel -/

namespace Cell
variable [RakePt]

def reel (C : Cell) (p : ℝ) : BandReel (C.rake p) :=
  fun a t => placard C ((C.rake p).synth t (C.trim p a t))

theorem reel_lin (C : Cell) (p) : Lin (C.reel p) where
  map_add a b := funext fun t => by
    rw [reel, (trim_lin ..).map_add, Pi.add_apply, map_add, (placard_lin _).map_add]; rfl
  map_smul c a := funext fun t => by
    rw [reel, (trim_lin ..).map_smul, Pi.smul_apply, map_smul, (placard_lin _).map_smul]; rfl

def reelSpeed (C : Cell) (p : ℝ) : BandReel (C.rake p) :=
  fun a t => placard C (spend (speed (C.rake p) (C.trim p a) t))

variable {C : Cell} {p : ℝ} (h : 0 < C.R)
include h

theorem trim_off (a : Strand (C.rake p)) {t}
    (ht : 0.0004*C.R < |t - C.c.1|) :
    (C.rake p).synth t (C.trim p a t) = 0 ∧
      spend (speed (C.rake p) (C.trim p a) t) = 0 := by
  have hs := trim_supp h a
  have e : C.trim p a t = 0 := Classical.byContradiction fun he => ht.not_ge (hs t he)
  have d : deriv (C.trim p a) t = 0 := Classical.byContradiction fun he => ht.not_ge (hs.deriv t he)
  rw [speed, e, d, map_zero, WithLp.ofLp_zero, map_zero, add_zero, map_zero]
  exact ⟨rfl, rfl⟩

theorem reel_off (a : Strand (C.rake p)) {t}
    (ht : 0.0004*C.R < |t - C.c.1|) :
    C.reel p a t = 0 ∧ C.reelSpeed p a t = 0 := by
  rw [reel, reelSpeed, (trim_off h a ht).1, (trim_off h a ht).2, (placard_lin _).map_zero]
  exact ⟨rfl, rfl⟩

variable [Period] [LocalGeoAPI] [BaseAPI]

theorem rolling (hs : ∀ t, 1/4 < |C.tick t| → 0.0004*C.R < |t - C.c.1|)
    (hr : (C.rake p).Tight p) {a : Strand (C.rake p)} (ha : Tpath a) :
    Rolling C (C.reel p a) (C.reelSpeed p a) := by
  have hg := trim_smooth h ha
  have d t := speed_d hr (hg.differentiable one_ne_zero t)
  have rg t := hr.synth_support t (C.trim p a t)
  have sg t := speed_reg hr (C.trim p a) t
  exact {
    field := placards_movie _ rg (continuous_pi fun i =>
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pi.mp (d t) i).continuousAt)
      (fun t ht => (trim_off h a (hs t ht)).1)
    speed := placards_movie _ (fun t => (sg t).spent)
      (spend_joint (speed_continuous hr hg)) (fun t ht => (trim_off h a (hs t ht)).2)
    deriv := fun t => placard_deriv _ rg (sg t) (d t)
  }

end Cell

/-! ## Packet sum -/

namespace Cell
variable [RakePt] (C : Cell) (p : ℝ)

theorem synth_fing (t) (b : C.Row p) :
    (C.rake p).synth t b = ∑ l, b l • C.fing p t l := by
  classical
  have e : ∑ l, b l • unit l = b.ofLp := by
    funext l
    simp [unit, Pi.single_apply, Finset.sum_apply]
  rw [Rake.synth_apply]
  conv_lhs => rw [← e, map_sum]
  simp only [map_smul, MatOp.ap_unit]; rfl

theorem synth_point (t) (b : C.Row p) (q) :
    stoFn ((C.rake p).synth t b) q = ∑ l, b l • stoFn (C.fing p t l) q := by
  simp only [synth_fing, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]

theorem reel_single (a : Strand (C.rake p)) (t) (l) (hs : ∀ k, k ≠ l → a t k = 0) :
    C.reel p a t = C.trim p a t l • C.pagelet p t l := by
  rw [reel, synth_fing, Fintype.sum_eq_single l, (placard_lin _).map_smul]
  · rfl
  intro k hk
  change (C.fade t • projection (C.castList p) (a t) k) • _ = 0
  by_cases hm : k ∈ C.castList p
  · rw [project_in _ _ hm, hs _ hk, smul_zero, zero_smul]
  · rw [project_out _ _ hm, smul_zero, zero_smul]

variable [Period]

theorem square_synth (hr : (C.rake p).Tight p) (x : Wave) (t) :
    atTime (rakeSquare p x) t = (C.rake p).synth t ((C.rake p).coeff x t) := by
  funext k
  rw [hr.synth_coeff, atTime_apply, atTime_apply]
  have e : (fun j => fiber j (rakeSquare p x) k) =
      rakeDiag p k.1 • (fun j => fiber j x k) := by
    funext j
    exact MatOp.diag_ap ..
  rw [e, map_smul]; rfl

theorem chorus_plateau (h : 0 < C.R) {t} (ht : |t - C.c.1| ≤ 0.0003*C.R)
    (x : RunField) (l) (hl : l ∈ C.players p) :
    C.trim p (C.chorus p x) t l = (C.rake p).coeff (wavePart x) t l := by
  obtain ⟨e,f⟩ := fade_one h ht
  rw [trim, e, one_smul, project_in _ _ (show l ∈ C.castList p from hl), chorus,
    part_on _ _ _ hl, f, one_smul]

end Cell

/-! ## Point bounds -/

theorem Registered.point [BaseAPI] {p : ℝ} (hp : 1 ≤ p) {x : SField WaveIx}
    (hx : Registered p x) (q : S3) :
    ‖stoFn x q‖ ≤ 16 * (2^22*p * √(2^22*p)) * wnorm 1 x := by
  have hb := (hx.fin.fits 1).self
  refine norm_stoFn_scaled (by linarith) hb (hb.dom_mul (sq_nonneg _) fun i => ?_) q
  by_cases hi : x i = 0
  · simp [hi]
  have h := pow_le_pow_left₀ (by linarith [(hx i hi).1]) (hx i hi).2 2
  simpa [spat_apply, Real.rpow_two] using mul_le_mul_of_nonneg_right h (norm_nonneg (x i))

variable [Request] [Design] [Scene] {C : Hy Cell} {p t : Hy ℝ}

theorem point_bound [BaseAPI] (hp : High C p) {x : Hy (SField WaveIx)}
    (hx : Ev (Registered p x)) (q : Hy S3) :
    ‖stoFn x q‖ ≲ p^(1.5 : ℝ) * wnorm 1 x := by
  have e : Ev (‖stoFn x q‖ ≤ 16 * (2^22*p * √(2^22*p)) * wnorm 1 x) := by
    filter_upwards [hp.fast.1, hx] with _ hp hx using hx.point hp q
  ugrow [e, hp.fast.1]

def OnAir (C : Hy Cell) (t : Hy ℝ) : Prop :=
  Ev (|t - C.c.1| ≤ 0.0004*C.R)

theorem OnAir.during (ht : OnAir C t) (hc : BasicScale C) : During C t := by
  filter_upwards [ht, hc.radius] with _ ht hr
  change |t - C.c.1| ≤ 0.001*C.R
  linarith [hr.1]

theorem OnAir.beat (ht : OnAir C t) (hc : BasicScale C) : Ev (|C.beat t| ≤ 0.00008) := by
  filter_upwards [ht, hc.radius] with _ ht hr
  have h : 0 < 8*C.R := by linarith [hr.1]
  rw [Cell.beat, abs_div, abs_of_pos h, div_le_iff₀ h]
  linarith

theorem Arena.onAir (hc : Arena C) :
    Ev (∀ t, 1/4 < |C.tick t| → 0.0004*C.R < |t - C.c.1|) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun h => by
    by_contra hh
    have ht : OnAir C _ := (ev_not.mpr hh).mono fun e => le_of_not_gt e
    have v := (ht.during hc.scale).now.tick hc
    obtain ⟨_,a,b⟩ := (v.and h).exists
    linarith

variable [RakeData]

abbrev Ensemble (C : Hy Cell) (p : Hy ℝ) := [UIdx] → C.Row p
abbrev Song (C : Hy Cell) (p : Hy ℝ) := Thread (C.rake p)

theorem mic_off (ht : ¬ OnAir C t) (hc : BasicScale C) (a : Song C p) :
    Ev (C.reel p a t = 0 ∧ C.reelSpeed p a t = 0) := by
  filter_upwards [ev_not.mpr ht, hc.radius] with _ he hr
  exact Cell.reel_off hr.1 a (lt_of_not_ge he)

omit [Request] [Design] [Scene] in
theorem voice_bound (b : Ensemble C p) (l : Handle C p) : ‖b l‖ ≲ ‖b‖ := by
  have e : Ev (‖b l‖ ≤ ‖b‖) := .of_forall (PiLp.norm_apply_le _ _)
  ugrow [e]

theorem trim_bound (hc : BasicScale C) (a : Song C p) (t : Hy ℝ) :
    ‖C.trim p a t‖ ≲ ‖a t‖ := by
  have e : Ev (‖C.trim p a t‖ ≤ ‖a t‖) :=
    hc.radius.mono fun h => Cell.trim_norm h.1 a t
  ugrow [e]

omit [Request] [Design] [Scene] in
theorem thread_bound {a : Song C p} (ha : Ev (Tpath a)) (t : Hy ℝ) :
    ‖a t‖ ≲ T C.R a := by
  have e : Ev (‖a t‖ ≤ T C.R a) := ha.mono fun h => eval_le_T _ h _
  ugrow [e]

variable [Stage] [BaseAPI]

namespace Seating
variable (h : Seating C p)
include h

omit [BaseAPI] in
theorem register (t : Hy ℝ) (b : Ensemble C p) :
    Ev (Registered p ((C.rake p).synth t b)) :=
  h.tight.mono fun hh => hh.synth_support _ _

theorem synth_point (t : Hy ℝ) (b : Ensemble C p) (q : Hy S3) :
    ‖stoFn ((C.rake p).synth t b) q‖ ≲ p^(1.5 : ℝ) * ‖b‖ := by
  have e : Ev (wnorm 1 ((C.rake p).synth t b) ≤ ‖b‖) :=
    h.tight.mono fun hh => (hh.synth_ball ..).wnorm_le
  have z : Ev (0 ≤ wnorm 1 ((C.rake p).synth t b)) := .of_forall (wnorm_nonneg ..)
  ugrow [point_bound h.high (h.register t b) q, e, z]

variable [LocalGeoAPI]

theorem reel_point (a : Song C p) (t : Hy ℝ) (X : Hy (V 3)) :
    ‖C.reel p a t X‖ ≲ p^(1.5 : ℝ) * ‖a t‖ := by
  let b : Ensemble C p := C.trim p a t
  have e := h.synth_point t b (C.pt .space (intoCube X))
  unfold Cell.reel placard
  ugrow [pagePull_point C .space (stoFn ((C.rake p).synth t b)) X, e, trim_bound h.scale a t]

theorem rolling {a : Song C p} (ha : Ev (Tpath a)) :
    Ev (Rolling C (C.reel p a) (C.reelSpeed p a)) := by
  filter_upwards [h.scale.radius,h.onAir,h.tight,ha] with _ hr hs he ha
  exact Cell.rolling hr.1 hs he ha

theorem solo {l : Handle C p} {a : Song C p} (ha : Solo C p l a) :
    SoloMovie C p l (C.reel p a) where
  relevant := ha.relevant
  field := (h.rolling ha.path).mono fun hh => hh.field
  slice t := by
    by_cases ht : OnAir C t
    · refine .inr ⟨ht.during h.scale, ht.beat h.scale, C.trim p a t l, ?_,
        ha.single.mono fun e => C.reel_single p a t l (e t)⟩
      ugrow [voice_bound (C.trim p a t) l, trim_bound h.scale a t,
        thread_bound ha.path t, ha.bound, faint_coarse]
    · exact .inl ((mic_off ht h.scale a).mono fun e => e.1)

end Seating

/-! ## Hearing a synthesis -/

variable [LocalGeoAPI]

section
variable [RakeBasic] [RakePositive]

namespace Flute
variable (h : Flute C p)
include h

attribute [local instance] Cell.inh

omit [BaseAPI] [LocalGeoAPI] in
theorem hear {b : Ensemble C p} (hb : ‖b‖ ≲[coarse] 1) (ht : During C t)
    {q : Hy S3} (hn : ¬ ‖stoFn ((C.rake p).synth t b) q‖ ≺[coarse] 1) :
    ∃ l : Handle C p, Ev (b l ≠ 0) ∧ (dist q (C.seat p l t) ≺ C.R) := by
  have e : Ev (∃ l : C.PlayerId p, ‖stoFn ((C.rake p).synth t b) q‖ ≤
      (Finset.univ (α := C.PlayerId p)).card * (‖b l‖ * ‖stoFn (C.fing p t l) q‖)) := by
    refine .of_forall ?_
    intro
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image _
      (fun l => ‖b l‖ * ‖stoFn (C.fing p t l) q‖) Finset.univ_nonempty
    refine ⟨l, ?_⟩
    rw [C.synth_point]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _
      (fun k hk => (norm_smul ..).trans_le (hl k hk)) |>.trans (by simp))
  obtain ⟨l, he⟩ := ev_exists'.mp e

  have hf : ¬ ‖stoFn (C.fing p t l) q‖ ≺[coarse] 1 := by
    intro hq
    apply hn
    ugrow [voice_bound b l, hb, he, hq, h.high.section_poly h.scale Finset.univ]
  refine ⟨l, ?_, ?_⟩
  · refine ev_not.mpr fun hz => hn ?_
    vgrow [hz, he]
  · ugrow [h.fing_loc ht hf, pitch_scale]

theorem synth_audible {b : Ensemble C p} (hb : ‖b‖ ≲[coarse] 1) (ht : During C t)
    (hp : Ev (Plays (C.castList p) b)) (q : Hy S3) :
    Audible (Here .space C ⊤ q) (stoFn ((C.rake p).synth t b) q) where
  poly := by ugrow [h.synth_point t b q, hb, h.rakeScale.p_poly, h.high.fast.1]
  quiet hq := by
    by_contra hn
    obtain ⟨l, he, hv⟩ := h.hear hb ht hn
    have hl : Ev (l ∈ C.players p) := by
      filter_upwards [hp, he] with _ hp he using hp l he
    exact hq ((h.seat hl ht).shift h.toArena hv)

theorem synth_link {b : Ensemble C p} (hb : ‖b‖ ≲[faint] 1) (ht : During C t)
    (hp : Ev (Plays (C.castList p) b)) :
    Link (d := .space) C (.area C ⊤) (p^(1.5 : ℝ))
      (stoFn ((C.rake p).synth t b)) (placard C ((C.rake p).synth t b)) :=
  link_pagePull h.toArena (.of_forall trivial)
    (h.synth_audible (by ugrow [hb, faint_coarse]) ht hp)
    (fun q => by ugrow [h.synth_point t b q, hb])

omit [BaseAPI] [LocalGeoAPI] in
theorem muted {b : Ensemble C p} (hb : ‖b‖ ≲[coarse] 1) (ht : During C t)
    (hz : Ev (∀ l ∈ C.players p, b l = 0)) {q : Hy S3} (hq : Here .space C view q) :
    ‖stoFn ((C.rake p).synth t b) q‖ ≺[coarse] 1 := by
  by_contra hn
  obtain ⟨l, he, hv⟩ := h.hear hb ht hn
  have v : Ev (dist q (C.seat p l t) ≤ 0.0003*C.R) := by ugrow [hv,h.scale.fast]
  obtain ⟨a, ha, hq⟩ := hq
  obtain ⟨_,hv,he,hz,hq,ht,hr⟩ := (v.and (he.and (hz.and (hq.and (ht.and h.scale.radius))))).exists
  apply he
  refine hz l (Cell.mem_players.mpr ⟨t, ht, ?_⟩)
  refine (dist_triangle (C.seat p l t) q C.c.2).trans ?_
  have hq' : dist q C.c.2 ≤ 0.0003*C.R :=
    hq.trans (mul_le_mul_of_nonneg_right (WithTop.coe_lt_coe.mp ha).le hr.1.le)
  rw [dist_comm]
  exact (add_le_add hv hq').trans (show _ ≤ 0.001*C.R by linarith [hr.1])

end Flute

/-! ## Chorus -/

section
variable [Kit] [AlphaAPI] {x : Hy RunField}

namespace Flute
variable (h : Flute C p) (hx : Modest x)
include h hx

section
omit [BaseAPI] [LocalGeoAPI] [RakeBasic] [RakePositive]

theorem chorus_bound (t : Hy ℝ) : ‖C.chorus p x t‖ ≲[faint] 1 := by
  have hb : Ev (Tpath (C.chorus p x)) ∧ (T C.R (C.chorus p x) ≲[faint] 1) :=
    part_ok h.scale h.high hx _
  ugrow [thread_bound hb.1 t, hb.2]

theorem coeff_bound (ht : During C t) : ‖(C.rake p).coeff (wavePart x) t‖ ≲[faint] 1 := by
  obtain ⟨a, ha, hb, he⟩ := hx.coeff_path h.rakeScale C.c.1
  have e : Ev (‖(C.rake p).coeff (wavePart x) t‖ ≤ T C.R a) := by
    filter_upwards [he,ht.wide,ha] with _ he ht ha
    exact (congrArg norm (he _ ht)).symm.trans_le (eval_le_T _ ha t)
  ugrow [e,hb]

end

theorem onstage {q : Hy S3} {X : Hy (V 3)} (ht : Now C view t)
    (hm : Match .space C view q X) :
    ‖stoFn (atTime (rakeSquare p (wavePart x)) t) q - C.reel p (C.chorus p x) t X‖ ≺[coarse] 1 := by
  have hs : Ev (|t - C.c.1| ≤ 0.0003*C.R) := by
    obtain ⟨_,ha,ht⟩ := ht
    filter_upwards [ht,h.scale.radius] with _ ht hr
    exact ht.trans (mul_le_mul_of_nonneg_right (WithTop.coe_lt_coe.mp ha).le hr.1.le)
  have td : During C t := by
    filter_upwards [hs,h.scale.radius] with _ hs hr
    change |t - C.c.1| ≤ 0.001*C.R
    linarith [hr.1]
  let a : Ensemble C p := C.trim p (C.chorus p x) t
  let b : Ensemble C p := (C.rake p).coeff (wavePart x) t - a
  have hb : ‖b‖ ≲[coarse] 1 := by
    unfold b a
    vgrow [h.coeff_bound hx td, trim_bound h.scale (C.chorus p x) t, h.chorus_bound hx t,
      faint_coarse]
  have hz : Ev (∀ l ∈ C.players p, b l = 0) := by
    filter_upwards [hs,h.scale.radius] with _ hs hr l hl
    exact sub_eq_zero.mpr (C.chorus_plateau p hr.1 hs x l hl).symm
  have ha : Ev (C.reel p (C.chorus p x) t X = stoFn ((C.rake p).synth t a) q) :=
    hm.pagePull h.toArena (.of_forall trivial)
  have e : Ev (stoFn (atTime (rakeSquare p (wavePart x)) t) q - C.reel p (C.chorus p x) t X =
      stoFn ((C.rake p).synth t b) q) := by
    filter_upwards [ha,h.tight] with _ ha hr
    rw [ha, C.square_synth p hr]
    unfold b
    rw [map_sub,map_sub]; rfl
  vgrow [h.muted hb td hz hm.here,e]

variable [TimeAPI] [KitSym] [SlotAPI]

theorem wave :
    Link (d := .cyl) C .all (C.P ^ (1.5 : ℝ))
      (toFn (rakeSquare p (wavePart x))) (capture C (C.reel p (C.chorus p x))) := by
  refine ⟨.all, fun z Z => ?_⟩
  let t : Hy ℝ := C.unwind z.1
  let y : Hy Wave := rakeSquare p (wavePart x)
  have e : Ev (stoFn (atTime y t) z.2 = toFn y z) := by
    filter_upwards [SlotAPI.square_finite hx p] with _ hf
    exact (stoFn_atTime (hf.fits _) _ _).trans (C.per_unwind (toFn_per _) ..)
  have rg : Ev (Registered p (atTime y t)) := by
    filter_upwards [h.tight] with _ hr
    unfold y
    rw [C.square_synth p hr]
    exact hr.synth_support _ _
  have bd : ‖toFn y z‖ ≲[faint] C.P ^ (1.5 : ℝ) := by
    vgrow [e, point_bound h.high rg z.2, h.high.fast, h.scale.fast, SlotAPI.square_slice hx p t]
  refine ⟨⟨?_,fun h => False.elim (h trivial)⟩,
    ⟨?_,fun h => False.elim (h trivial)⟩, fun ⟨_,hm⟩ => ⟨bd,?_⟩⟩
  · ugrow [bd,h.scale.fast,faint_coarse]
  · let s : Hy ℝ := C.stamp (intoCube Z 0)
    unfold capture
    ugrow [h.reel_point (C.chorus p x) s (space Z), h.chorus_bound hx s,
      h.rakeScale.p_poly,h.high.fast.1,faint_coarse]
  · have d := h.onstage hx hm.here.now hm.space
    have ee : Ev (toFn y z - capture C (C.reel p (C.chorus p x)) Z =
        stoFn (atTime y t) z.2 - C.reel p (C.chorus p x) t (space Z)) := by
      filter_upwards [e,hm.time h.toArena] with _ e he
      rw [← e,capture,he,C.stamp_tick]
    vgrow [ee,d,dust_scale,h.scale.fast,faint_coarse]

end Flute
end

end

/-! ## Slice structure and placard estimates -/

variable [Kit] [Harness.Path]

section
omit [RakeData]

omit [LocalGeoAPI] [BaseAPI] in
theorem h_support (t : Hy ℝ) {x : Hy (SField WaveIx)} (hx : Ev (Registered p x)) :
    Ev (∀ j, sliceH t x j ≠ 0 → slam j.1 ∈ Set.Icc (p/2^23) (2^23*p)) := by
  filter_upwards [Harness.Path.tension.regular,hx] with _ he hx j hj
  have hk : ∃ k, x k ≠ 0 ∧ (sliceH t).get j k ≠ 0 := by
    by_contra! hh
    apply hj
    rw [MatOp.ap_eq,pair_def]
    refine (congrArg hsum (show _ = 0 from funext fun k => ?_)).trans (map_zero _)
    rw [MatOp.col_apply, MatOp.dag_get]
    by_cases hk : x k = 0
    · rw [hk,mul_zero]; rfl
    · simp [hh _ hk]
  obtain ⟨k,hxk,hk⟩ := hk
  have bd := abs_le.mp (he.snarrow t hk).2
  have a := hx k hxk
  constructor <;> linarith [a.1,a.2]

omit [LocalGeoAPI] in
theorem h_finite (t : Hy ℝ) {x : Hy (SField WaveIx)} (hx : Ev (Registered p x)) :
    Ev (FinSupp (sliceH t x)) :=
  (h_support t hx).mono fun h => (finite_spat_le _).subset (fun j hj => (h j hj).2)

omit [Harness.Path] [Kit] [Stage]

theorem placard_cost {x : Hy (SField WaveIx)} (hx : Ev (FinSupp x)) :
    lpNorm (placard C x) 2 tvol ≲ wnorm 1 x := by
  have hc : Ev (Continuous (stoFn x)) := hx.mono fun h => continuous_stoFn (h.fits _)
  have hm : Ev (MemLp (stoFn x) 2 area3) := hc.mono fun h => memLp_area3 h
  have l := pagePull_rate C .space hc (.of_forall trivial) hm
  have h : Ev (0 ≤ lpNorm (stoFn x) 2 area3 ∧ lpNorm (stoFn x) 2 area3 ≤ wnorm 1 x) := by
    filter_upwards [hx,hm] with _ hx hm
    refine ⟨lpNorm_nonneg,?_⟩
    simpa only [scoeff_stoFn (hx.fits 1)] using lpNorm_le_wnorm_scoeff hm
  change lpNorm (placard C x) 2 tvol ≲ lpNorm (stoFn x) 2 area3 at l
  ugrow [l,h]

omit [Request] [Design] [Scene] in
theorem placard_cont {x : Hy (SField WaveIx)} (hx : Ev (FinSupp x)) :
    Ev (Continuous (placard C x)) :=
  hx.mono fun h => pagePull_cont _ _ (continuous_stoFn (h.fits _))

end

omit [Request] [Design] [Scene] [Stage] [RakeData] [Kit] [Harness.Path] [BaseAPI]
  [LocalGeoAPI] in
theorem board_triangle {f g k : Hy (V 3 → WaveVal)}
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    {A B : Hy ℝ} {b : Budget}
    (h : lpNorm (f - g) 2 tvol ≲[b] A) (h' : lpNorm (g - k) 2 tvol ≲[b] B) :
    lpNorm (f - k) 2 tvol ≲[b] |A| + |B| := by
  have e : Ev (0 ≤ lpNorm (f - k) 2 tvol ∧
      lpNorm (f - k) 2 tvol ≤ lpNorm (f - g) 2 tvol + lpNorm (g - k) 2 tvol) := by
    filter_upwards [hf,hg] with _ hf hg
    refine ⟨lpNorm_nonneg,?_⟩
    rw [← sub_add_sub_cancel f g k]
    exact lpNorm_add_le (memLp_tvol (hf.sub hg) _) (by norm_num)
  ugrow [e,h,h']

namespace Seating
variable (h : Seating C p)
include h

omit [Kit] [Harness.Path] in
theorem mass_placard (t : Hy ℝ) (b : Ensemble C p) :
    lpNorm (placard C ((C.rake p).synth t b)) 2 tvol ≲ ‖b‖ := by
  have v := placard_cost (C := C) (h.tight.mono fun e => e.synth_finSupp t b)
  have e : Ev (0 ≤ wnorm 1 ((C.rake p).synth t b) ∧ wnorm 1 ((C.rake p).synth t b) ≤ ‖b‖) :=
    h.tight.mono fun hh => ⟨wnorm_nonneg ..,(hh.synth_ball ..).wnorm_le⟩
  ugrow [e,v]

variable [TimeAPI] [Yard] [RakeDynamics]

theorem strain_live (a : Song C p) (t : Hy ℝ) :
    lpNorm (placard C (spend (speed (C.rake p) a t)) -
      placard C (sliceH t ((C.rake p).synth t (a t)))) 2 tvol ≲[faint] ‖a t‖ + ‖deriv a t‖ := by
  let r : Hy Rake := C.rake p
  let X : Hy (SField WaveIx) := spend (speed r a t) - sliceH t (r.synth t (a t))
  obtain ⟨A,hA,ha⟩ : ∃ A : Hy ℝ, Ev (MBd 1 1 (r.residual t) A) ∧ (A ≲[faint] 1) :=
    RakeDynamics.residual h.rakeScale C.c.1 t
  have hx : Ev (Ball 1 X (1 * ‖deriv a t‖ + A * ‖a t‖)) := by
    filter_upwards [hA,h.tight,Harness.Path.tension.regular] with _ hm hr he
    have hd : MBd 1 1 (r.residual t)† A := by simpa using hm.dag
    unfold X
    rw [speed_transport he]
    exact (spend_mbd.ap (hr.synth_ball ..)).sub (hd.ap (Rake.ball_ofLp _))
  have w : Ev (0 ≤ wnorm 1 X ∧ wnorm 1 X ≤ 1 * ‖deriv a t‖ + A * ‖a t‖) :=
    hx.mono fun hx => ⟨wnorm_nonneg ..,hx.wnorm_le⟩
  have hf : Ev (FinSupp X) := by
    filter_upwards [h_finite t (h.register t (a t)),h.tight] with _ hf hr
    exact (speed_reg hr a t).spent.fin.sub hf
  simp only [← (placard_lin _).map_sub]
  ugrow [placard_cost (C := C) hf,w,ha]

end Seating

/-! ## Requirement on the model dial -/

section
omit [Harness.Path] [BaseAPI] [LocalGeoAPI]

def slap (C : Cell) (M : SliceDial) [KitPt] (t : ℝ) (x : SField WaveIx) : V 3 → WaveVal :=
  placard C (sliceH t x) - M.play (placard C x)

structure CanStand (C : Hy Cell) (p : Hy ℝ) (M : Hy SliceDial) : Prop where
  model : Ev (ModelH p M)
  compare (t : Hy ℝ) (ht : During C t)
    (b : Ensemble C p) (hb : Ev (Plays (C.castList p) b)) (small : ‖b‖ ≲[faint] 1) :
    lpNorm (slap C M t ((C.rake p).synth t b)) 2 tvol ≲[faint] C.R⁻¹

omit [Stage] in
theorem CanStand.slap_bound {M : Hy SliceDial} (hm : CanStand C p M)
    (ht : During C t) {b : Ensemble C p} (hb : Ev (Plays (C.castList p) b)) :
    lpNorm (slap C M t ((C.rake p).synth t b)) 2 tvol ≲[faint] C.R⁻¹ * ‖b‖ := by
  let a : Ensemble C p := (↑‖b‖ : ℂ)⁻¹ • b
  have ha : Ev (‖a‖ ≤ 1 ∧ (↑‖b‖ : ℂ) • a = b) := by
    refine .of_forall ?_
    intro
    unfold a
    by_cases h : b = 0
    · simp [h]
    have h' : (↑‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    exact ⟨(norm_smul_inv_norm h).le, smul_inv_smul₀ h' b⟩
  have hp : Ev (Plays (C.castList p) a) :=
    hb.mono fun h i hi => h i (fun hz => hi (by
      change (↑‖b‖ : ℂ)⁻¹ • b i = 0
      rw [hz,smul_zero]))
  have e : Ev (lpNorm (slap C M t ((C.rake p).synth t b)) 2 tvol =
      ‖b‖ * lpNorm (slap C M t ((C.rake p).synth t a)) 2 tvol) := by
    filter_upwards [ha] with _ ha
    conv_lhs => rw [← ha.2]
    simp only [slap, map_smul, (placard_lin _).map_smul, M.lin.map_smul]
    rw [← smul_sub, lpNorm_const_smul]
    simp
  have n := ha.mono fun h => h.1
  ugrow [e, hm.compare t ht a hp (by ugrow [n])]

end

/-! ## Graph pricing -/

variable [TimeAPI] [Yard] [RakeDynamics] {M : Hy SliceDial}

namespace Seating
variable (h : Seating C p) (hm : CanStand C p M)
include h hm

theorem lighter (ht : During C t)
    (a : Song C p) (hb : Ev (Plays (C.castList p) (a t))) :
    lpNorm (placard C (spend (speed (C.rake p) a t)) -
      M.play (placard C ((C.rake p).synth t (a t)))) 2 tvol ≲[faint]
      C.R⁻¹ * ‖a t‖ + ‖deriv a t‖ := by
  have hv := hm.slap_bound ht hb
  unfold slap at hv
  have k := board_triangle
    (placard_cont (h.tight.mono fun hr => (speed_reg hr a t).spent.fin))
    (placard_cont (h_finite t (h.register t (a t))))
    (h.strain_live a t) hv
  ugrow [k,h.scale.radius]

theorem strain_bound {a : Song C p} (ha : Ev (Tpath a)) (t : Hy ℝ) :
    lpNorm (strain M (C.reel p a) (C.reelSpeed p a) t) 2 tvol ≲[faint]
      C.R⁻¹ * ‖a t‖ + ‖deriv a t‖ := by
  by_cases ht : OnAir C t
  · have s := h.lighter hm (ht.during h.scale) (C.trim p a) (.of_forall (Cell.trim_plays _ _))
    have d : Ev (‖deriv (C.trim p a) t‖ ≤ 40000*C.R⁻¹ * ‖a t‖ + ‖deriv a t‖) := by
      filter_upwards [ha,h.scale.radius] with _ ha hr using Cell.trim_deriv hr.1 ha t
    unfold strain Cell.reel Cell.reelSpeed
    ugrow [s,d,trim_bound h.scale a t,h.scale.radius]
  · have e : Ev (lpNorm (strain M (C.reel p a) (C.reelSpeed p a) t) 2 tvol = 0) := by
      filter_upwards [mic_off ht h.scale a] with _ he
      rw [strain, he.1, he.2, M.lin.map_zero, sub_zero, lpNorm_zero]
    ugrow [e]

theorem recorded : Recorded C p (C.rake p) (C.reel p) where
  scale := h.scale
  linear := .of_forall (C.reel_lin p)
  pays a ha := by
    refine ⟨strain M (C.reel p a) (C.reelSpeed p a), ?_, fun t => ⟨?_, h.strain_bound hm ha t⟩⟩
    · filter_upwards [h.rolling ha,hm.model] with _ r m using r.paid m
    · unfold Cell.reel
      ugrow [h.mass_placard t (C.trim p a t), trim_bound h.scale a t]

end Seating

theorem Flute.ready [KitSym] [SlotAPI] [AlphaAPI] [RakeBasic] [RakePositive]
    (h : Flute C p) (hm : CanStand C p M) :
    Ready C p (C.reel p) where
  toRecorded := h.recorded hm
  wave hx := h.wave hx

end Recording

/-! ## Comparison with the Hamiltonian -/

/-- Cutoff for a very broad spatial annulus. -/
def stageCut (x : ℝ) : ℝ :=
  Real.smoothTransition (2^24*x-1) * Real.smoothTransition (2-x/2^23)

theorem stageCut_one {x} (h : x ∈ Set.Icc (1/2^23) (2^23)) : stageCut x = 1 := by
  rw [stageCut, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2]), mul_one]

theorem stageCut_supp {x} (h : stageCut x ≠ 0) :
    x ∈ Set.Icc (1/2^24) (2^24) := by
  rw [stageCut, mul_ne_zero_iff] at h
  constructor
  · by_contra! g
    exact h.1 (Real.smoothTransition.zero_of_nonpos (by linarith))
  · by_contra! g
    exact h.2 (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem ring_stageCut : RingCut stageCut where
  smooth := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  supp := ⟨2^24, by norm_num, fun x hx => by simpa [one_div] using stageCut_supp hx⟩

theorem stageCut_bound (x) : |stageCut x| ≤ 1 := by
  rw [stageCut, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

/-! ## Dial frozen at a point -/

namespace Cell

variable [Period]

/-- Normalized spatial covector. -/
def horn (C : Cell) (p : ℝ) (k : Λ 3) := p⁻¹ • C.pegFreq .space k

variable [StagePt]

def pad (C : Cell) (p : ℝ) (z : ESU) : SliceDial where
  set := freqBall 3 (2^28*p)
  value k := stageCut (rad (C.horn p k)) • Harness.ham z (p • C.horn p k)

theorem pad_play (C : Cell) {p : ℝ} (hp : 0 < p) (z k v i) :
    ((C.pad p z).value k *ᵥ v) i =
      (↑(stageCut (rad (C.horn p k)) * p *
        hroot (bothMetric z) i.1 (C.horn p k)) : ℂ) * v i := by
  simp only [pad,Harness.ham,senseDiag]
  rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal]
  simp [Ray.hroot_smul _ _ hp.le, Complex.real_smul, mul_assoc]

theorem horn_rad {C : Cell} (h : C.head.Spherical) {p : ℝ} (hp : 0 < p) (k) :
    rad (C.horn p k) = rad (freq k) / 16 / p := by
  rw [horn,rad_smul,abs_of_pos (inv_pos.mpr hp), ← h.spatial, div_eq_inv_mul]
  rfl

theorem pad_finite {C : Cell} (h : C.head.Spherical) {p : ℝ} (hp : 0 < p) (z) :
    (C.pad p z).Finite := by
  intro k hk
  suffices e : stageCut (rad (C.horn p k)) = 0 by simp [pad,e]
  rw [horn_rad h hp]
  by_contra hn
  exact hk (mem_freqBall.mpr ((norm_le_rad _).trans (by
    linarith [(div_le_iff₀ hp).mp (stageCut_supp hn).2])))

theorem pad_model {C : Cell} (h : C.head.Spherical) {p : ℝ} (hp : 0 < p) :
    ModelH p (C.pad p C.vertex) where
  finite := pad_finite h hp _
  annulus k hk := by
    have one : stageCut (rad (C.horn p k)) = 1 := by
      rw [horn_rad h hp]
      exact stageCut_one ⟨(le_div_iff₀ hp).mpr (by linarith [hk.1]),
        (div_le_iff₀ hp).mpr (by linarith [hk.2])⟩
    refine Matrix.ext_of_mulVec_single fun j => funext fun i => ?_
    rw [pad_play _ hp, ← head_metric, h.root, one, horn_rad h hp, one_mul,
      mul_div_cancel₀ _ hp.ne', Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Complex.real_smul]

end Cell

variable [Request] [Design] [Scene] [Stage]
  {C : Hy Cell} {p t : Hy ℝ}

/-! ## Perturbing the pad -/

section
open SmoothBranching.Extensions

open _root_.Filter Topology

theorem solder_limit [StageDuo] (z : Hy ESU) :
    Tendsto (fun (_ : UIdx) => bothSolder pump z) uf (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  simp only [dist_eq_norm]
  change Ev (‖bothSolder pump z - 1‖ < ε)
  ugrow [solder_small z, he]

omit [Request] [Design] [Scene] [Stage] in
private theorem cov_limit {ξ : Hy (V 3)} (h : Ev (stageCut (rad ξ) ≠ 0)) :
    ∃ η, η ≠ 0 ∧ Tendsto (fun (_ : UIdx) => ξ) uf (𝓝 η) := by
  have c := (isCompact_closedBall (0 : V 3) (2^24)).inter_right
    (isClosed_le (continuous_const (y := 1/2^24)) continuous_rad)
  obtain ⟨η, hη, hlim⟩ := c.ultrafilter_le_nhds (ultra.map fun (_ : UIdx) => ξ)
    (le_principal_iff.mpr <| h.mono <| fun hn =>
      ⟨mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans (stageCut_supp hn).2),
        (stageCut_supp hn).1⟩)
  refine ⟨η, ?_, hlim⟩
  have a : 1/2^24 ≤ rad η := hη.2
  intro he
  rw [he, rad_zero] at a
  norm_num at a

theorem root_lip [StageDuo] (z w : Hy ESU) (s : Hy Sense)
    {ξ : Hy (V 3)} (h : Ev (stageCut (rad ξ) ≠ 0)) :
    |hroot (bothMetric z) s ξ - hroot (bothMetric w) s ξ| ≲
      ‖bothSolder pump z - bothSolder pump w‖ := by
  obtain ⟨η, hne, hv⟩ := cov_limit h
  let G := fun y : Mat 4 4 × V 3 => y.1ᵀ * ESU.eta * y.1
  have hG : Ray.RootOpen (G (1,η)) := by
    simpa [G] using Ray.eta_reg.base
  have c : ContDiffAt ℝ 1 (fun y s => hroot (G y) s y.2) (1,η) :=
    contDiffAt_pi.mpr fun a => hG.cd_hroot a (by
      unfold G
      exact ((contDiffAt_fst.matrix_transpose).matrix_mul contDiffAt_const).matrix_mul
        contDiffAt_fst)
      contDiffAt_snd hne
  obtain ⟨K,t,ht,hk⟩ := c.exists_lipschitzOnWith
  have l (x : Hy ESU) : Ev ((bothSolder pump x,ξ) ∈ t) :=
    ((solder_limit x).prodMk_nhds hv) ht
  have e : Ev (|hroot (bothMetric z) s ξ - hroot (bothMetric w) s ξ| ≤
      K * ‖bothSolder pump z - bothSolder pump w‖) := by
    filter_upwards [l z,l w] with _ hz hw
    have d := hk.dist_le_mul _ hz _ hw
    rw [Prod.dist_eq] at d
    simp only [dist_self, max_eq_left (norm_nonneg _), dist_eq_norm] at d
    exact (norm_le_pi_norm _ s).trans d
  ugrow [e]

end

variable [LocalGeoAPI]

theorem pad_lip [StageDuo] [StageOK] (hc : Studio C) (hp : High C p)
    {z : Hy ESU} (hz : Here .cyl C ⊤ z) (k : Hy (Λ 3)) (v : Hy WaveVal) (i : Hy WaveIx) :
    ‖(((C.pad p z).value k - (C.pad p C.vertex).value k) *ᵥ v) i‖ ≲
      (p*C.R) * ‖v i‖ := by
  let ξ : Hy (V 3) := C.horn p k
  let a : Hy ℝ := stageCut (rad ξ)
  let d : Hy ℝ := hroot (bothMetric z) i.1 ξ - hroot (bothMetric C.vertex) i.1 ξ
  have e : Ev (‖(((C.pad p z).value k - (C.pad p C.vertex).value k) *ᵥ v) i‖ =
      |a * p * d| * ‖v i‖) := by
    filter_upwards [hp.fast.1] with _ h
    have hp : 0 < p := by linarith
    rw [Matrix.sub_mulVec, Pi.sub_apply, C.pad_play hp, C.pad_play hp, ← sub_mul,
      ← Complex.ofReal_sub, ← mul_sub, norm_mul, Complex.norm_real]
    rfl
  have r : a*d ≲ C.R := by
    by_cases h : Ev (a = 0)
    · ugrow [h]
    · have v : Ev (|a| ≤ 1) := .of_forall (stageCut_bound _)
      have w : |d| ≲ C.R := (root_lip z C.vertex i.1 (ξ := ξ) (ev_not.mpr h)).trans
        (hz.solder hc)
      ugrow [w, v]
  ugrow [e,r]

variable [Kit] [KitSym]

/-! ## Snap freezing on the slice -/

def pegOp [KitPt] (p t : ℝ) := ringOp stageCut p ⊚ sliceH t

omit [LocalGeoAPI] [Kit] in
theorem InTune.pad_finite (hc : InTune C) (hp : High C p) (z : Hy ESU) :
    Ev (C.pad p z).Finite := by
  filter_upwards [hc.round.spherical,hp.fast.1] with _ h e
  exact Cell.pad_finite h (by linarith) _

omit [LocalGeoAPI] in
theorem InTune.pad_freeze [Harness.Path] (hc : InTune C) (hp : High C p) (t : Hy ℝ) :
    Freeze .space C p (1 * p ^ (1 : ℝ)) 2 (pegOp p t)
      (ringSym stageCut p (fun q => Harness.ham (t,q)))
      (C.pad p (t,1)) where
  studio := hc.toStudio
  high := hp
  cost := by ugrow [hp.fast,hc.scale.fast,faint_coarse]
  snap := (Harness.Path.tension.roll t).left ring_stageCut hp.fast.1
  finite := hc.pad_finite hp _
  mode := .of_forall (fun _ => rfl)

variable [Harness.Path] [BaseAPI]

omit [KitSym] [LocalGeoAPI] [BaseAPI] in
theorem peg_exact (hp : High C p) (t : Hy ℝ) {x : Hy (SField WaveIx)}
    (hx : Ev (Registered p x)) :
    Ev (pegOp p t x = sliceH t x) := by
  filter_upwards [h_support t hx,hp.fast.1] with _ h hp
  funext j
  rw [pegOp,ringOp,MatOp.diag_mul_ap,MatOp.diag_ap]
  by_cases hj : sliceH t x j = 0
  · rw [hj,mul_zero]
  · have b := h j hj
    have h' : 0 < p := by linarith
    rw [stageCut_one, Complex.ofReal_one, one_mul]
    exact ⟨(le_div_iff₀ h').mpr (by linarith [b.1]),(div_le_iff₀ h').mpr b.2⟩

variable [RakeData] [RakeBasic] [RakePositive]
  [KernelAPI] [SnapAPI] [SnapFleetTorus]

namespace Flute
variable (h : Flute C p) (hc : InTune C)
include h hc

/-- Comparing the slice action to the dial frozen at the slice's pole. -/
theorem slap_pole {b : Ensemble C p} (hb : ‖b‖ ≲[faint] 1)
    (ht : During C t) (hp : Ev (Plays (C.castList p) b)) :
    lpNorm (slap C (C.pad p (t,1)) t ((C.rake p).synth t b)) 2 tvol ≲[faint] C.R⁻¹ := by
  let x : Hy (SField WaveIx) := (C.rake p).synth t b
  have rg : Ev (Registered p x) := h.register t b
  have v := (hc.pad_freeze h.high t).apply (u := x) (h.synth_link hb ht hp)
    (by ugrow [h.high.fast])
    (rg.mono fun hv => hv.fin.fits _)
    ((placard_cont (rg.mono fun hv => hv.fin)).mono fun hv => hv.aestronglyMeasurable)
  have he := peg_exact h.high t rg
  have cont : Ev (Continuous (stoFn (pegOp p t x))) := by
    filter_upwards [he,h_finite t rg] with _ he hf
    rw [he]; exact continuous_stoFn (hf.fits _)
  have d := v.pull_diff hc.toArena
    (by change 1 ≲[coarse] C.R ^ 3 * ((1*p^(1:ℝ)) * p^3 * p^(1.5 : ℝ))
        ugrow [hc.scale.fast, h.high.fast, faint_coarse])
    (.of_forall trivial) cont (.of_forall (Dial.continuous ..))
  let M : Hy SliceDial := C.pad p (t,1)
  change lpNorm (placard C (pegOp p t x) - M.play (placard C x)) 2 tvol ≲[faint]
    √(C.R ^ 3) * dust * (C.R ^ 3 * (1 * p^(1:ℝ) * p^3 * p^(1.5:ℝ))) at d
  have e : Ev (lpNorm (slap C M t x) 2 tvol =
      lpNorm (placard C (pegOp p t x) - M.play (placard C x)) 2 tvol) := by
    filter_upwards [he] with _ he
    rw [he]; rfl
  ugrow [e,d,h.scale.fast,h.high.fast,h.scale.dust_scale,dust_scale]

theorem stand [StageDuo] [StageOK] : CanStand C p (C.pad p C.vertex) where
  model := by
    filter_upwards [h.high.fast.1,hc.round.spherical] with _ he hr
    exact Cell.pad_model hr (by linarith)
  compare t ht b hp hb := by
    have hz : Here .cyl C ⊤ (t,1) := (hc.peg .space).join hc.toArena ht.now
    have rg := h.register t b
    have : Nonempty WaveIx := ⟨.pos,0,0⟩
    have v := Dial.sub_rate (D := p*C.R) (b := faint)
      (hc.pad_finite h.high (t,1)) (hc.pad_finite h.high C.vertex)
      (fun k v i => by ugrow [pad_lip hc.toStudio h.high hz k v i])
      ((placard_cont (C := C) (rg.mono fun h => h.fin)).mono fun hv => memLp_tvol hv _)
    have l := h.slap_pole hc hb ht hp
    unfold slap at l ⊢
    have m := board_triangle (placard_cont (h_finite t rg)) (.of_forall (Dial.continuous ..))
      l v
    ugrow [m, h.scale.fast,h.high.fast,h.mass_placard t b,hb]

end Flute

/-! ## Supply and final session contract -/

variable [Pace] [Timing]
variable [StageOK] [StageDuo] [KitSymOK] [TimeAPI]
variable [SlotAPI] [AlphaAPI] [LabelAPI]
variable [Yard] [YardOptics] [Soft.Geo.Match] [Ray.FlowTheory] [Ray.ShortTheory]
variable [Leak.Rays.Stripe] [Leak.Rays.RayShape] [VertexAPI] [RakeDynamics]

theorem Valid.supply [Span] [GoodSpan] {i : HPane} (hv : Valid i C) : Supply i C where
  tune := hv.studio.tune
  input hp hx := by
    have hc := hv.studio.tune
    have h := (hc.motion hp.toHigh).flute
    have hr := h.ready (h.stand hc)
    obtain ⟨l,c,j⟩ := hr.input (h.handles h.solo) hc hv hp.toHigh hx
    exact ⟨l, ⟨c,hp⟩, j⟩

variable [RawKit] [TieSym] [BandsAPI] [CutAPI] [Mosaic] [MosaicOK] [BeamAPI] [TieKernelAPI]
variable [IncidenceAPI] [SpectralAPI] [Primitive] [KitPencil] [ExtractionBandsAPI]
variable [RawBasic] [Pencil.API] [ThroughAPI]

theorem sessionThm : SessionAPI where
  estimates hv := hv.supply.estimates

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Core.sessionThm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
