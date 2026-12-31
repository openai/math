module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.BootDefs
import Mathlib.Topology.Order.IntermediateValue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Iteration -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyGlue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- internal

/-!
# Periodic bootstrap (V E5, N4.2; Drift)

Produce a periodic corrected solution of the exterior problem on a fixed
ball. Trial solves in a collar; cap channels only. **No stability hypothesis.**
Instead assume an improvement and a uniqueness principle as in
`boot_periodic`. See also BootDefs.

Proof by solving arbitrarily long slabs, enforcing bootstrap bounds all
along, then compactness and uniqueness.

* Energy observable: `probe`. Close the value and energy tests simultaneously
  using slice convergence.
* `of_long`: finishing step sufficiency, by compactness in late blocks.
* Continuation engine up to `Setup.arbitrarily_long`: work on the torus at
  energy regularity while persisting high regularity separately on each finite
  slab, transferring to physical space and invoking improvement.
* Validation for our trial (`Host.setup`): margins and tapers, torus equation
  for the correction (using clipped histories), bounds via compact reading
  parameters, physical transfer. The continuity needed for the finishing step
  is `trial_closed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false

-- begin internal

noncomputable section

set_option synthInstance.maxSize 512
open scoped Accelerate
open Set Filter Topology

namespace Boot
open Extensions
open scoped EO
open ER Torus
open Wave hiding tube
open Cyl hiding slab

variable {a b L R B M S : ℝ} {q n : ℕ} {s : Settings} {g : TenF} {x : X 4}

/-! ## Energy test for unrolled fields

For spatially supported fields, the probe defining `Energy` is spatially
supported as well. We record continuity of these tests, close bootstraps
with them, and convert them to an unscaled Sobolev bound on the torus.
No sharp estimate of that bound is needed.
-/

section

open MeasureTheory

variable {w : TenF} {t r : ℝ} {d : List (Fin 3)}

/-- Energy observable as a spacetime field. -/
def probe (w : TenF) (d : List (Fin 3)) :=
  let u := pds (d.map Fin.succ) w
  jet u (pd 0 u)

def word (d : List (Fin 3)) : Option (Fin 4) → List (Fin 4)
  | none => d.map Fin.succ
  | some i => i :: d.map Fin.succ

theorem word_length (hd : d.length ≤ q) (i) : ((word d i).length : ℕ∞) ≤ (q + 1 : ℕ) := by
  norm_cast
  cases i <;> simp only [word, List.length_map, List.length_cons] <;> omega

theorem probe_word (w d x i) : probe w d x i = pds (word d i) w x := by
  rcases i with _ | i
  · rfl
  · cases i using Fin.cases <;> rfl

theorem probe_eq (hd : d.length ≤ q) {w' : TenF} (h : JEq x (q + 1 : ℕ) w w') :
    probe w d x = probe w' d x := by
  funext i
  rw [probe_word, probe_word]
  exact h.jets _ (word_length hd i)

theorem probe_cv (hd : d.length ≤ q) {v : ℋ TenF} {y : ℋ (X 4)}
    (h : CvJet (q + 1 : ℕ) v y w x) :
    CvJet 0 (probe v d) y (probe w d) x := by
  refine CvJet.pi fun i => ?_
  simp only [probe_word]
  exact h.pds _ (by rw [zero_add]; exact word_length hd i)

variable {y : X 3}

/-- The probe components are spatial partials of the data pair. -/
def obs (d : List (Fin 3)) (z : YData (Ten ℝ)) (y : X 3) : Option (Fin 4) → Ten ℝ
  | none => pds d z.1 y
  | some i => Fin.cases (pds d z.2 y) (fun s => pds (s :: d) z.1 y) i

theorem probe_obs (hd : d.length ≤ q) (hw : CAt (q + 1 : ℕ) w (X.cons t y)) :
    probe w d (X.cons t y) = obs d (ydata w t) y := by
  funext i
  rw [probe_word]
  rcases i with _ | i
  · exact (pds_slice d (hw.lower (by enat_omega))).symm
  cases i using Fin.cases with
  | succ j => exact (pds_slice (j :: d) (hw.lower (by rw [List.length_cons]; enat_omega))).symm
  | zero =>
    apply Eq.symm
    refine (pds_slice d (hw.pd 0 (by enat_omega))).trans ?_
    change pds _ (pds [0] w) _ = _
    rw [← pds_append]
    exact pds_perm (List.perm_append_singleton ..) (hw.lower (by
      simp only [List.length_append, List.length_map, List.length_singleton]
      enat_omega))

def level (w : TenF) (d) (t : ℝ) := norm2 volume (slice (probe w d) t)

/-- Energy and value tests on one time slice. -/
def Check (q : ℕ) (S M B : ℝ) (w : TenF) (t : ℝ) : Prop :=
  (∀ d : List (Fin 3), d.length ≤ q → level w d t ≤ M * S ^ d.length) ∧
    (∀ y, ‖slice w t y‖ ≤ B)

def SliceReg (q : ℕ) (w : TenF) (t : ℝ) := ∀ y, CAt (q + 1 : ℕ) w (X.cons t y)

def Supported (R : ℝ) (w : TenF) := ∀ x, R < rad x → w x = 0

theorem probe_outside (hs : Supported R w) (he : y ∉ ball R) :
    probe w d (X.cons t y) = 0 := by
  have hz : w =ᶠ[𝓝 (X.cons t y)] (fun _ => 0) := by
    have hr : R < rad (X.cons t y) := by rw [rad_cons]; exact not_le.mp he
    exact (continuous_rad.continuousAt.eventually (lt_mem_nhds hr)).mono fun x hx => hs x hx
  funext i
  rw [probe_word, pds_congr _ hz]
  exact pds_zero _

theorem probe_mem (h : SliceReg q w t) (hs : Supported R w) (hd : d.length ≤ q) :
    MemLp (slice (probe w d) t) 2 volume := by
  refine Continuous.memLp_of_hasCompactSupport ?_
    (.of_support_subset_isCompact (ball_compact R)
      (fun _ hy => by_contra fun he => hy (probe_outside hs he)))
  exact continuous_iff_continuousAt.mpr fun y =>
    (probe_cv hd (CvJet.fixed (h y) cv_const)).reg.continuousAt.comp
      (cAt_cons (k := 0) t y).continuousAt

theorem initial (h : SliceReg q w t) (hi : ydata w t = 0)
    (hS : 0 < S) (hM : 0 < M) (hB : 0 < B) :
    Check q S M B w t := by
  constructor
  · intro d hd
    have hz : slice (probe w d) t = fun _ => 0 := by
      funext y i
      rw [slice, probe_obs hd (h y), hi]
      rcases i with _ | i
      · exact pds_zero _
      cases i using Fin.cases <;> exact pds_zero _
    rw [level, hz, norm2_zero']
    positivity
  · intro y
    have hz : slice w t y = 0 := congrFun (congrArg Prod.fst hi) _
    simpa only [hz, norm_zero] using hB.le

/-- Slice convergence needed to pass these checks to limits. -/
structure SliceCv (q : ℕ) (R : ℝ) (v : ℋ TenF) (τ : ℋ ℝ) (w : TenF) (t : ℝ) : Prop where
  time : Cv τ t
  supp : Ev (Supported R v)
  supp₀ : Supported R w
  jets (y : ℋ (X 3)) (z : X 3) : Cv y z → CvJet (q + 1 : ℕ) v (X.cons τ y) w (X.cons t z)

namespace SliceCv
variable {v : ℋ TenF} {τ : ℋ ℝ}

theorem fixed (hs : Supported R w) (h : SliceReg q w t) (ct : Cv τ t) :
    SliceCv q R w τ w t :=
  ⟨ct, Ev.all hs, hs, fun _ z cy => CvJet.fixed (h z) (ct.xcons cy)⟩

theorem level_cv (h : SliceCv q R v τ w t) (hd : d.length ≤ q) :
    Cv (level v d τ) (level w d t) := by
  refine (cv_integral_of_cvJet (ball_compact R) (k := 0) ?_ ?_ ?_).sqrt
  · intro y _ z _ cy
    have i : CvJet 0 (X.cons τ) y (X.cons t) z :=
      ((CvJet.const h.time).prodMk (CvJet.id cy)).smooth X.contDiff_cons.contDiffAt
    exact ((probe_cv hd (h.jets y z cy)).comp i).smooth
      ((contDiff_zero.mpr (continuous_norm.pow 2)).contDiffAt)
  · exact h.supp.mono fun hs _ he => by rw [slice, probe_outside hs he, norm_zero]; norm_num
  · intro _ he
    rw [slice, probe_outside h.supp₀ he, norm_zero]; norm_num

theorem closed (h : SliceCv q R v τ w t) (he : Ev (Check q S M B v τ)) :
    Check q S M B w t :=
  ⟨fun _ hd => (h.level_cv hd).mem_closed isClosed_Iic (he.mono fun e => e.1 _ hd),
    fun z => Cv.mem_closed (h.jets z z cv_const).val.norm isClosed_Iic (he.mono fun e => e.2 z)⟩

theorem near (h : SliceCv q R v τ w t)
    (hS : 0 < S) (hM : 0 < M) (hB : 0 < B) (he : Check q S (M / 2) (B / 2) w t) :
    Ev (Check q S M B v τ) := by
  apply Ev.and
  · refine Ev.forall_words fun d hd => (h.level_cv hd).eventually (ge_mem_nhds ?_)
    exact (he.1 d hd).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hM) (pow_pos hS _))
  · have on_ball : Ev (∀ y ∈ ball R, ‖slice v τ y‖ ≤ B) := by
      refine Ev.forall_imp.mpr fun y hy => ?_
      obtain ⟨z, _, c⟩ := exists_cv_mem (ball_compact R) hy
      exact (h.jets y z c).val.norm.eventually (ge_mem_nhds ((he.2 z).trans_lt (half_lt_self hB)))
    evt [on_ball, h.supp] with hon hs
    intro y
    rcases le_or_gt (len y) R with hy | hy
    · exact hon y hy
    · rw [slice, hs _ (by simpa), norm_zero]
      exact hB.le

end SliceCv

theorem check_iff : Check q S M B w t ↔
    Energy q S w t M ∧ (∀ y, ‖slice w t y‖ ≤ B) := Iff.rfl

/-- A solution with zero initial data already passes all tests. Indeed, the times
when `Check` holds make a closed set, while `Improves` lets us advance the bootstrap. -/
theorem close (hab : a ≤ b) (hS : 0 < S) (hM : 0 < M) (hB : 0 < B)
    {s : Settings} (hi : Improves q S M B R a L s g)
    (hw : COn (q + 5 : ℕ) w (strip a b)) (hs : ∀ x, R < rad x → w x = 0)
    (he : ∀ x ∈ tube R, x ∈ strip a b → (s.repeated a L).F (g + w) x = 0)
    (hz : ydata w a = 0) :
    Corrects q S M B R a L s g (Icc a b) w := by
  have reg t (ht : t ∈ Icc a b) : SliceReg q w t :=
    fun _ => (hw _ ht).lower (by enat_omega)
  let D := {t | Check q S M B w t}
  have sol t (ht : t ≤ b) (hd : Icc a t ⊆ D) :
      Corrects q S M B R a L s g (Icc a t) w :=
    { reg := fun x hx => hw x ⟨hx.1, hx.2.trans ht⟩
      supp := hs
      solves := fun x hx hu => he x hx ⟨hu.1, hu.2.trans ht⟩
      energy := fun _ hv => (check_iff.mp (hd hv)).1
      safe := fun x hx => by simpa only [slice, X.cons_tail] using (hd hx).2 x.tail }
  have ha := left_mem_Icc.mpr hab
  apply sol _ le_rfl
  have hc : IsClosed (D ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨v, cv, hv⟩ := exists_follows (mem_closure_iff_frequently.mp ht)
    have hx := Cv.mem_closed cv isClosed_Icc (hv.mono fun e => e.2)
    exact ⟨(SliceCv.fixed hs (reg _ hx) cv).closed (hv.mono fun e => e.1), hx⟩
  apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (initial (reg _ ha) hz hS hM hB)
  intro t ht hd
  have e : Check q S (M / 2) (B / 2) w t := by
    rcases ht.1.eq_or_lt with eq | lt
    · rw [← eq]
      exact initial (reg _ ha) hz hS (half_pos hM) (half_pos hB)
    · exact check_iff.mpr (hi t lt w hz (sol t ht.2.le hd))
  exact mem_nhdsWithin_of_mem_nhds (eventually_of_follows fun _ cv =>
    (SliceCv.fixed hs (reg _ ⟨ht.1, ht.2.le⟩) cv).near hS hM hB e)

/-! ## Bounding the torus data norm by the unrolled energy -/

private def charge (q : ℕ) (S M : ℝ) := M * (1 + S) ^ q

private def rate (q : ℕ) (S M : ℝ) (n : ℕ) :=
  writeCost 3 n * (Real.sqrt (hWords 3 n).card * charge q S M)

private theorem norm_by_probe (hS : 0 < S) (hM : 0 < M)
    (hw : SliceReg q w t) (hs : Supported R w) (he : Energy q S w t M)
    {n : ℕ} {f : X 3 → Ten ℝ} (hf : Has n f) (hc : ∀ y, CAt n f y)
    (hp : ∀ e : List (Fin 3), e.length ≤ n → ∃ d : List (Fin 3), d.length ≤ q ∧
      ∃ i, ∀ y ∈ cube 3, pds e f y = probe w d (X.cons t y) i) :
    hnorm n f ≤ rate q S M n := by
  refine hf.hnorm_le.trans (mul_le_mul_of_nonneg_left (hNorm_bound n f _ ?_)
    (writeCost_nonneg ..))
  intro e hne
  obtain ⟨d, hd, i, hp⟩ := hp e hne
  have cp y : CAt e.length f y := (hc y).lower (by exact_mod_cast hne)
  have c : Continuous (pds e f) :=
    continuous_iff_continuousAt.mpr fun y => ((cp y).pds (l := 0) e (by simp)).continuousAt
  rw [(hf.hOn (isBounded_cube 3)).1.pds_eq hne (fun y _ => cp y),
    ← norm2_eq_lpNorm c.aestronglyMeasurable]
  have hm := probe_mem hw hs hd
  exact calc
    _ ≤ norm2 (volIn (cube 3)) (slice (probe w d) t) := by
      refine norm2_mono_ae (hm.restrict _) ?_
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
      rw [hp y (interior_subset hy)]
      exact norm_le_pi_norm _ i
    _ ≤ level w d t := norm2_restrict_le hm _
    _ ≤ M * S ^ d.length := he d hd
    _ ≤ charge q S M :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hS.le (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right hS.le) hd)) hM.le

/-- Energy bound on the physical cut yields Y bound on the torus for supported trails.
On the cube, spatial words needed for Y are components of `probe`, by `probe_obs`. -/
theorem y_bound (q : ℕ) (hS : 0 < S) (hM : 0 < M) (c : Taper r R) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ {w : TenF},
      COn (q + 1 : ℕ) w (strip a b) → Keeps r (Icc a b) w →
      ∀ t ∈ Icc a b, Energy q S (c.cut w) t M → YHas (q + 1) (ydata w t) →
      ynorm (q + 1) (ydata w t) ≤ C := by
  refine ⟨max (max (rate q S M (q + 1)) (rate q S M q)) 1,
    lt_max_of_lt_right zero_lt_one, ?_⟩
  intro a b hab w hw hs t ht he hd
  have hx y : X.cons t y ∈ strip a b := ht
  have hp d (hlen : d.length ≤ q) y (hy : y ∈ cube 3) :
      probe (c.cut w) d (X.cons t y) = obs d (ydata w t) y := by
    rw [probe_eq hlen (c.cut_jets hs hab hw (hx y) (by simpa)),
      probe_obs hlen (hw _ (hx y))]
  have reg : SliceReg q (c.cut w) t := fun y => c.cut_reg hw _ (hx y)
  have supp : Supported R (c.cut w) := fun _ hx => (c.cut_zero w hx.le).eq_of_nhds
  refine le_max_of_le_left (max_le_max ?_ ?_)
  · refine norm_by_probe hS hM reg supp he hd.1
      (fun y => cAt_slice (hw _ (hx y))) ?_
    rintro (_ | ⟨j, d⟩) hlen
    · refine ⟨[], Nat.zero_le _, none, fun y hy => ?_⟩
      rw [hp _ (Nat.zero_le _) y hy]
      rfl
    · have hl : d.length ≤ q := Nat.le_of_succ_le_succ hlen
      exact ⟨d, hl, some j.succ, fun y hy => by rw [hp d hl y hy]; rfl⟩
  · refine norm_by_probe hS hM reg supp he hd.2
      (fun y => cAt_slice ((hw _ (hx y)).pd 0 (by push_cast; exact le_rfl))) ?_
    exact fun d hl => ⟨d, hl, some 0, fun y hy => by rw [hp d hl y hy]; rfl⟩

end

/-! ## Finishing periodic bootstraps from long solutions

Use translation into late blocks and classical compactness.
-/

section
variable {w : TenF} {I : Set ℝ}

variable (hp : s.Periodic L) (hg : Periodic g L) (hL : 0 < L)

theorem checks (h : Corrects q S M B R a L s g I w) :
    ∀ t ∈ I, Check q S M B w t :=
  fun t ht => check_iff.mpr ⟨h.energy t ht, fun _ => h.safe _ ht⟩

theorem probe_shift (w d t) : probe (shift t w) d = shift t (probe w d) := by
  funext x i
  rw [probe_word, pds_shift, shift, shift, probe_word]

theorem slice_shift {A : Type} (f : X 4 → A) (t τ) : slice (shift τ f) t = slice f (t + τ) := by
  funext y
  simp only [slice, shift, ← X.cons_add, add_zero]

theorem check_shift (w τ t) :
    Check q S M B (shift τ w) t ↔ Check q S M B w (t + τ) := by
  simp only [Check, level, probe_shift, slice_shift]

include hp hg hL in
theorem transfer (h : Corrects q S M B R a L s g I w) (m : ℤ)
    {J : Set ℝ} (hm : MapsTo (· + m * L) J I) :
    Corrects q S M B R a L s g J (shift (m * L) w) where
  reg _ hx := cAt_translate (h.reg _ (hm hx))
  supp x hr := h.supp _ ((rad_shift x (m * L)).symm ▸ hr)
  solves x hx ht := by
    have e : shift (m * L) (g + w) = g + shift (m * L) w := by
      funext y
      simp only [shift, Pi.add_apply, hg.int_mul m y]
    rw [← ((hp.move a hL m).F (Match.of_eq e)).shift_eq]
    apply h.solves _ _ (hm ht)
    exact tube_mem.mpr ((rad_shift x (m * L)).trans_le hx)
  energy t ht := ((check_shift ..).mpr (checks h _ (hm ht))).1
  safe _ hx := h.safe _ (hm hx)

theorem lower {j : ℕ} (h : Corrects q S M B R a L s g I w) (hj : j ≤ q) :
    Corrects j S M B R a L s g I w :=
  { h with
    reg := h.reg.lower (by enat_omega)
    energy := fun t ht d hd => h.energy t ht d (hd.trans hj) }

/-- Closure of the equation under classical compact convergence of
corrections. Only need hyperbolicity at the limit point, via the value test. -/
def Closed (s : Settings) (g : TenF) (R a L B : ℝ) : Prop :=
  ∀ {v : ℋ TenF} {w : TenF}, JetsCv 2 univ v w →
    ∀ x ∈ tube R, ‖w x‖ ≤ B → Ev ((s.repeated a L).F (g + v) x = 0) →
      (s.repeated a L).F (g + w) x = 0

theorem limit {I' : ℋ (Set ℝ)} {w' : ℋ TenF} (hc : Closed s g R a L B)
    (h : Ev (Corrects q S M B R a L s g I' w')) (hI : ∀ t : ℝ, Ev (t ∈ I'))
    (cv : JetsCv (q + 5 : ℕ) univ w' w) :
    Corrects q S M B R a L s g univ w := by
  have cj (x : ℋ (X 4)) y (cx : Cv x y) :=
    cv x (Ev.all (mem_univ _)) y (mem_univ _) cx
  have hw x := cj x x cv_const
  have hs : Supported R w := fun x hx =>
    Cv.mem_closed (hw x).val isClosed_singleton (h.mono fun e => e.supp x hx)
  have ck t : Check q S M B w t := by
    have cvslice : SliceCv q R w' t w t :=
      ⟨cv_const, h.mono fun e => e.supp, hs,
        fun _ _ cy => (cj _ _ (cv_const.xcons cy)).lower (by enat_omega)⟩
    exact cvslice.closed ((h.and (hI t)).mono fun e => checks e.1 t e.2)
  have safe x : ‖w x‖ ≤ B := by simpa [slice] using (ck (x 0)).2 x.tail
  exact {
    reg := fun x _ => (hw x).reg
    supp := hs
    solves := fun x hx _ => hc (fun y _ z _ cy => (cj y z cy).lower (by enat_omega))
      x hx (safe x) ((h.and (hI _)).mono fun e => e.1.solves x hx e.2)
    energy := fun t _ => (ck t).1
    safe := fun x _ => safe x }

include hp hg hL in
/-- Arbitrarily long bootstrap solutions, one extra jet bound, and uniqueness among
eternal solutions in the bounds suffice to finish. Shift to the middle and extract. -/
theorem of_long (hc : Closed s g R a L B)
    (hl : ∃ C, ∀ t : ℝ, ∃ b, t ≤ b ∧ ∃ w, Corrects q S M B R a L s g (Icc a b) w ∧
      JetsBd (q + 6 : ℕ) w (strip a b) C)
    (hu : ∀ w v, Corrects q S M B R a L s g univ w →
      Corrects q S M B R a L s g univ v → w = v) :
    ∃ w, Corrects q S M B R a L s g univ w ∧ Periodic w L := by
  obtain ⟨C, hC⟩ := hl
  have many (N : ℕ) : ∃ w, Corrects q S M B R a L s g (Icc (-N : ℝ) N) w ∧
      JetsBd (q + 6 : ℕ) w (strip (-N : ℝ) N) C := by
    obtain ⟨m, hm⟩ := exists_int_gt ((a + N) / L)
    have e := (div_lt_iff₀ hL).mp hm
    obtain ⟨b, hb, w, hw, hd⟩ := hC (N + m * L)
    have mm : MapsTo (· + m * L) (Icc (-N : ℝ) N) (Icc a b) :=
      fun x hx => ⟨by linarith only [hx.1, e], (add_le_add_left hx.2 _).trans hb⟩
    exact ⟨_, transfer hp hg hL hw m mm, jbd_shift _ hd (fun _ hx => mm hx)⟩
  choose w' hw hd using many
  let I' : ℋ (Set ℝ) := Icc (-Cur.n : ℝ) Cur.n
  have ev (z : ℋ ℝ) y (cz : Cv z y) : Ev (z ∈ I') := by
    obtain ⟨N, hN⟩ := exists_nat_gt |y|
    have h₁ := Cv.ev cz.abs (ge_mem_nhds hN)
    exact (h₁.and (follows_n.ev (eventually_ge_atTop N))).mono fun e =>
      abs_le.mp (e.1.trans (Nat.cast_le.mpr e.2))
  obtain ⟨w, cv⟩ := extract (k := (q + 5 : ℕ)) (Ev.all (hd Cur.n))
    (fun z y cz => ev _ _ (cz.post (continuous_apply 0).continuousAt))
  have h := limit hc (Ev.all (hw Cur.n)) (fun t => ev t t cv_const) cv
  have ht := transfer hp hg hL h 1 (J := univ) (fun _ _ => trivial)
  rw [Int.cast_one, one_mul] at ht
  exact ⟨w, h, congrFun (hu _ _ ht h)⟩

end

/-! ## Cauchy helpers -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {u v : X 4 → E}

theorem by_data (he : EqOn (ydata u) (ydata v) I) : EqOn u v (slab I) := by
  intro x hx
  simpa [ydata, slice] using congrArg (fun d => d.1 x.tail) (he (show x 0 ∈ I from hx))

theorem y_sup {y : ℝ → YData E} (hy : YPath n (Icc a b) y) :
    ∃ M, ∀ t ∈ Icc a b, ynorm n (y t) ≤ M :=
  isCompact_Icc.bddAbove_image hy.ynorm |>.imp fun _ h _ ht => h ⟨_, ht, rfl⟩

variable (E) [FiniteDimensional ℝ E] in
theorem y_jet (hn : 3 ≤ n) :
    ∃ C ≥ 0, ∀ {d : YData E}, YHas n d → ∀ x, ‖d.jet x‖ ≤ C * ynorm n d := by
  refine ⟨embedCost 3 0 ↑(n - 1 : ℕ) * ‖YFld.jet (E := E) hn‖,
    mul_nonneg (embedCost_nonneg ..) (norm_nonneg _), fun h x => ?_⟩
  rw [mul_assoc]
  apply (h.jet_bd hn).eval _ x
  exact lt_of_lt_of_le (by norm_num : _ < ((2 : ℕ) : ℝ)) (Nat.cast_le.mpr (by omega))

theorem source_zero (n : ℕ) (h : 0 ≤ M) :
    ∀ t ∈ I, Torus.hnorm n (slice (0 : X 4 → E) t) ≤ M := by
  intro _ _
  change Torus.hnorm _ 0 ≤ _
  simpa
end

section
variable {ι : Type} [Fintype ι] {I : Set ℝ} {Q : QEq ι}
  {w : X 4 → ι → ℝ} {r : ℝ}

theorem sol_acc (h : QSol n I Q 0 w) :
    ∀ x ∈ slab I, pds [0, 0] w x = Q.acc w x := by simpa using h.eqn

theorem sol_per (h : QSol n I Q 0 w) : SPer I w :=
  fun _ ht => (h.path.has _ ht).1.per

theorem sol_lower (h : QSol n I Q 0 w) {k} (hk : k ≤ n) : QSol k I Q 0 w :=
  { h with path := h.path.lower hk }

theorem sol_persist (hab : a < b) (hn : 10 ≤ n)
    (hw : QSol 10 (Icc a b) Q 0 w)
    (hp : QPer (Icc a b) Q)
    (hr : 0 < r) (ht : QTube n (Icc a b) Q (ydata w) r M)
    (hi : YHas n (ydata w a)) :
    QSol n (Icc a b) Q 0 w := by
  obtain ⟨C, hC⟩ := y_sup hw.path
  let D := max (max M (b - a)) (max C (ynorm n (ydata w a)))
  obtain ⟨_, _, p⟩ := cauchy_persistence ι n hn r D hr
  have le : b - a ≤ D := le_max_of_le_left (le_max_right ..)
  exact (p hab le (left_mem_Icc.mpr hab.le) hw
    (fun t h => (hC t h).trans (le_max_of_le_right (le_max_left ..)))
    hp (fun t h x z g => (ht t h x z g).mono (le_max_of_le_left (le_max_left ..)))
    hi (le_max_of_le_right (le_max_right ..)) HPath.zero
    (source_zero _ ((sub_nonneg.mpr hab.le).trans le))).1

end

/-! ## Uniform continuation -/

/-- Interface for the continuation engine.

* Equation `Q W` on the torus with input (physical correction history) W.
  Acceleration has strict delay in W; only need agreement from a,
  as we start exactly at block start.
* Fence for any history: enforce support (at radius ρ) by propagation.
  Use taper `cut` to transfer from torus to physical.
* Bounds near a given range of state values (for bounded first jet);
  μ spare margin for local existence.
* `physical`: torus solution with required support, value range, and history
  taken from the solution itself transfers to a physical solution. -/
structure Setup (q : ℕ) (S M B R a L : ℝ) (s : Settings) (g : TenF) where
  order : 20 ≤ q
  scale : 0 < S
  mass : 0 < M
  pos : 0 < B
  improves : Improves q S M B R a L s g
  ρ : ℝ
  r : ℝ
  cut : Taper ρ r
  sep : r ≤ R
  δ : ℝ
  μ : ℝ
  step : 0 < δ
  room : 0 < μ
  Q : TenF → QEq IdS
  per W I : QPer I (Q W)
  fence W I : Fence ρ I (Q W)
  delay {W V b} : EqOn W V (strip a b) →
    ∀ x ∈ strip a (b + δ), ∀ w, (Q W).acc w x = (Q V).acc w x
  uniform (m : ℝ) : ∃ C, ∀ W x z, ‖z none‖ ≤ B + μ + μ → ‖z‖ ≤ m →
    QBound (q + 10) (Q W) x z C
  physical {w b} : a < b →
    COn 2 w (strip a b) →
    (∀ x ∈ strip a b, pds [0, 0] w x = (Q (cut.cut w)).acc w x) →
    Keeps ρ (Icc a b) w →
    (∀ x ∈ strip a b, ‖w x‖ ≤ B + μ) →
    ∀ x ∈ tube R, x ∈ strip a b → (s.repeated a L).F (g + cut.cut w) x = 0

namespace Setup

def Val (d : YData (Ten ℝ)) (b : ℝ) : Prop := ∀ x, ‖d.1 x‖ ≤ b

variable (p : Setup q S M B R a L s g)

abbrev eqn (w : TenF) := p.Q (p.cut.cut w)

/-- Torus solution with physical history coming from itself. No need to specify
future validity or support. We allow some slack in the value bound. -/
structure Trail (b : ℝ) (w : TenF) : Prop where
  span : a < b
  sol : QSol (q + 1) (Icc a b) (p.eqn w) 0 w
  init : ydata w a = 0
  val : ∀ t ∈ Icc a b, Val (ydata w t) (B + p.μ)

/-- The constants for a uniform tube depend only on the Y bound. -/
theorem tubes (C) :
    ∃ D ≥ max C 0, ∀ (w : TenF) x {d}, YHas (q + 1) d → ynorm (q + 1) d ≤ C →
      Val d (B + p.μ) → ∀ z, ‖z - d.jet x.tail‖ ≤ p.μ →
      QBound (q + 10) (p.eqn w) x z D := by
  obtain ⟨J, hJ, j⟩ := y_jet (Ten ℝ) (n := q + 1) (by have := p.order; omega)
  obtain ⟨D, hD⟩ := p.uniform (p.μ + J * C)
  refine ⟨_, le_max_left _ D, ?_⟩
  intro w x d hd hn v z hz
  refine (hD _ x z ?_ ?_).mono (le_max_right ..)
  · rw [add_comm _ p.μ]
    refine (norm_le_norm_sub_add _ (d.1 x.tail)).trans (add_le_add ?_ (v _))
    exact (norm_le_pi_norm (z - d.jet x.tail) none).trans hz
  · exact (norm_le_norm_sub_add ..).trans (add_le_add hz
      ((j hd _).trans (mul_le_mul_of_nonneg_left hn hJ)))

variable {p} {w : TenF}

theorem Trail.tube (h : p.Trail b w) :
    ∃ D, QTube (q + 10) (Icc a b) (p.eqn w) (ydata w) p.μ D := by
  obtain ⟨C, hC⟩ := y_sup h.sol.path
  obtain ⟨D, _, tube⟩ := p.tubes C
  exact ⟨D, fun t ht x z hz =>
    tube _ _ (h.sol.path.has t ht) (hC t ht) (h.val t ht) z (by simpa using hz)⟩

theorem Trail.persist (h : p.Trail b w) :
    QSol (q + 10) (Icc a b) (p.eqn w) 0 w := by
  obtain ⟨_, tube⟩ := h.tube
  have := p.order
  exact sol_persist h.span (by omega) (sol_lower h.sol (by omega))
    (p.per ..) p.room tube (h.init.symm ▸ yHas_zero)

variable (p) in
/-- Resetting the equation after changing the field. We only need the fields to agree
partway through, thanks to delay. -/
theorem reset {c} {v : TenF} (hc : c ≤ b + p.δ)
    (he : EqOn w v (strip a b)) (hw : QSol n (Icc a c) (p.eqn v) 0 w) :
    QSol n (Icc a c) (p.eqn w) 0 w :=
  { hw with
    eqn := fun x hx => by
      have d := p.delay (p.cut.cut_congr he) x ⟨hx.1, hx.2.trans hc⟩ w
      rw [hw.eqn x hx]; exact congrArg (· + _) d.symm }

variable (p) in
/-- A more regular representative when higher Y is available. -/
theorem lift (n) (hn : q + 1 ≤ n) (hn' : n ≤ q + 10) (C : ℝ) :
    ∃ D, ∀ {b w}, p.Trail b w → QSol n (Icc a b) (p.eqn w) 0 w →
      (∀ t ∈ Icc a b, ynorm n (ydata w t) ≤ C) →
      ∃ v, p.Trail b v ∧ EqOn (ydata v) (ydata w) (Icc a b) ∧
        JetsBd (n - 3 : ℕ) v (strip a b) D := by
  obtain ⟨M, hm, tube⟩ := p.tubes C
  obtain ⟨D, lift⟩ := QSol.classical IdS (n := n) (by have := p.order; omega) M
  refine ⟨D, ?_⟩
  intro b w h sol bd
  obtain ⟨v, sv, eq, jet⟩ := lift h.span sol
    (fun t ht x => (tube _ _ (h.sol.path.has t ht)
      (((sol.path.has t ht).ynorm_lower hn).trans (bd t ht))
      (h.val t ht) _ (by simpa using p.room.le)).lower (by omega))
    (fun t ht => (bd t ht).trans ((le_max_left ..).trans hm))
  refine ⟨v, ⟨h.span, ?_, ?_, fun t ht => eq ht ▸ h.val t ht⟩, eq, .of_jetBound jet⟩
  · exact p.reset (le_add_of_nonneg_right p.step.le) (by_data eq) (sol_lower sv hn)
  · exact (eq (left_mem_Icc.mpr h.span.le)).trans h.init

/-- A trail has a representative with enough regularity for bootstrapping. -/
theorem Trail.promote (h : p.Trail b w) :
    ∃ v, p.Trail b v ∧ EqOn (ydata v) (ydata w) (Icc a b) ∧
      COn (q + 5 : ℕ) v (strip a b) := by
  obtain ⟨C, bd⟩ := y_sup h.persist.path
  obtain ⟨_, lift⟩ := p.lift (q + 10) (by omega) le_rfl C
  obtain ⟨v, hv, eq, jet⟩ := lift h h.persist bd
  exact ⟨v, hv, eq, jet.1.lower (Nat.cast_le.mpr (by omega))⟩

theorem Trail.keeps (h : p.Trail b w) : Keeps p.ρ (Icc a b) w := by
  apply (p.fence ..).propagate h.span.le h.sol.smooth (sol_acc h.sol)
  rw [h.init]; exact fun _ _ => ⟨rfl, rfl⟩

theorem Trail.corrects (h : p.Trail b w) (hc : COn (q + 5 : ℕ) w (strip a b)) :
    Corrects q S M B R a L s g (Icc a b) (p.cut.cut w) := by
  apply close h.span.le p.scale p.mass p.pos p.improves (p.cut.cut_reg hc)
  · exact fun x hx => (p.cut.cut_zero w (p.sep.trans hx.le)).self_of_nhds
  · apply p.physical h.span h.sol.smooth (sol_acc h.sol) h.keeps
    intro x hx
    simpa [ydata, slice] using h.val _ hx x.tail
  · rw [p.cut.cut_data (h.sol.smooth.lower (by decide)) (left_mem_Icc.mpr h.span.le),
      h.init, p.cut.cutData_zero]

variable (p)

/-- Pass to higher regularity, use support, and close the bootstrap:
this gives both the desired value bound and a uniform Y bound. -/
theorem bounded :
    ∃ C > 0, ∀ {b w}, p.Trail b w → ∀ t ∈ Icc a b,
      ynorm (q + 1) (ydata w t) ≤ C ∧ Val (ydata w t) B := by
  obtain ⟨C, hC, bd⟩ := y_bound q p.scale p.mass p.cut
  refine ⟨C, hC, ?_⟩
  intro b w h t ht
  obtain ⟨v, hv, eq, hc⟩ := h.promote
  rw [← eq ht]
  have c := hv.corrects hc
  exact ⟨bd h.span (hc.lower (by gcongr; decide)) hv.keeps t ht
      (c.energy t ht) (hv.sol.path.has t ht),
    p.cut.cut_bound hv.keeps ht (sol_per hv.sol t ht)
      (fun y => c.safe (X.cons t y) ht)⟩

/-- Short step, fixing history. The solution remains within the relaxed threshold. -/
theorem short (C) :
    ∃ τ ∈ Ioc 0 p.δ, ∀ (b : ℝ) (w : TenF) {d}, YHas (q + 1) d → ynorm (q + 1) d ≤ C → Val d B →
      ∃ v, QSol (q + 1) (Icc b (b + τ)) (p.eqn w) 0 v ∧ ydata v b = d ∧
        ∀ t ∈ Icc b (b + τ), Val (ydata v t) (B + p.μ) := by
  obtain ⟨M, hM, tube⟩ := p.tubes C
  obtain ⟨_, _, δ, hδ, short⟩ :=
    cauchy_short IdS (q + 1) (by have := p.order; omega) p.μ M p.room
  let τ := min δ p.δ
  have hτ : 0 < τ := lt_min hδ p.step
  refine ⟨τ, ⟨hτ, min_le_right ..⟩, ?_⟩
  intro b w d hd hn val
  have hb : b < b + τ := lt_add_of_pos_right _ hτ
  have t : QTube (q + 1) (Icc b (b + τ)) (p.eqn w) (fun _ => d) p.μ M :=
    fun _ _ _ _ h => (tube _ _ hd hn
      (fun y => (val y).trans (le_add_of_nonneg_right p.room.le)) _
      (by simpa using h)).lower (by omega)
  obtain ⟨v, sol, init, _, bd⟩ := short hb (by simp [τ])
    (left_mem_Icc.mpr hb.le) hd (hn.trans ((le_max_left ..).trans hM)) (p.per ..) t
    (f := 0) HPath.zero (source_zero _ ((le_max_right ..).trans hM))
  refine ⟨v, sol, init, fun t ht x => ?_⟩
  rw [add_comm B]
  exact (norm_le_norm_sub_add ..).trans (add_le_add
    ((norm_le_pi_norm (_ - d.jet x) none).trans (bd t ht x)) (val x))

/-- Build arbitrarily long trails. Given a trail up through b, take its equation
(one torus equation with fixed history) and solve for another short step. Glue solutions of
this one equation. Then reset the history, getting a longer trail. -/
theorem long (t : ℝ) : ∃ b ≥ t, ∃ w, p.Trail b w := by
  obtain ⟨C, hC, bd⟩ := p.bounded
  obtain ⟨τ, hτ, short⟩ := p.short C
  obtain ⟨m, hm⟩ := exists_nat_gt ((t - a) / τ)
  rw [div_lt_iff₀ hτ.1] at hm
  suffices ∀ n : ℕ, ∃ w, p.Trail (a + τ + n * τ) w from
    ⟨_, by linarith only [hm, hτ.1], this m⟩
  have step (b) : b < b + τ := lt_add_of_pos_right _ hτ.1
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    obtain ⟨v, sol, init, val⟩ := short a 0 yHas_zero (by simpa using hC.le)
      (fun _ => by simpa using p.pos.le)
    refine ⟨v, step a, p.reset (b := a) (by gcongr; exact hτ.2) ?_ sol, init, val⟩
    intro x hx
    have e : x 0 = a := le_antisymm hx.2 hx.1
    have : ydata v (x 0) = 0 := by rwa [e]
    simpa [ydata, slice] using congrArg (fun d => d.1 x.tail) this
  | succ n ih =>
    let b := a + τ + n * τ
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    change ∃ u, p.Trail (b + τ) u
    obtain ⟨w, h⟩ := ih
    have hb : b ∈ Icc a b := ⟨h.span.le, le_rfl⟩
    obtain ⟨norm_bd, value⟩ := bd h b hb
    obtain ⟨v, sol, init, val⟩ := short b w (h.sol.path.has b hb) norm_bd value
    obtain ⟨u, us, uw, uv⟩ := h.sol.glue sol (by have := p.order; omega)
      h.span.le (step b).le init.symm
    refine ⟨u, h.span.trans (step b), p.reset (by gcongr; exact hτ.2)
      (by_data uw) us, (uw (left_mem_Icc.mpr h.span.le)).trans h.init, ?_⟩
    rw [← Icc_union_Icc_eq_Icc h.span.le (step b).le]
    rintro t (ht | ht)
    · rw [uw ht]; exact h.val t ht
    · rw [uv ht]; exact val t ht

include p in
/-- Get into position for `of_long`. Here it's crucial to distinguish two applications
of `lift`: a high-regularity one (`promote`) without uniform bounds, and a low-regularity
one with uniform bounds. The latter bounds also hold for the high-regularity representative. -/
theorem arbitrarily_long :
    ∃ D, ∀ t, ∃ b ≥ t, ∃ w, Corrects (q - 10) S M B R a L s g (Icc a b) w ∧
      JetsBd (q - 10 + 6 : ℕ) w (strip a b) D := by
  obtain ⟨C, _, bd⟩ := p.bounded
  obtain ⟨D, lift⟩ := p.lift (q + 1) le_rfl (by omega) C
  refine ⟨D, fun t => ?_⟩
  obtain ⟨b, hb, _, h⟩ := p.long t
  obtain ⟨w, hw, _, hc⟩ := h.promote
  obtain ⟨v, _, he, jv⟩ := lift hw hw.sol (fun t ht => (bd hw t ht).1)
  refine ⟨b, hb, p.cut.cut w, lower (hw.corrects hc) (Nat.sub_le ..), ?_⟩
  have jw := jbd_congr hw.span jv (hc.lower (Nat.cast_le.mpr (by omega))) (by_data he.symm)
  exact (p.cut.cut_jbd hw.span jw hw.keeps).lower (Nat.cast_le.mpr (by have := p.order; omega))

end Setup

/-! ## Uniform QBound -/

open scoped Wave.Nested

theorem qbound_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → QEq IdS) {U : Set E} {K : Set (X 4)} {V : Set FirstJet}
    (hu : IsCompact U) (hk : IsCompact K) (hv : IsCompact V)
    (h : ∀ p ∈ U, ∀ x ∈ K, ∀ z ∈ V,
      CAt n (fun q : E × _ => (Q q.1).wp q.2) (p, x, z none) ∧
      CAt n (fun q : E × _ => (Q q.1).low q.2) (p, x, z) ∧
      ((Q p).wp (x, z none)).Good) :
    ∃ M, ∀ p ∈ U, ∀ x ∈ K, ∀ z ∈ V, QBound n (Q p) x z M := by
  suffices e : Ev (∀ p ∈ U, ∀ x ∈ K, ∀ z ∈ V, QBound n (Q p) x z Cur.n) by
    obtain ⟨_, a⟩ := e.exists; exact ⟨_, a⟩
  refine Ev.forall_imp.mpr fun p hp => Ev.forall_imp.mpr fun x hx =>
    Ev.forall_imp.mpr fun z hz => ?_
  obtain ⟨_, a, cp⟩ := exists_cv_mem hu hp
  obtain ⟨_, b, cx⟩ := exists_cv_mem hk hx
  obtain ⟨_, c, cz⟩ := exists_cv_mem hv hz
  obtain ⟨w, l, g⟩ := h _ a _ b _ c
  refine qbound_cv (Q₀ := Q _) ?_ ?_ g ?_ ?_
  · have i := CvJet.id (k := n) (cx.prodMk_nhds
      (cz.post (continuous_apply none).continuousAt))
    exact ((CvJet.const cp).prodMk i).smooth w
  · exact ((CvJet.const cp).prodMk (CvJet.id (cx.prodMk_nhds cz))).smooth l
  · evt [hp, hx, hz]; exact (h _ hp _ hx _ hz).2.2
  · exact tendsto_natCast_atTop_atTop.comp follows_n

/-! ## Physical equation lemmas -/

section
variable {k : ℕ∞}

def data (s : Settings) (a L) (u : TenF) (x) :=
  addCap (s.base.data x) (responseRep a L s.cap u x)

theorem F_eq (h : CapOnly s) (ht : Temporal (unpack (g x))) (hg : CAt 2 g x) :
    (s.repeated a L).F g x = (SecondJet.atPoint g x).F (data s a L g x) := by
  rw [Law.F, SecondJet.frozen _ ht hg, h.repeated, plus_f]
  rfl

/-- The equation is closed under classical convergence on compact sets,
including the nonlocal channel term. -/
theorem trial_closed (h : Trial k R a L B s g) (hk : 2 ≤ k) :
    Closed s g R a L B := by
  intro v w cv x hx hw he
  obtain ⟨_, _, hc⟩ := h.channels
  have ht := h.safe x hx (w x) hw
  change Temporal (unpack ((g + w) x)) at ht
  have i {y : ℋ (X 4)} {z} (hz : z ∈ tube R) (cy : Cv y z) :
      CvJet 2 (g + v) y (g + w) z :=
    (CvJet.fixed ((h.field z hz).lower hk) cy).add
      (cv y (Ev.all (mem_univ _)) z (mem_univ _) cy)
  have c := i hx cv_const
  have resp := ((capRepeat hc h.period).cvJet (u := g + v) (v := g + w) (k := 2)
    (by
      rintro y _ _ ⟨_, z, hz, rfl⟩
      apply i
      change rad _ ≤ R
      rw [rad_shift]
      exact (interior_subset hz).2)
    (cv_const (a := x))).val
  have dc : Cv (data s a L (g + v) x) (data s a L (g + w) x) :=
    resp.post (addCap_cAt (CAt.const _) (k := 0) contDiffAt_id).continuousAt
  rw [F_eq h.cap ht c.reg]
  have cvj := (SecondJet.at_cv (k := 0) (by simpa using c)).val
  have cvf := Cv.post (cvj.prodMk_nhds dc)
    (SecondJet.F_cAt (k := 0) (H := SecondJet.atPoint (g + w) x) ht _).continuousAt
  refine tendsto_nhds_unique cvf (cv_const.congr' ?_)
  filter_upwards [c.uc 2 le_rfl, c.val.ev (temporal_eventually ht), he] with _ reg t eq
  exact eq.symm.trans (F_eq h.cap t reg)

theorem response_period (hL : 0 < L) (u) (m : ℤ) (x) :
    responseRep a L s.cap u (x + X.cons (m * L) 0) =
      responseRep a L s.cap (shift (m * L) u) x := by rw [responseRep_shift _ hL]; rfl

variable {d : ℝ} {W : Set (X 4)}

theorem data_delay (h : RepeatOn k W d a L s.cap)
    {u v} (he : EqOn u v (strip a b)) :
    EqOn (data s a L u) (data s a L v) (strip a (b + d)) := by
  intro x hx
  obtain ⟨m, y, hy, rfl⟩ := exists_base a h.pos x
  have hy' : y 0 ∈ Icc a (a + L) := Ico_subset_Icc_self hy
  unfold data
  rw [response_period h.pos, response_period h.pos,
    (h.base _ hy').self_of_nhds, (h.base (shift _ v) hy').self_of_nhds]
  refine congrArg _ ((h.toChannelsOn.germ_congr (x := y) ?_).self_of_nhds)
  intro z hz
  have lo : a ≤ z 0 := (h.window z hz.1).1.le
  have hi : z 0 + d ≤ y 0 := hz.2
  change y 0 + m * L ∈ Icc a (b + d) at hx
  have m0 : 0 ≤ (m : ℝ) := by
    norm_cast
    by_contra! hm
    have mm : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    linarith only [hx.1, hy.2, mul_le_mul_of_nonneg_right mm h.pos.le]
  apply he
  change z 0 + m * L ∈ Icc a b
  exact ⟨lo.trans (le_add_of_nonneg_right (mul_nonneg m0 h.pos.le)), by linarith only [hi, hx.2]⟩

theorem reserve (h : Trial k R a L B s g) :
    ∃ μ > 0, ∀ x ∈ tube R, ∀ z : Ten ℝ, ‖z‖ ≤ B + μ + μ → Temporal (unpack (g x + z)) := by
  have e := room (P := fun p => Temporal (unpack (g p.1 + p.2))) (compact_box R a L)
    (fun x hx z hz => by
      have c : ContinuousAt (fun p => g p.1 + p.2) (x, z) :=
        ContinuousAt.add ((h.field _ hx.2).continuousAt.comp (x := (x, z)) continuousAt_fst)
          continuousAt_snd
      exact c.eventually (temporal_eventually (h.safe _ hx.2 z hz)))
  obtain ⟨v, hv, t⟩ := (eventually_mem_nhdsWithin.and (e.filter_mono
    (nhdsWithin_le_nhds (s := Ioi B)))).exists
  change B < v at hv
  refine ⟨(v - B) / 2, by linarith only [hv], fun x hx z hz => ?_⟩
  obtain ⟨y, hy, m, rfl⟩ := fold_box a h.period hx
  rw [h.periodic_g.int_mul]
  exact t y hy z (by linarith only [hz])

end

/-! ## Construction of the torus equations for the bootstrap -/

/-- Trial with margins and two tapers. Inner one (`c`) for cutting/gain, outer
one (`proj`) to construct the spatial map, identity where cutting is active in the ball. -/
structure Host (q : ℕ) (R a L B : ℝ) (s : Settings) (g : TenF)
    extends Trial (q + 30 : ℕ) R a L B s g where
  pos : 0 < B
  ρ : ℝ
  r : ℝ
  c : Taper ρ r
  proj : Taper r R
  d : ℝ
  step : 0 < d
  narrow : s.Channels (q + 30 : ℕ) (interior (box ρ a L)) d
  strict : ∀ x ∈ tube R, ρ ≤ rad x → Strict .supp x (g x)
  exactOn : ∀ x ∈ tube R, ρ ≤ rad x → (s.repeated a L).F g x = 0
  μ : ℝ
  room : 0 < μ
  margin : ∀ x ∈ tube R, ∀ z : Ten ℝ, ‖z‖ ≤ B + μ + μ → Temporal (unpack (g x + z))

theorem host (h : Trial (q + 30 : ℕ) R a L B s g) (hB : 0 < B) :
    Nonempty (Host q R a L B s g) := by
  obtain ⟨μ, hμ, t⟩ := reserve h
  obtain ⟨d, hd, hc⟩ := h.channels
  obtain ⟨r, hr, e⟩ := h.collar
  have l := h.rim.collar h.period h.periodic_g h.field
  obtain ⟨ρ, h₁, h₂, narrow, st⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_gt_nhds hr.2).and ((h.cap.shrink hc).and l)).filter_mono
      (nhdsWithin_le_nhds (s := Iio R)))).exists
  obtain ⟨u, hu, v⟩ := exists_between (show ρ < R from h₁)
  have hp := hr.1.trans h₂
  obtain ⟨proj⟩ := Radius.taper h.radius ⟨hp.trans hu, v⟩
  obtain ⟨c⟩ := proj.small.taper ⟨hp, hu⟩
  exact ⟨h, hB, ρ, u, c, proj, d, hd, narrow, st,
    fun x hx he => e x hx (h₂.le.trans he), μ, hμ, t⟩

namespace Host

variable (p : Host q R a L B s g)

theorem sep : p.ρ ≤ R := (p.c.sep.2.trans p.proj.sep.2).le

include p

theorem cap_rep : RepeatOn (q + 30 : ℕ) (interior (box p.ρ a L)) p.d a L s.cap :=
  capRepeat p.narrow p.period

theorem temporal (hx : x ∈ tube R) : Temporal (unpack (g x)) := by
  simpa using p.safe _ hx 0 (by simpa using p.pos.le)

theorem reg (hx : x ∈ tube R) : CAt 2 g x :=
  (p.field _ hx).lower (by norm_cast; omega)

/-- Torus version of the centered equation. In the principal part we
project the spatial argument of the trial (not the correction's).
Similarly for the lower term, which is additionally tapered off. -/
def op (D : X 4 → Data ℝ) : QEq IdS where
  wp x := wp (g (p.proj.move x.1) + x.2)
  low x :=
    let y := p.proj.move x.1
    p.c.gain x.1 • (SecondJet.atPoint g y).drive (D y) x.2

theorem per (D I) : QPer I (p.op D) := by
  constructor
  · intro t _ z
    apply per_hop (f := fun x => wp (g (p.proj.move x) + z))
    simp
  · intro t _ z
    apply per_hop (f := fun x => (p.op D).low (x, z))
    simp [op]

/-- Trial plus history clipped against the relaxed threshold. Bounds will work without
any history regularity (Lean integrals default to zero if necessary). -/
def hist (w : TenF) (x : X 4) : Ten ℝ :=
  g x + if ‖w x‖ ≤ B + p.μ then w x else 0

/-- Use base settings with cap channels firing according to clipped history. -/
def Q (w : TenF) := p.op (data s a L (p.hist w))

theorem delay {u v} (he : EqOn u v (strip a b)) (x) (hx : x ∈ strip a (b + p.d)) (w) :
    (p.Q u).acc w x = (p.Q v).acc w x := by
  have hu : EqOn (p.hist u) (p.hist v) (strip a b) :=
    fun _ h => by rw [hist, hist, he h]
  have hy : p.proj.move x ∈ strip a (b + p.d) := (p.proj.move_in hx).1
  simp only [Q, QSym.acc, QSym.vel, op, data_delay p.cap_rep hu hy]

/-- Off the core, the trial residual vanishes regardless of history. -/
theorem quiet (u) (hx : x ∈ tube R) (hr : p.ρ ≤ rad x) :
    (SecondJet.atPoint g x).F (data s a L u x) = 0 := by
  have z (v) : responseRep a L s.cap v x = 0 := by
    obtain ⟨y, hy, m, rfl⟩ := fold_time a p.period x
    rw [rad_shift] at hr
    rw [response_period p.period, (p.cap_rep.base _ hy).self_of_nhds]
    refine (response_zero_near _ ?_).self_of_nhds
    intro c hc h
    have hz := (p.narrow.cap c hc).actSupp h
    rw [interior_box] at hz
    exact hr.not_gt hz.2
  simpa only [F_eq p.cap (p.temporal hx) (p.reg hx), data, z]
    using p.exactOn x hx hr

theorem zero_cube (w) (hx : x.tail ∈ cube 3) (he : x.tail ∉ islands p.ρ) :
    (p.Q w).low (x, 0) = 0 := by
  simp only [Q, op, SecondJet.drive_zero]
  obtain h | h := le_total (rad x) p.r
  · have hr : p.ρ < rad x :=
      not_le.mp (fun t => he ((p.c.small.mem_islands hx).mpr t))
    rw [(p.proj.move_id h).self_of_nhds,
      p.quiet _ (h.trans p.proj.sep.2.le) hr.le, neg_zero, smul_zero]
  · rw [(p.c.gain_zero hx h).self_of_nhds, zero_smul]

theorem zero (w) (he : x.tail ∉ islands p.ρ) :
    (p.Q w).low (x, 0) = 0 := by
  obtain ⟨m, hm⟩ := hop_cube x
  have h := p.zero_cube w hm (by rwa [hop_islands])
  simpa only [Q, op, Taper.move_hop, Taper.gain_hop] using h

/-- Inside the core `op` is exactly the trial-centered equation. -/
theorem op_core (D w) (hx : rad x ≤ p.ρ) :
    (SecondJet.atPoint g x + SecondJet.atPoint w x).F (D x) =
      pds [0, 0] w x - (p.op D).acc w x := by
  simp only [QSym.acc, QSym.vel, op,
    (p.proj.move_id (hx.trans p.c.sep.2.le)).self_of_nhds,
    (p.c.gain_one hx).self_of_nhds, one_smul]
  exact SecondJet.correction ..

theorem physical {w} (hab : a < b)
    (hc : COn 2 w (strip a b))
    (hs : ∀ x ∈ strip a b, pds [0, 0] w x = (p.Q (p.c.cut w)).acc w x)
    (hk : Keeps p.ρ (Icc a b) w)
    (hv : ∀ x ∈ strip a b, ‖w x‖ ≤ B + p.μ) :
    ∀ x ∈ tube R, x ∈ strip a b → (s.repeated a L).F (g + p.c.cut w) x = 0 := by
  have hd x (hx : x ∈ strip a b) := (p.c.cut_norm w x).trans (hv x hx)
  have h : EqOn (g + p.c.cut w) (p.hist (p.c.cut w)) (strip a b) := by
    intro x hx; rw [hist, ite_eq_left (hd x hx)]; rfl
  intro x hx ht
  have hw := p.c.cut_reg hc x ht
  have t := p.margin _ hx _ ((hd x ht).trans (le_add_of_nonneg_right p.room.le))
  rw [F_eq p.cap (g := g + p.c.cut w) t ((p.reg hx).add hw),
    SecondJet.add (p.reg hx) hw,
    data_delay p.cap_rep h (show x ∈ strip a (b + p.d) from
      ⟨ht.1, ht.2.trans (le_add_of_nonneg_right p.step.le)⟩)]
  rcases le_or_gt (rad x) p.ρ with hr | hr
  · rw [SecondJet.congr (p.c.cut_jets hk hab hc ht (p.c.small.cube hr)),
      p.op_core _ _ hr]
    exact sub_eq_zero.mpr (hs _ ht)
  · have j := SecondJet.congr (p.c.cut_out_jets hk hab hc ht hr)
    rw [j.trans (SecondJet.zero x), add_zero]
    exact p.quiet _ hx hr.le

/-! Uniformity of equation bounds. Histories can be arbitrary because
we clip displacement before taking readings. Time shifts cost nothing.
In the reference block the equation locally belongs to a smooth family
with compact parameter (the channel readings). -/

set_option backward.isDefEq.respectTransparency.types false in
theorem data_shift (w) (m : ℤ) (x) :
    data s a L (p.hist w) (x + X.cons (m * L) 0) =
      data s a L (p.hist (shift (m * L) w)) x := by
  have h₁ : s.base.data (x + X.cons (m * L) 0) = s.base.data x :=
    ((p.periodic.base m).data x (mem_univ x)).self_of_nhds
  have h₂ : shift (m * L) (p.hist w) = p.hist (shift (m * L) w) :=
    funext fun y => by simp only [shift, hist]; rw [p.periodic_g.int_mul]
  rw [data, h₁, response_period p.period, h₂]
  rfl

theorem shift_eq (w) (m : ℤ) (x) :
    let y := x + X.cons (m * L) 0
    let v := shift (m * L) w
    (∀ z, (p.Q w).wp (y, z) = (p.Q v).wp (x, z)) ∧
    (∀ z, (p.Q w).low (y, z) = (p.Q v).low (x, z)) := by
  simp only [Q, op]
  constructor <;> intro
  · rw [Taper.move_shift, p.periodic_g.int_mul]
  · rw [Taper.move_shift, Taper.gain_time,
      (SecondJet.periodic p.periodic_g).int_mul, p.data_shift]

abbrev Param (s : Settings) := Fin s.cap.length → ℝ

def profile {s : Settings} (z : Param s) (x : X 4) : Data ℝ :=
  addCap (s.base.data x) (∑ i, z i • (s.cap.get i).act x)

def readings (w : TenF) : Param s :=
  fun i => (s.cap.get i).read (p.hist w)

theorem compact_readings : ∃ U, IsCompact U ∧ ∀ w, p.readings w ∈ U := by
  obtain ⟨C, hC⟩ := (compact_box R a L).exists_bound_of_continuousOn
    (f := g) (fun _ h => (p.reg h.2).continuousAt.continuousWithinAt)
  refine ⟨_, isCompact_univ_pi (fun i => isCompact_closedBall (0 : ℝ)
    ((s.cap.get i).mass * (C + (B + p.μ)))), fun w i _ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have c := p.narrow.cap _ (s.cap.get_mem i)
  apply Channel.norm_read_le _ c.sensorCD.continuous c.sensorCompact
  intro x hx
  have hr := box_mono p.sep (interior_subset (c.sensorSupp hx))
  refine (norm_add_le ..).trans (add_le_add (hC _ hr) ?_)
  split
  · assumption
  · simpa using (add_pos p.pos p.room).le

theorem profile_germ (w) (hx : x ∈ strip a (a + L)) :
    data s a L (p.hist w) =ᶠ[𝓝 x] profile (p.readings w) := by
  filter_upwards [p.cap_rep.base (p.hist w) hx] with y e
  rw [data, e, response_sum, Finset.sum_apply]
  rfl

theorem profile_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → Param s} {y : E → X 4} {z : E}
    (hr : CAt (q + 10 : ℕ) r z) (hy : CAt (q + 10 : ℕ) y z) (hz : y z ∈ tube R) :
    CAt (q + 10 : ℕ) (fun e => profile (r e) (y e)) z := by
  refine addCap_cAt (hy.thenPost (Ports.base_data
    (p.base.lower (by norm_cast; omega)) hz)) ?_
  apply ContDiffAt.sum
  intro i _
  exact (CAt.pi_iff.mp hr i).smul (hy.thenPost (CAt.lower
    (p.narrow.cap _ (s.cap.get_mem i)).actCD.contDiffAt (by norm_cast; omega)))

/-- Uniform estimate for all equations, first on the brick. -/
theorem profile_bound (c : ℝ) :
    ∃ C, ∀ w, ∀ x ∈ brick a (a + L), ∀ j : FirstJet,
      ‖j none‖ ≤ B + p.μ + p.μ → ‖j‖ ≤ c → QBound (q + 10) (p.Q w) x j C := by
  obtain ⟨U, hU, u⟩ := p.compact_readings
  let V := Metric.closedBall (0 : FirstJet) c ∩ {j | ‖j none‖ ≤ B + p.μ + p.μ}
  have hV : IsCompact V := (isCompact_closedBall _ _).inter_right
    (isClosed_le (continuous_apply none).norm continuous_const)
  let op' (r : Param s) := p.op (profile r)
  obtain ⟨C, bd⟩ := qbound_family op' hU (compact_brick a (a + L)) hV (n := q + 10) (by
    intro r _ x _ z hz
    have y := p.proj.moved x
    have t := p.margin _ y _ hz.2
    have g' := p.field _ y
    refine ⟨?_, ?_, wp_good t⟩
    · have i : CAt (q + 10 : ℕ) (fun x => x) (r, x, z none) := contDiffAt_id
      have j := CAt.thenPost i.snd.fst p.proj.move_cAt
      have v := j.thenPost (g'.lower (by norm_cast; omega))
      exact CAt.thenPost (v.add i.snd.snd) ((wp_cAt t).lower le_top)
    · have i : CAt (q + 10 : ℕ) (fun x => x) (r, x, z) := contDiffAt_id
      have j := CAt.thenPost i.snd.fst p.proj.move_cAt
      have v := j.thenPost (SecondJet.at_cAt (g'.lower (by norm_cast; omega)))
      exact (CAt.thenPost i.snd.fst p.c.gain_cAt).smul
        (SecondJet.drive_cAt v (p.profile_reg i.fst j y) i.snd.snd t))
  refine ⟨C, fun w x hx j h₁ h₂ => ?_⟩
  apply qbound_move (d := 0) (bd _ (u w) _ (by simpa) _ ⟨by simpa, h₁⟩)
  filter_upwards [(p.proj.move_cAt (k := 0)).continuousAt.eventually
    (p.profile_germ w ((p.proj.move_in hx.1).1))] with y e
  rw [add_zero]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  simp only [op', Q, op]
  rw [e]

theorem uniform (c : ℝ) :
    ∃ C, ∀ w x j, ‖j none‖ ≤ B + p.μ + p.μ → ‖j‖ ≤ c → QBound (q + 10) (p.Q w) x j C := by
  obtain ⟨C, bd⟩ := p.profile_bound c
  refine ⟨C, fun w x j h₁ h₂ => ?_⟩
  have on_strip v y (hy : y ∈ strip a (a + L)) : QBound (q + 10) (p.Q v) y j C := by
    obtain ⟨i, hi⟩ := hop_brick hy
    apply qbound_move (d := X.cons 0 (Torus.step i)) (bd v _ hi j h₁ h₂)
    refine Eventually.of_forall fun z => ?_
    rw [← hop]
    simp [Q, op]
  obtain ⟨y, hy, t, rfl⟩ := fold_time a p.period x
  apply qbound_move (R := p.Q (shift (t * L) w)) (d := -X.cons (t * L) 0)
  · rw [add_neg_cancel_right]
    exact on_strip _ y hy
  · refine Eventually.of_forall fun z => ?_
    have e := p.shift_eq w t (z + -X.cons (t * L) 0)
    dsimp only at e
    rw [neg_add_cancel_right] at e
    exact e

theorem fence (w I) : Fence p.ρ I (p.Q w) := by
  obtain ⟨C, bd⟩ := p.uniform 0
  have t (x) : QBound 1 (p.Q w) x 0 C :=
    (bd w x 0 (by simpa using (add_pos (add_pos p.pos p.room) p.room).le)
      (by simp)).lower (by omega)
  refine ⟨p.c.small, fun _ ht => (p.per _ I).wp _ ht _,
    fun x _ => (t x).wp.smooth,
    fun x _ => (t x).good, fun x _ => (t x).low.smooth, ?_, fun _ _ => p.zero w⟩
  refine Flux.of_strict (fun x _ hx => ?_)
  have hy : x ∈ tube R := hx.trans_le p.sep
  refine ⟨g x, ?_, p.temporal hy, p.strict x hy hx.ge⟩
  change wp (g (p.proj.move x) + 0) = _
  rw [add_zero, (p.proj.move_id (hx.trans_le p.c.sep.2.le)).self_of_nhds]

def setup (hq : 20 ≤ q) (hS : 0 < S) (hM : 0 < M)
    (hi : Improves q S M B R a L s g) :
    Setup q S M B R a L s g :=
  ⟨hq, hS, hM, p.pos, hi, p.ρ, p.r, p.c, p.proj.sep.2.le, p.d, p.μ, p.step, p.room,
    p.Q, fun _ => p.per _, p.fence, p.delay, p.uniform, p.physical⟩

end Host
end Boot
end

-- end internal

public section
noncomputable section

open ER Set

/-- Correction from finite-slab a priori improvement and uniqueness among
eternal solutions in the bounds. -/
theorem boot_periodic {q : ℕ} {S M B R a L : ℝ} {s : Settings} {g : TenF}
    (hq : 20 ≤ q) (hS : 0 < S) (hM : 0 < M) (hB : 0 < B)
    (h : Trial (q + 30 : ℕ) R a L B s g)
    (hi : Improves q S M B R a L s g)
    (hu : ∀ w w', Corrects (q - 10) S M B R a L s g univ w →
      Corrects (q - 10) S M B R a L s g univ w' → w = w') :
    ∃ w, Corrects (q - 10) S M B R a L s g univ w ∧ Cyl.Periodic w L := /-impl-/ by
  obtain ⟨p⟩ := Boot.host h hB
  exact Boot.of_long h.periodic h.periodic_g h.period (Boot.trial_closed h (by norm_cast; omega))
    (p.setup hq hS hM hi).arbitrarily_long hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
