module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Docket.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.GearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Camera.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.PRSVacuumConeShellMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slow

/-!
# The station law for an inner cap

Proves `Docket.API`. Mainly about preparing wave backgrounds.

We want the statistical wave machinery on an actual core, agreeing
asymptotically on the right with that of a periodic station.
For gas estimates we also use a fake metric. Then we make a long-period
patch. We need uniform damping for the family of patches, and
estimates at large distance to the right on the actual core.

* `replay`, `Both`: the fake, damping via both ends.
* `Run`, `Library`: uniformity over patches of growing periods.
* `Remote`, `East`, `Meets`: costs on the right.
* `shore`, `Room`: fitting the wave aperture.
* `Ribbon`: after the wave settings.
* Station law from cone interfaces.

Compare PRS I.H.8 matching of the ends; here we don't require an exact
match of the actual core background to the station on the far end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Docket

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Cyl
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Replaying the metric to make an auxiliary background

We will use a second background for gas estimates, with the same left-quiet
launch as the actual core. The metric matters near the launch and in its
domain of influence, but can be changed (with speed control)
in a deep enough sub-core.
Rather than the exact flat metric on the deep end (no gas damping hypothesis
there), replay the metric of the actual core, in reverse. Since on the right
it approaches a CSS anchor with good damping, for the replay both ends will
have good damping.

Here: elementary geometry of that operation; range, Base by scaling, bounded
jets, matching tails. The join lies strictly inside the quiet region.
Then elementary echoing: the spool, extending from a central band.
Finally, two transfers of gas damping by looking at translation profiles.
-/

section Replay

open Real
open scoped ContDiff

variable {n : ℕ} {x : V n}

/-- A selected log sphere `a` folds the radial cylinder back on itself. -/
def foldAt (a : ℝ) (x : V n) : V n :=
  if a ≤ ell x then x else Real.exp (2 * (a - ell x)) • x

/-- Copy a field through the radial fold. -/
def replay {E : Type*} (a : ℝ) (g : V n → E) : V n → E :=
  g ∘ foldAt a

@[simp] theorem foldAt_zero (a : ℝ) : foldAt a (0 : V n) = 0 := by
  simp [foldAt]

theorem foldAt_scale (a : ℝ) (x : V n) :
    ∃ b : ℝ, foldAt a x = Real.exp b • x := by
  unfold foldAt
  split
  · exact ⟨0, by simp⟩
  · exact ⟨_, rfl⟩

theorem foldAt_ne (a : ℝ) (hx : x ≠ 0) : foldAt a x ≠ 0 := by
  obtain ⟨b, e⟩ := foldAt_scale a x
  rw [e]
  exact smul_ne_zero (exp_pos _).ne' hx

theorem replay_eq {E : Type*} (g : V n → E) {a : ℝ} (h : a ≤ ell x) :
    replay a g x = g x := by
  simp [replay, foldAt, h]

theorem ell_smul (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ell (r • x) = log r + ell x := by
  rw [ell, rad_smul, abs_of_pos hr, log_mul hr.ne' (rad_eq_zero.not.mpr hx)]; rfl

theorem ell_foldAt (a : ℝ) (hx : x ≠ 0) :
    ell (foldAt a x) = a + |ell x - a| := by
  unfold foldAt
  split
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (by linarith), ell_smul hx (exp_pos _), log_exp]; ring

/-- The algebraic chart inequalities of Base persist even though the
metric is only replayed, not pulled back as a tensor. This is because
in a chart, the metric *value* is copied from the same chart after a pure
time shift; and the inequalities test the same spatial coordinate. -/
theorem replay_base (a : ℝ) {g : Fabric} (hg : Base g) :
    Base (replay a g) := by
  have chart (c : Ch) (u : V 4) :
      ∃ v, sp v = sp u ∧ Cyl.ori c (replay a g) u = Cyl.ori c g v := by
    obtain ⟨b, e⟩ := foldAt_scale a (place c u)
    refine ⟨u + tx (c.sgn * b) 0, by rw [sp_add, sp_tx, add_zero], ?_⟩
    rw [Cyl.ori, Cyl.ori, place_shift, frame_shift,
      show c.sgn * (c.sgn * b) = b by cases c <;> simp, ← e]
    rfl
  refine ⟨fun z hz => hg.good _ (foldAt_ne a hz), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, e, h⟩ := chart .i u
    rw [h]
    apply hg.tau
    rwa [e]
  · intro u hu
    obtain ⟨v, e, h⟩ := chart .e u
    rw [h]
    apply hg.t
    rwa [e]
  · intro u hu
    obtain ⟨v, e, h⟩ := chart .e u
    rw [h, ← e]
    apply hg.rear
    rwa [e]

section Compose
open SmoothBranching.Extensions
/-! Inversion preserves cylinder regularity. -/

def invert (a : ℝ) (x : V n) : V n :=
  Real.exp (2 * (a - ell x)) • x

theorem invert_cd (a : ℝ) (hx : x ≠ 0) {m : ℕ∞ω} :
    ContDiffAt ℝ m (invert a) x :=
  ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_ell hx))).exp).smul contDiffAt_id

theorem invert_dilate (a : ℝ) (hx : x ≠ 0) (y : V n) :
    invert a (rad x • y) = rad (invert a x) • invert 0 y := by
  obtain rfl | hy := eq_or_ne y 0
  · simp [invert]
  rw [invert, invert, invert, ell_smul hy (rad_pos_iff.mpr hx),
    rad_smul, abs_of_pos (exp_pos _), smul_smul, smul_smul,
    mul_right_comm _ (rad x), ← exp_add, ← ell]
  ring_nf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {f : V n → E}

theorem invert_mem (a : ℝ) (hf : (cdGauge k).mem f) :
    (cdGauge k).mem (f ∘ invert a) := by
  obtain ⟨r, (hf : CdBall k f r)⟩ := hf
  have hne {z : V n} (hz : z ≠ 0) : invert a z ≠ 0 :=
    smul_ne_zero (exp_pos _).ne' hz
  have hc : ContinuousOn (jnorm k (invert 0)) {z : V n | rad z = 1} :=
    fun z (hz : rad z = _) =>
      (invert_cd 0 (rad_eq_zero.not.mp (by simp [hz]))).continuousAt_jnorm.continuousWithinAt
  obtain ⟨b, hb⟩ := (isCompact_rad_eq _).bddAbove_image hc
  have hr := hf.nonneg
  refine ⟨k.factorial * r * max 1 b ^ k,
    ⟨by simp [invert, hf.isCd.at_zero],
      fun hz => (hf.isCd.contDiffAt (hne hz)).comp _ (invert_cd _ hz)⟩,
    by positivity, ?_⟩
  intro z hz
  have e : invert 0 (dir z) = dir (invert a z) := by
    simp [invert, dir_smul (exp_pos _), ell, rad_dir hz]
  simp only [cnorm, Function.comp_apply, invert_dilate a hz]
  refine (jnorm_comp (g := fun y => f (rad (invert a z) • y))
    (by rw [e]; exact hf.isCd.unit (hne hz)) (invert_cd _ (dir_eq_zero.not.mpr hz))).trans ?_
  rw [e]
  gcongr
  · exact hf.bound (hne hz)
  · exact hb ⟨_, rad_dir hz, rfl⟩

/-- If the fold is strictly inside a left constant-value region,
replaying preserves cylinder regularity. -/
theorem replay_mem {a b : ℝ} (hf : (cdGauge k).mem f)
    (hab : a < b) {v : E} (hv : ∀ z, z ≠ 0 → ell z ≤ b → f z = v) :
    (cdGauge k).mem (replay a f) := by
  obtain ⟨s, hs⟩ := invert_mem a hf
  obtain ⟨r, hr⟩ := hf
  change CdBall _ _ _ at hs hr
  have localEq {z : V n} (hz : z ≠ 0) :
      replay a f =ᶠ[𝓝 z] f ∨ replay a f =ᶠ[𝓝 z] f ∘ invert a := by
    have he := (contDiffAt_ell (m := 0) hz).continuousAt
    rcases lt_trichotomy a (ell z) with ha | rfl | ha
    · exact .inl ((he.eventually (lt_mem_nhds ha)).mono fun _ hy => replay_eq _ hy.le)
    · left
      filter_upwards [eventually_ne_nhds hz, he.eventually
        (Ioo_mem_nhds (show 2 * ell z - b < ell z by linarith) hab)]
        with y hy ⟨hl, hu⟩
      rw [replay, Function.comp_apply, hv _ hy hu.le]
      apply hv _ (foldAt_ne _ hy)
      rw [ell_foldAt _ hy, ← le_sub_iff_add_le', abs_le]
      constructor <;> linarith
    · right
      filter_upwards [he.eventually (gt_mem_nhds ha)] with y hy
      rw [replay, Function.comp_apply, foldAt, ite_eq_right (not_le.mpr hy)]
      rfl
  refine ⟨max r s, ⟨by simp [replay, hr.isCd.at_zero], ?_⟩, le_max_of_le_left hr.nonneg, ?_⟩
  · intro z hz
    rcases localEq hz with h | h
    · exact (hr.isCd.contDiffAt hz).congr_of_eventuallyEq h
    · exact (hs.isCd.contDiffAt hz).congr_of_eventuallyEq h
  · intro z hz
    rcases localEq hz with h | h <;> rw [cnorm_congr h]
    · exact le_max_of_le_left (hr.bound hz)
    · exact le_max_of_le_right (hs.bound hz)

end Compose

section Tail

variable {E : Type*} [PseudoMetricSpace E]
  {g s : V n → E}

/-- Convergence on the right. -/
def OnRight (g s : V n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ z : V n, z ≠ 0 → r ≤ ell z → dist (g z) (s z) ≤ ε

/-- Convergence on both ends. -/
def Both (g s : V n → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ z : V n, z ≠ 0 → r ≤ |ell z| → dist (g z) (s z) ≤ ε

theorem OnRight.both (h : OnRight g s)
    (hs : ∀ (r : ℝ), 0 < r → ∀ z, s (r • z) = s z) (a : ℝ) :
    Both (replay a g) s := by
  intro ε hε
  obtain ⟨r, hr⟩ := h ε hε
  refine ⟨r - a + |a|, fun z hz hl => ?_⟩
  have hy : r ≤ ell (foldAt a z) := by
    rw [ell_foldAt _ hz]
    linarith [abs_sub_abs_le_abs_sub (ell z) a]
  have hm := hr _ (foldAt_ne _ hz) hy
  have e : s (foldAt a z) = s z := by
    obtain ⟨b, hb⟩ := foldAt_scale a z
    rw [hb]
    exact hs _ (exp_pos _) _
  rw [e] at hm
  exact hm

/-- A compact subset capturing both ranges; hence also the replay range for
every fold, a useful uniformity when choosing room for the wave geometry. -/
theorem OnRight.ranges [ProperSpace E]
    (h : OnRight g s) (he : Echo 1 s)
    {U : Set E} (hU : IsOpen U)
    (hg : ContinuousOn g {0}ᶜ) (hs : ContinuousOn s {0}ᶜ)
    (hgU : MapsTo g {0}ᶜ U) (hsU : MapsTo s {0}ᶜ U)
    {b : ℝ} {v : E} (hv : ∀ z, z ≠ 0 → ell z ≤ b → g z = v) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ MapsTo g {0}ᶜ K ∧ MapsTo s {0}ᶜ K := by
  have sub {l r : ℝ} : band (n := n) l r ⊆ {0}ᶜ := fun _ hz => hz.1
  let S := s '' band 0 (0 + shift (1 : ℕ))
  have hc : IsCompact S :=
    (isCompact_band ..).image_of_continuousOn (hs.mono sub)
  have hsS : MapsTo s {0}ᶜ S := by
    intro z hz
    obtain ⟨m, hm⟩ := exists_dy_mem_band hz 0 (k := (1 : ℕ)) (by decide)
    exact ⟨_, hm, he.int_mul m z⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    hc.exists_cthickening_subset_open hU ((image_mono sub).trans hsU.image_subset)
  obtain ⟨r, hr⟩ := h δ hδ
  let A : Set (V n) := {z | z ≠ 0 ∧ ell z ≤ b}
  have hA : (g '' A).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hv x hx.1 hx.2, hv y hy.1 hy.2]
  refine ⟨g '' A ∪ (g '' band b r ∪ Metric.cthickening δ S),
    hA.isCompact.union
      (((isCompact_band ..).image_of_continuousOn (hg.mono sub)).union hc.cthickening),
    union_subset ((image_mono (show A ⊆ {0}ᶜ from fun _ hx => hx.1)).trans hgU.image_subset)
      (union_subset ((image_mono sub).trans hgU.image_subset) hsub),
    ?_, fun z hz => .inr (.inr (Metric.self_subset_cthickening _ (hsS hz)))⟩
  intro z hz
  rcases le_total (ell z) b with hb | hb
  · exact .inl ⟨_, ⟨hz, hb⟩, rfl⟩
  rcases le_total (ell z) r with hl | hl
  · exact .inr (.inl ⟨_, ⟨hz, hb, hl⟩, rfl⟩)
  exact .inr (.inr (Metric.mem_cthickening_of_dist_le _ _ _ _ (hsS hz) (hr _ hz hl)))

end Tail

/-! ### Rolling up an auxiliary echo

A separate operation. To use the wave engine we also make a long-period
version of the replay. We always use the natural log cylinder coordinate
`ell`; hence the length conversion below (a period `p` counts dyadic scales).
A period is one hundred `step`s.
-/

def step (p : ℕ) : ℝ := shift p / 100

variable {p : ℕ}

theorem step_pos (hp : 0 < p) : 0 < step p :=
  div_pos (shift_pos (by exact_mod_cast hp)) (by norm_num)

theorem shift_step (p : ℕ) : shift p = 100 * step p := by
  rw [step]; ring

theorem step_tendsto : Tendsto step atTop atTop := by
  unfold step shift
  simp only [Int.cast_natCast]
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const
    (log_pos (by norm_num))).atTop_div_const (by norm_num)

/-- Choose a translate into the central band. -/
def wind (p : ℕ) (t : ℝ) : ℤ :=
  if hp : 0 < p then
    (existsUnique_add_zsmul_mem_Ico (shift_pos (k := p) (by exact_mod_cast hp)) t
      (-(50 * step p))).exists.choose
  else 0

theorem wind_small (hp : 0 < p) (t : ℝ) :
    |t + shift (wind p t * p)| ≤ 50 * step p := by
  rw [shift_mul, ← zsmul_eq_mul, abs_le, wind, dite_eq_left hp]
  have h := Ico_subset_Icc_self (existsUnique_add_zsmul_mem_Ico
    (shift_pos (k := p) (by exact_mod_cast hp)) t (-(50 * step p))).exists.choose_spec
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [shift_step]; ring

theorem reduce (hp : 0 < p) (j : ℤ) :
    ∃ k : ℤ, |shift (j + k * p)| ≤ 50 * step p :=
  ⟨wind p (shift j), by rw [shift_add]; exact wind_small hp _⟩

theorem exists_center (hp : 0 < p) (hx : x ≠ 0) :
    ∃ k : ℤ, |ell (dy (k * p) x)| ≤ 50 * step p :=
  ⟨wind p (ell x), by rw [ell_dy hx]; exact wind_small hp _⟩

variable {E : Type*} {f s : V n → E}

/-- Read the field in a representative dyadic translate. -/
def spool (p : ℕ) (f : V n → E) (x : V n) : E :=
  f (dy (wind p (ell x) * p) x)

@[simp] theorem spool_zero (p : ℕ) (f : V n → E) : spool p f 0 = f 0 := by simp [spool]

/-- Licence to roll `f` up. The period is one hundred steps; well
before we get halfway to ± one period, we agree with a periodic field. -/
structure Lap (p : ℕ) (f s : V n → E) : Prop where
  pos : 0 < p
  echo : Echo p s
  seam ⦃x : V n⦄ : x ≠ 0 → 20 * step p ≤ |ell x| → f x = s x

theorem outer (hp : 0 < p) (hx : x ≠ 0) {i j : ℤ} (hij : i ≠ j)
    (hj : |ell (dy (j * p) x)| ≤ 60 * step p) :
    20 * step p ≤ |ell (dy (i * p) x)| := by
  have d : 100 * step p ≤ |ell (dy (i * p) x) - ell (dy (j * p) x)| := by
    rw [ell_dy hx, ell_dy hx, add_sub_add_left_eq_sub, shift_mul, shift_mul,
      ← sub_mul, abs_mul, ← Int.cast_sub, shift_step]
    rw [abs_of_pos (by have := step_pos hp; positivity : 0 < 100 * step p)]
    refine le_mul_of_one_le_left (by have := step_pos hp; positivity) ?_
    exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hij)))
  linarith [step_pos hp, abs_sub (ell (dy (i * p) x)) (ell (dy (j * p) x))]

theorem Lap.shifted (h : Lap p f s) (hx : x ≠ 0) {j : ℤ}
    (hj : |ell (dy (j * p) x)| ≤ 60 * step p) :
    spool p f x = f (dy (j * p) x) := by
  let i := wind p (ell x)
  change f (dy (i * p) x) = _
  have hi : |ell (dy (i * p) x)| ≤ 60 * step p := by
    rw [ell_dy hx]
    exact (wind_small h.pos _).trans (by linarith [step_pos h.pos])
  rcases eq_or_ne i j with rfl | hne
  · rfl
  rw [h.seam ((dy_eq_zero _).not.mpr hx) (outer h.pos hx hne hj),
    h.seam ((dy_eq_zero _).not.mpr hx) (outer h.pos hx hne.symm hi),
    h.echo.int_mul, h.echo.int_mul]

theorem Lap.central (h : Lap p f s) (hx : x ≠ 0)
    (hb : |ell x| ≤ 60 * step p) : spool p f x = f x := by
  simpa using h.shifted hx (j := 0) (by simpa using hb)

theorem Lap.spool_echo (h : Lap p f s) : Echo p (spool p f) := by
  intro z
  obtain rfl | hz := eq_or_ne z 0
  · rw [dy_of_zero]
  obtain ⟨j, hj⟩ := exists_center h.pos hz
  have hj' := hj.trans (show 50 * step p ≤ 60 * step p by linarith [step_pos h.pos])
  have e : dy ((j - 1) * p) (dy p z) = dy (j * p) z := by
    rw [← dy_add]
    congr 1
    ring
  rw [h.shifted hz hj',
    h.shifted ((dy_eq_zero _).not.mpr hz) (j := j - 1) (by rwa [e]), e]

theorem Lap.spool_germ (h : Lap p f s) (hx : x ≠ 0) :
    ∃ i : ℤ, spool p f =ᶠ[𝓝 x] fun z => f (dy i z) := by
  obtain ⟨j, hj⟩ := exists_center h.pos hx
  use j * p
  have hm : ContinuousAt (fun z => |ell (dy (j * p) z)|) x :=
    ((contDiffAt_ell (m := 0) ((dy_eq_zero _).not.mpr hx)).continuousAt.comp
      (contDiff_dy (m := 0) _).continuous.continuousAt).abs
  filter_upwards [eventually_ne_nhds hx, hm.eventually
    (ge_mem_nhds (hj.trans_lt (show 50 * step p < 60 * step p by linarith [step_pos h.pos])))]
    with y hy hi
  exact h.shifted hy hi

theorem Lap.spool_cd [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Lap p f s) {k : ℕ} {r : ℝ} (hf : CdBall k f r) :
    CdBall k (spool p f) r := by
  refine ⟨⟨by rw [spool_zero, hf.isCd.at_zero], ?_⟩, hf.nonneg, ?_⟩
  · intro z hz
    obtain ⟨i, e⟩ := h.spool_germ hz
    exact ((hf.recenter i).isCd.contDiffAt hz).congr_of_eventuallyEq e
  · intro z hz
    obtain ⟨i, e⟩ := h.spool_germ hz
    rw [cnorm_congr e]
    exact (hf.recenter i).bound hz

/-! ### Two damping transfers

* The replay, converging on both ends to a period-one anchor, is
  modeled on gentle metrics.
* For a sequence of echoes of growing periods, if on the central bands
  we have uniform convergence (values) to a fixed modeled metric and
  uniform cylinder bounds, then all
  sufficiently late echoes **as a family** are modeled on gentle
  metrics. We reduce every translate back to the central band, still
  with room growing on both sides. A few derivatives to spare convert
  value convergence to local jet convergence.

In particular we need not check rays in the seams separately.
-/

open Ultra Damping

theorem ev_finite {α : Type*} {K : Set α} (hk : K.Finite) {a : Hy α}
    (ha : Ev (a ∈ K)) : ∃ b : α, Ev (a = b) := by
  by_contra! h
  have hn : Ev (∀ b ∈ K, a ≠ b) :=
    hk.eventually_all.mpr fun b _ => ev_not.mpr (h b)
  obtain ⟨_, hb, hb'⟩ := (ha.and hn).exists
  exact hb' _ hb rfl

theorem ascoli {F : Hy Fabric} {g : Fabric} {r : ℝ}
    (hb : Ev (CdBall 3 F r))
    (hp : ∀ x : V 4, x ≠ 0 → Near (𝓝 (g x)) (F x)) :
    TendsCOn 2 uf (@F) g X := by
  have ht : Tendsto (@F) uf (𝓝 (puncture g)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    obtain rfl | hx := eq_or_ne x 0
    · rw [puncture_at_zero]
      exact tendsto_const_nhds.congr' (hb.mono fun h => h.isCd.at_zero.symm)
    · rw [puncture_eq _ hx]
      exact hp x hx
  intro x hx
  exact (cd_ascoli (k := 2) ht hb x hx).congr (.of_forall fun _ => rfl) (puncture_ev _ hx)

theorem Both.ends {f s : Fabric} (h : Both f s) {r : ℝ}
    (hb : CdBall 3 f r) (he : Echo 1 s)
    {j : Hy ℤ} (hj : ∀ n : ℤ, Ev (n ≤ |j|)) :
    TendsCOn 2 uf (fun _ => recenter j f) s X := by
  refine ascoli (.of_forall (hb.recenter _)) ?_
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr⟩ := h _ (half_pos hε)
  obtain ⟨n, hn⟩ := exists_int_gt ((r + |ell x|) / log 2)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [hj n] with i hi
  rw [recenter_apply, ← show s (dy j x) = s x by simpa using he.int_mul j x]
  refine (hr _ ((dy_eq_zero _).not.mpr hx) ?_).trans_lt (half_lt_self hε)
  have hl : r + |ell x| < |shift j| := by
    rw [shift, abs_mul, abs_of_pos hlog, ← Int.cast_abs, ← div_lt_iff₀ hlog]
    exact hn.trans_le (Int.cast_le.mpr hi)
  rw [ell_dy hx]
  have e := abs_sub_abs_le_abs_sub (shift j) (-ell x)
  rw [abs_neg, sub_neg_eq_add, add_comm] at e
  linarith

variable {k : ℕ}

theorem Both.modeled [TransferAPI] {f s : Fabric} (h : Both f s)
    (hb : Base f) (hc : (cdGauge 3).mem f) (he : Echo 1 s) (hs : Gentle k s) :
    Modeled (Gentle k) f := by
  obtain ⟨r, (hc : CdBall 3 f r)⟩ := hc
  have hg : Gentle k f := TransferAPI.gentle_ends hb
    (fun _ hx => (hc.isCd.contDiffAt hx).of_le (by norm_num))
    (fun _ hj => ⟨s, hs, h.ends hc he hj⟩)
  intro j
  by_cases hj : ∀ n : ℤ, Ev (n ≤ |j|)
  · exact ⟨s, hs, h.ends hc he hj⟩
  obtain ⟨n, hn⟩ := not_forall.mp hj
  obtain ⟨a, ha⟩ := ev_finite (finite_Icc (-n) n)
    ((ev_not.mpr hn).mono fun h => abs_le.mp (not_le.mp h).le)
  refine ⟨_, stableGentle hg a,
    ascoli (.of_forall (hc.recenter _)) (fun _ _ => tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [ha] with i hi
  rw [hi]

/-- A sequence of echoes, period `p`, approaching `f` in a little
more than a fundamental band. -/
structure Run (f : Fabric) (q : ℕ → Fabric) : Prop where
  echo : ∀ᶠ p in atTop, Echo p (q p)
  cd : ∃ r : ℝ, ∀ᶠ p in atTop, CdBall 3 (q p) r
  central (ε : ℝ) : 0 < ε →
    ∀ᶠ p in atTop, ∀ x, x ≠ 0 → |ell x| ≤ 60 * step p → dist (q p x) (f x) ≤ ε

namespace Run

variable {F : Fabric} {q : ℕ → Fabric}

theorem modeled_inf (h : Run F q) {P : Fabric → Prop}
    (hf : Modeled P F) {p : Hy ℕ} (hp : Near atTop p) :
    Modeled P (q p) := by
  obtain ⟨r, hb⟩ := h.cd
  intro j
  have ex : Ev (∃ k, |shift (j + k * p)| ≤ 50 * step p) :=
    (hp.ev (eventually_gt_atTop 0)).mono fun hi => reduce hi _
  obtain ⟨k, hk⟩ := ev_exists.mp ex
  obtain ⟨g, hg, ht⟩ := hf (j + k * p)
  refine ⟨g, hg, ascoli ((hp.ev hb).mono fun hi => hi.recenter _) ?_⟩
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht' : Ev (dist (F (dy (j + k * p) x)) (g x) < ε / 2) :=
    Metric.tendsto_nhds.mp ((ht x hx).tendsto_apply tendsto_const_nhds) _ (half_pos hε)
  filter_upwards [ht', hk, hp.ev h.echo, hp.ev (h.central _ (half_pos hε)),
    (hp.map step_tendsto).ev (eventually_ge_atTop (|ell x| / 10))]
    with i hf' hj he hc hlarge
  have e : q p (dy (j + k * p) x) = q p (dy j x) := by
    rw [add_comm, dy_add, he.int_mul]
  rw [recenter_apply, ← e]
  refine (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (hc _ ((dy_eq_zero _).not.mpr hx) ?_) hf').trans_eq
      (add_halves ε))
  rw [ell_dy hx]
  linarith [abs_add_le (ell x) (shift (j + k * p))]

theorem modeled [TransferAPI] (h : Run F q) (hf : Modeled (Gentle k) F) :
    ∃ n : ℕ, ∀ p : Hy ℕ, Ev (n ≤ p) → Modeled (Gentle k) (q p) := by
  have hg : ∀ᶠ p in atTop, Gentle k (q p) :=
    eventually_iff_near.mpr fun _ hp => (h.modeled_inf hf hp).ev_gentle
  obtain ⟨r, hc⟩ := h.cd
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((((eventually_gt_atTop 0).and hg).and h.echo).and hc)
  refine ⟨n, fun p hp => ?_⟩
  by_cases ht : ∀ a : ℕ, Ev (a ≤ p)
  · exact h.modeled_inf hf (near_atTop.mpr ht)
  obtain ⟨a, hb⟩ := not_forall.mp ht
  obtain ⟨p₀, hp₀⟩ := ev_finite (finite_Iio a) ((ev_not.mpr hb).mono fun h => not_le.mp h)
  have hnp : n ≤ p₀ := ev_const.mp ((hp.and hp₀).mono fun h => h.1.trans_eq h.2)
  obtain ⟨⟨⟨hpos, hg₀⟩, he₀⟩, hc₀⟩ := hn p₀ hnp
  refine Modeled.of_echo stableGentle hg₀ hpos he₀ ?_
    (ascoli (r := r) ?_ (fun x _ => tendsto_const_nhds.congr' ?_))
  all_goals
    filter_upwards [hp₀] with i hi
    rw [hi]
  · exact he₀
  · exact hc₀

/-- Range control inherited by the sequence, up to an arbitrarily small
thickening of the range of the limit. -/
theorem range (h : Run F q) {K : Set (EAlg.Ten ℝ)} (hK : MapsTo F X K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, MapsTo (q p) X (Metric.cthickening ε K) := by
  filter_upwards [eventually_gt_atTop 0, h.echo, h.central ε hε] with p hp he hc
  intro x hx
  obtain ⟨j, hj⟩ := exists_center hp hx
  have hne := (dy_eq_zero (j * p)).not.mpr hx
  rw [← he.int_mul j x]
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (hK hne)
    (hc _ hne (hj.trans (by linarith [step_pos hp])))

end Run

end Replay

/-!
## A periodic patch

Take two fields: the first to cover a long central strip and the second, of
period 1, to take over on the right. We want a long-period echo, so also
return to the second field on the left to match the seam. The left
transition is unconstrained (it will be outside camera range); the right
transition will be in a region of very high accuracy between the fields.
Here we detail the operation on cylinder fields, launch and seed, and
prove its cost independent of period. With matching ends on the metric,
the echoes will form a Run for damping purposes.
-/

section Patch

open Render Real

section Launch
/-! First, a local lemma and launch extension of `spool`. -/

open Render.Gas

variable {n : ℕ} {f g : Phase n} {x : V n}

theorem pnorm_congr {k : ℕ} {q : V 3} (h : f =ᶠ[𝓝 x] g) :
    pnorm k f x q = pnorm k g x q := by
  unfold pnorm
  apply jnorm_congr
  have ht : Tendsto (fun z : V n × V 3 => rad x • z.1) (𝓝 (dir x, q)) (𝓝 x) := by
    simpa only [rad_smul_dir] using (continuous_fst.tendsto (dir x, q)).const_smul (rad x)
  filter_upwards [ht.eventually h] with z hz
  exact congrFun hz z.2

theorem Lap.spool_phase {p l k : ℕ} {r : ℝ} (h : Lap p f g)
    (hf : PhaseBall l k f r) : PhaseBall l k (spool p f) r := by
  have germ {x : V n} (hx : x ≠ 0) :
      ∃ i : ℤ, spool p f =ᶠ[𝓝 x] scroll i f := h.spool_germ hx
  refine ⟨⟨by rw [spool_zero, hf.isPhase.at_zero], ?_, ?_⟩, hf.nonneg, ?_⟩
  · intro x
    obtain rfl | hx := eq_or_ne x 0
    · rw [spool_zero]; exact hf.isPhase.profile _
    obtain ⟨i, e⟩ := germ hx
    rw [e.self_of_nhds]
    exact (hf.scroll i).isPhase.profile _
  · intro x q hx
    obtain ⟨i, e⟩ := germ hx
    apply ((hf.scroll i).isPhase.contDiffAt hx).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (x, q)).eventually e] with z hz using congrFun hz _
  · intro x q hx
    obtain ⟨i, e⟩ := germ hx
    rw [pnorm_congr e]
    exact (hf.scroll i).bound hx

end Launch

variable {n p : ℕ} {x : V n}

def Long (p : ℕ) : Prop := 0 < p ∧ 2 ≤ step p

theorem eventually_long : ∀ᶠ p in atTop, Long p :=
  (eventually_gt_atTop 0).and (step_tendsto.eventually (eventually_ge_atTop 2))

open Cone.Slow

def strip (p : ℕ) : V n → ℝ :=
  jump (-(2 * step p)) - jump (step p / 2)

theorem strip_cd (n k : ℕ) : ∃ C : ℝ, ∀ p, CdBall k (strip (n := n) p) C := by
  obtain ⟨c, hc⟩ := jump_cd (n := n) k
  exact ⟨c + c, fun _ => (cdGauge_valid k).sub (hc _) (hc _)⟩

theorem strip_mem (hp : Long p) : strip p x ∈ Icc (0 : ℝ) 1 := by
  rw [strip, Pi.sub_apply]
  obtain rfl | hx := eq_or_ne x 0
  · simp [jump_zero]
  have bd (a : ℝ) : 0 ≤ jump a x ∧ jump a x ≤ 1 := by
    rw [jump, puncture_eq _ hx]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  rcases le_total (ell x) (step p / 2) with h | h
  · rw [jump_left h, sub_zero]; exact bd _
  · rw [jump_right hx (by linarith [hp.2])]
    constructor <;> linarith [(bd (step p / 2)).1, (bd (step p / 2)).2]

theorem strip_inner (hp : Long p) (hx : x ≠ 0)
    (hb : ell x ∈ Icc (-step p) (step p / 2)) : strip p x = 1 := by
  rw [strip, Pi.sub_apply, jump_left hb.2, jump_right hx (by linarith [hp.2, hb.1]), sub_zero]

theorem strip_outer (hp : Long p) (hx : x ≠ 0)
    (hb : ell x ≤ -(2 * step p) ∨ step p ≤ ell x) : strip p x = 0 := by
  rw [strip, Pi.sub_apply]
  rcases hb with h | h
  · rw [jump_left h, jump_left (by linarith [hp.2]), sub_self]
  · rw [jump_right hx (by linarith [hp.2]), jump_right hx (by linarith [hp.2]), sub_self]

section Fields

/-! Operation and pointwise estimates. -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {f s : V n → E}

def smear (p : ℕ) (f s : V n → E) : V n → E :=
  s + strip (n := n) p • (f - s)

/-- Patch a long central background to the periodic anchor. -/
def bandage (p : ℕ) (f s : V n → E) : V n → E :=
  spool p (smear p f s)

theorem smear_lap (hp : Long p) (hs : Echo 1 s) (f : V n → E) :
    Lap p (smear p f s) s := by
  refine ⟨hp.1, hs.of_dvd (one_dvd _), fun x hx hb => ?_⟩
  have ho : ell x ≤ -(2 * step p) ∨ step p ≤ ell x := by
    rcases le_abs.mp hb with h | h
    · exact .inr (by linarith [hp.2])
    · exact .inl (by linarith [hp.2])
  rw [smear, Pi.add_apply, Pi.smul_apply', strip_outer hp hx ho, zero_smul, add_zero]

theorem bandage_echo (hp : Long p) (hs : Echo 1 s) :
    Echo p (bandage p f s) :=
  (smear_lap hp hs f).spool_echo

theorem bandage_eq (hp : Long p) (hs : Echo 1 s)
    (hx : x ≠ 0) (hb : |ell x| ≤ 60 * step p) :
    bandage p f s x = s x + strip p x • (f x - s x) :=
  (smear_lap hp hs f).central hx hb

theorem bandage_middle (hp : Long p) (hs : Echo 1 s)
    (hx : x ≠ 0) (hb : ell x ∈ Icc (-step p) (step p / 2)) :
    bandage p f s x = f x := by
  rw [bandage_eq hp hs hx, strip_inner hp hx hb, one_smul, add_sub_cancel]
  rw [abs_le]; constructor <;> linarith [hp.2, hb.1, hb.2]

theorem bandage_right (hp : Long p) (hs : Echo 1 s)
    (hx : x ≠ 0) (hb : ell x ∈ Icc (step p) (12 * step p)) :
    bandage p f s x = s x := by
  rw [bandage_eq hp hs hx, strip_outer hp hx (.inr hb.1), zero_smul, add_zero]
  rw [abs_le]; constructor <;> linarith [hp.2, hb.1, hb.2]

theorem bandage_sub (hp : Long p) (hs : Echo 1 s)
    (hx : x ≠ 0) (hb : |ell x| ≤ 60 * step p) :
    ∃ a : ℝ, a ∈ Icc 0 1 ∧ f x - bandage p f s x = a • (f x - s x) := by
  have ht := strip_mem (x := x) hp
  refine ⟨1 - strip p x, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  rw [bandage_eq hp hs hx hb, sub_smul, one_smul]; abel

theorem bandage_value (hp : Long p) (hs : Echo 1 s) (hx : x ≠ 0) :
    ∃ y, y ≠ 0 ∧ ∃ a : ℝ, a ∈ Icc 0 1 ∧
      bandage p f s x = (1 - a) • s y + a • f y := by
  obtain ⟨j, hj⟩ := exists_center hp.1 hx
  have hy := (dy_eq_zero (j * p)).not.mpr hx
  refine ⟨_, hy, strip p (dy (j * p) x), strip_mem hp, ?_⟩
  rw [← (bandage_echo hp hs).int_mul j x, bandage_eq hp hs hy
    (hj.trans (by linarith [hp.2])), smul_sub, sub_smul, one_smul]; abel

end Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f s : V n → E}

theorem bandage_dist (hp : Long p) (hs : Echo 1 s)
    (hx : x ≠ 0) (hb : |ell x| ≤ 60 * step p) :
    dist (bandage p f s x) (f x) ≤ dist (f x) (s x) := by
  obtain ⟨a, ha, e⟩ := bandage_sub (f := f) hp hs hx hb
  rw [dist_comm, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ha.2

/-! Costs independent of the period. -/

theorem bandage_cd {k : ℕ} (hs : Echo 1 s)
    (hf : (cdGauge k).mem f) (hc : (cdGauge k).mem s) :
    ∃ C : ℝ, ∀ p, Long p → CdBall k (bandage p f s) C := by
  obtain ⟨a, ha⟩ := strip_cd n k
  obtain ⟨b, hb⟩ := hf
  obtain ⟨c, hc⟩ := hc
  refine ⟨c + 2 ^ k * a * (b + c), fun p hp => ?_⟩
  apply (smear_lap hp hs f).spool_cd
  exact (cdGauge_valid k).add hc ((ha p).smul ((cdGauge_valid k).sub hb hc))

theorem bandage_phase {f s : Gas.Phase n} {l k : ℕ} (hs : Echo 1 s)
    (hf : (Gas.phaseGauge l k).mem f) (hc : (Gas.phaseGauge l k).mem s) :
    ∃ C : ℝ, ∀ p, Long p → Gas.PhaseBall l k (bandage p f s) C := by
  obtain ⟨a, ha⟩ := strip_cd n k
  obtain ⟨b, hb⟩ := hf
  obtain ⟨c, hc⟩ := hc
  refine ⟨c + 2 ^ k * a * (b + c), fun p hp => ?_⟩
  apply (smear_lap hp hs f).spool_phase
  exact Gas.phaseGauge_valid.add hc (Gas.PhaseBall.lmul (Gas.phaseGauge_valid.sub hb hc) (ha p))

theorem Both.bandage_run {f s : Tensor} (h : Both f s) (hs : Echo 1 s)
    (hf : (cdGauge 3).mem f) (hc : (cdGauge 3).mem s) :
    Run f (bandage · f s) := by
  obtain ⟨C, hC⟩ := bandage_cd hs hf hc
  refine ⟨eventually_long.mono (fun _ hp => bandage_echo hp hs),
    ⟨C, eventually_long.mono hC⟩, ?_⟩
  intro ε hε
  obtain ⟨r, hr⟩ := h ε hε
  filter_upwards [eventually_long, step_tendsto.eventually (eventually_ge_atTop (2 * r))]
    with p hp hl x hx hb
  by_cases he : r ≤ |ell x|
  · exact (bandage_dist hp hs hx hb).trans (hr _ hx he)
  · replace he := abs_lt.mp (not_le.mp he)
    rw [bandage_middle hp hs hx, dist_self]
    · exact hε.le
    · constructor <;> linarith [hp.2]

/-- Seed of the periodic patch. -/
def ream (p : ℕ) (f s : Seed) : Seed :=
  (bandage p f.1 s.1, bandage p f.2 s.2)

theorem ream_seedC {f s : Seed} {k : ℕ}
    (hs : Echo 1 s.1) (hs' : Echo 1 s.2)
    (hf : (seedC (gasMode 2) k).mem f) (hc : (seedC (gasMode 2) k).mem s) :
    ∃ C : ℝ, ∀ p, Long p → seedC (gasMode 2) k (ream p f s) C := by
  obtain ⟨_, h⟩ := hf
  obtain ⟨_, g⟩ := hc
  obtain ⟨r, hr⟩ := bandage_cd hs ⟨_, h.1⟩ ⟨_, g.1⟩
  obtain ⟨t, ht⟩ := bandage_phase hs' ⟨_, h.2.2⟩ ⟨_, g.2.2⟩
  refine ⟨max r t, fun p hp => ⟨(cdGauge_valid k).mono (hr p hp) (le_max_left ..),
    ?_, Gas.phaseGauge_valid.mono (ht p hp) (le_max_right ..)⟩⟩
  intro h
  cases h

open Ultra Damping

/-! All sufficiently late patches as one family, to keep the data entering
the gas estimates old. The Modeled test itself uses Hy as usual; this
is not yet our wave limit. -/

theorem modeled_of_eq {P : Fabric → Prop} {g h : Hy Fabric}
    (hg : Modeled P g) (e : Ev (h = g)) : Modeled P h := by
  intro j
  obtain ⟨a, ha, ht⟩ := hg j
  refine ⟨a, ha, fun x hx => (ht x hx).congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually e] with z hz
  rw [hz]

theorem seed_mono {y : Seed} {k : ℕ} {r t : ℝ}
    (h : seedC (gasMode 2) k y r) (hle : r ≤ t) :
    seedC (gasMode 2) k y t :=
  ⟨CdBall.mono h.1 hle, h.2.1, Gas.phaseGauge_valid.mono h.2.2 hle⟩

/-- A family containing all sufficiently long-period seed patches.
Their block fields can be inserted separately. -/
structure Library (k : ℕ) (K : Set (EAlg.Ten ℝ)) (f s : Seed) (S : Set Seed) : Prop where
  fake : f ∈ S
  station : s ∈ S
  patched : ∀ᶠ p in atTop, ream p f s ∈ S
  range : ∀ y ∈ S, MapsTo y.1 X K
  gauge : ∃ C : ℝ, ∀ y ∈ S, seedC (gasMode 2) k y C
  models : ∀ y : Hy Seed, Ev (y ∈ S) → Modeled (Gentle k) y.1

theorem Both.library [TransferAPI] {f s : Seed} {k : ℕ} {K : Set (EAlg.Ten ℝ)}
    (h : Both f.1 s.1) (hk : 3 ≤ k)
    (hf : Base f.1) (hs : Gentle k s.1)
    (hf' : (seedC (gasMode 2) k).mem f) (hs' : (seedC (gasMode 2) k).mem s)
    (he : Echo 1 s.1) (he' : Echo 1 s.2)
    (mf : MapsTo f.1 X K) (ms : MapsTo s.1 X K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S, Library k (Metric.cthickening ε K) f s S := by
  obtain ⟨c, hc⟩ := ream_seedC he he' hf' hs'
  obtain ⟨a, ha⟩ := hf'
  obtain ⟨b, hb⟩ := hs'
  have mf' : (cdGauge 3).mem f.1 := ⟨_, CdBall.lower ha.1 hk⟩
  have ms' : (cdGauge 3).mem s.1 := ⟨_, CdBall.lower hb.1 hk⟩
  have model_f := h.modeled hf mf' he hs
  have both_s : Both s.1 s.1 := fun _ he => ⟨0, fun _ _ _ => by rw [dist_self]; exact he.le⟩
  have model_s := both_s.modeled hs.base ms' he hs
  have hr := h.bandage_run he mf' ms'
  obtain ⟨n, hn⟩ := hr.modeled model_f
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((eventually_long.and (hr.range mf hε)).and
    (eventually_ge_atTop n))
  refine ⟨{y | y = f ∨ y = s ∨ ∃ p, m ≤ p ∧ y = ream p f s},
    .inl rfl, .inr (.inl rfl),
    (eventually_ge_atTop m).mono (fun p hp => .inr (.inr ⟨p, hp, rfl⟩)),
    ?_, ⟨max a (max b c), ?_⟩, ?_⟩
  · rintro y (rfl | rfl | ⟨p, hp, rfl⟩)
    · exact mf.mono_right (Metric.self_subset_cthickening _)
    · exact ms.mono_right (Metric.self_subset_cthickening _)
    · exact (hm p hp).1.2
  · rintro y (rfl | rfl | ⟨p, hp, rfl⟩)
    · exact seed_mono ha (le_max_left ..)
    · exact seed_mono hb (le_max_of_le_right (le_max_left ..))
    · exact seed_mono (hc p (hm p hp).1.1) (le_max_of_le_right (le_max_right ..))
  · intro y hy
    rcases ev_or.mp hy with h | h
    · exact modeled_of_eq model_f (h.mono (congrArg Prod.fst))
    rcases ev_or.mp h with h | h
    · exact modeled_of_eq model_s (h.mono (congrArg Prod.fst))
    obtain ⟨p, hp⟩ := ev_exists.mp h
    exact modeled_of_eq (hn p (hp.mono fun h => (hm _ h.1).2))
      (hp.mono fun h => congrArg Prod.fst h.2)

/-! ### Preparing an echo for the statistical wave law

Besides the seed there is a block: also patch it, from the actual core
and station blocks. Positivity of these auxiliary fields causes no
restriction on the patch region. Here we check the elementary background
bounds. No waveform yet.
-/

open Stat Stat.D

/-- The patched core. We use zero stress. -/
def issue (p : ℕ) (f s : Core) : Core :=
  (ream p f.1 s.1, 0, bandage p f.block s.block)

theorem pos_mix {u v : Block} (hu : u.Pos) (hv : v.Pos)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    Block.Pos ((1 - a) • u + a • v) := by
  rcases ha.1.eq_or_lt with e | hp
  · simpa [← e] using hu
  rcases ha.2.eq_or_lt with e | hl
  · simpa [e] using hv
  have hp' := sub_pos.mpr hl
  simp only [Block.Pos, Block.A, Block.B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul]
  exact ⟨(hu.1.smul hp').add (hv.1.smul hp), (hu.2.smul hp').add (hv.2.smul hp)⟩

theorem issue_loops (hp : Long p) {f s : Core} (hs : Loops 1 s) :
    Loops p (issue p f s) := by
  unfold issue ream
  exact .prod
    (.prod ((loops_field _).mpr (bandage_echo hp hs.fst.fst.echo))
      ((loops_field _).mpr (bandage_echo hp hs.fst.snd.echo)))
    (.prod .zero ((loops_field _).mpr (bandage_echo hp hs.snd.snd.echo)))

/-- Block requirements in the background test. -/
structure Prepared (b : Hy BlockField) : Prop where
  nice : CNice sharp 1 1 b
  pos : Ev (BlockField.Pos b)
  halo ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {u | Block.Pos u} (b x)

theorem prepared {d : Hy Core} (h : Background d) :
    Prepared d.block := ⟨h.block, h.pos, fun _ hx => h.blockPos hx⟩

theorem budget {c : Hy ℝ} (hc : Std 2 c) : c ≲[sharp] 1 := by
  rw [sharp.bound_one, Budget.ok_level_iff]
  exact ⟨_, hc.map abs, .of_forall le_rfl⟩

theorem Prepared.patch {u v b : Hy BlockField} {P : Hy ℕ}
    (hu : Prepared u) (hv : Prepared v) (su : Std 2 u) (sv : Std 2 v)
    (he : Ev (Echo 1 v)) (hp : Ev (Long P))
    (hb : Ev (b = bandage P u v)) : Prepared b where
  nice := by
    apply CNice.of_cdGauge
    intro k
    have ex : Ev (∃ c : ℝ, ∀ p, Long p → CdBall k (bandage p u v) c) := by
      filter_upwards [he, (hu.nice.cdGauge k).mem, (hv.nice.cdGauge k).mem]
        with _ he hu hv using bandage_cd he hu hv
    obtain ⟨c, sc, hc⟩ := Std.ev_exists (k := 2) (by ustd [su, sv]) |>.mp ex
    refine ⟨c, ?_, budget sc⟩
    filter_upwards [hc, hp, hb] with _ hc hp hb
    rw [hb]; exact hc _ hp
  pos := by
    filter_upwards [hb, hp, he, hu.pos, hv.pos] with _ hb hp he pu pv x hx
    obtain ⟨y, hy, a, ha, e⟩ := bandage_value (f := u) hp he hx
    rw [hb, e]
    exact pos_mix (pv hy) (pu hy) ha
  halo {x} hx := by
    let mix (t : ℝ × Block × Block) : Block := (1 - t.1) • t.2.1 + t.1 • t.2.2
    have ex : Ev (∃ y a, y ≠ 0 ∧ a ∈ Icc (0 : ℝ) 1 ∧ mix (a, v y, u y) = b x) := by
      filter_upwards [hb, hp, he, hx] with _ hb hp he hx
      obtain ⟨y, hy, a, ha, e⟩ := bandage_value (f := u) hp he hx
      rw [hb]
      exact ⟨y, a, hy, ha, e.symm⟩
    obtain ⟨y, h⟩ := ev_exists.mp ex
    obtain ⟨a, h⟩ := ev_exists.mp h
    have hy := h.mono And.left
    have ha : Halo 2 (Icc (0 : ℝ) 1) a :=
      .of_isCompact isCompact_Icc (h.mono fun h => h.2.1)
    refine ((ha.prod ((hv.halo hy).prod (hu.halo hy))).map (f := mix)
      (fun _ _ => by unfold mix; fun_prop) ?_).congr (h.mono fun h => h.2.2)
    exact fun _ hz => pos_mix hz.2.1 hz.2.2 hz.1

/-- Any library member has good background bounds when paired with
a prepared block, in particular the patched core by `Prepared.patch`. -/
theorem background {d : Hy Core} {k : Hy ℕ} {K : Hy (Set (EAlg.Ten ℝ))}
    {f s : Hy Seed} {S : Hy (Set Seed)}
    (h : Ev (Library k K f s S))
    (hK : Ev (IsCompact K ∧ K ⊆ {a | Sliced (EAlg.mat a)}))
    (sK : Std 2 K) (sS : Std 2 S) (sk : Std 2 k) (hk : Huge 0 ↑k)
    (hd : Ev (d.1 ∈ S)) (hz : Ev (d.stress = 0)) (hb : Prepared d.block) :
    Background d := by
  obtain ⟨c, sc, hc⟩ := (Std.ev_exists (k := 2) (by ustd [sS, sk])).mp (h.mono Library.gauge)
  have high (j : ℕ) : Ev (j ≤ k) :=
    (hk j (.const _)).mono fun h => Nat.cast_le.mp h.le
  refine { g := CNice.of_cdGauge ?_
           stress := CNice.of_cdGauge ?_
           block := hb.nice
           launch := ?_
           metric := ?_
           blockPos := hb.halo
           good := ?_
           pos := hb.pos }
  · intro j
    refine ⟨c, ?_, budget sc⟩
    filter_upwards [hc, hd, high j] with _ hc hd hj using CdBall.lower (hc _ hd).1 hj
  · intro j
    refine ⟨0, ?_, budget (.const _)⟩
    filter_upwards [hz] with _ hz
    rw [hz]
    exact (cdGauge_valid j).zero
  · intro j
    refine ⟨c, ?_, budget sc⟩
    filter_upwards [hc, hd, high j] with _ hc hd hj using Gas.PhaseBall.of_le (hc _ hd).2.2 hj
  · intro x hx
    refine Halo.of_compact_subset sK (hK.mono And.left) (hK.mono And.right) ?_
    filter_upwards [h, hd, hx] with _ h hd hx using h.range _ hd hx
  · filter_upwards [h, hd, hK] with _ h hd hK x hx using hK.2 (h.range _ hd hx)

end Patch

/-!
## Costs far out on the right

The actual core converges to the station exponentially, but we have
no a priori lower bound on the rate, nor do we tune the estimates to
any particular rate. In the wave limit, all such data are old; the
logarithm of the frequency is large by comparison, and our period
lengths are super-logarithmic. On such distances the errors are tiny.

We need this also for the gauge block; on the right it is canonical,
costing us a derivative on the metric. The argument will use local
interpolation. Also deduce ordinary convergence at infinity.
-/

section Distance

open Ultra Stat Real

variable [Freq]

/-- Super-logarithmic distance to the right. -/
def Remote (t : Hy ℝ) : Prop :=
  ∀ a : Hy ℝ, Std 2 a → Ev (a * log Freq.N < t)

variable [Later] {s t : Hy ℝ}

theorem remote_sq {c : ℝ} (hc : 0 < c) :
    Remote (log Freq.N ^ 2 * c) := by
  intro a ha
  filter_upwards [Later.huge.log.pos, Later.huge.log _ (ha.map (· / c))] with i h hl
  rw [pow_two, mul_right_comm]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hl) h

omit [Later] in
theorem Remote.mono (h : Remote s) (hst : Ev (s ≤ t)) : Remote t := by
  intro a ha
  filter_upwards [h a ha, hst] with i hs hst using hs.trans_le hst

theorem remote_step {p : Hy ℕ} (h : Ev (log Freq.N ^ 2 ≤ p)) :
    Remote (step p / 2) := by
  have hc := log_pos (show (1 : ℝ) < 2 by norm_num)
  refine (remote_sq (show 0 < log 2 / 200 by positivity)).mono ?_
  filter_upwards [h] with i hi
  rw [step, shift, Int.cast_natCast]
  linarith [mul_le_mul_of_nonneg_right hi hc.le]

theorem Remote.huge (h : Remote t) : Huge 2 t :=
  Later.huge.log.mono ((h 1 (.const _)).mono fun hi => (by simpa only [one_mul] using hi.le))

theorem Remote.sub_const (h : Remote t) (c : ℝ) : Remote (t - c) := by
  intro a ha
  filter_upwards [h _ (ha.map (· + 1)), Later.huge.log c (.const _)] with i ht hl
  linarith

omit [Later] in
theorem Remote.exp (h : Remote t) (hs : Std 2 s) (hs' : Ev (0 < s)) :
    Tiny (Real.exp (-s * t)) := by
  rw [tiny_iff]
  intro m
  filter_upwards [h _ (hs.map ((m : ℝ) / ·)), hs', Freq.huge.pos] with i hi hp hN
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at hi
  rw [abs_of_pos (exp_pos _), ← exp_log hN, ← exp_nat_mul, ← exp_add, exp_lt_one_iff]
  linarith

theorem old_poly {c : Hy ℝ} (hc : Std 2 c) : c ≲[poly] 1 :=
  (budget hc).mono (sharp_le.trans subpow_le_poly)

theorem Remote.small {b c : Hy ℝ} (h : Remote t) (hs : Std 2 s) (hs' : Ev (0 < s))
    (hc : Std 2 c) (hb : Ev (0 ≤ b)) (he : Ev (b ≤ c * Real.exp (-s * t))) :
    Tiny b :=
  Tiny.of_bound (Tiny.mul_left (h.exp hs hs') (old_poly hc)) (.of_le hb he)

/-- Test only values (we can interpolate derivatives later). -/
def Vanishes {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (v : Hy (V n → E)) : Prop :=
  ∀ x : Hy (V n), Ev (x ≠ 0) → Remote (ell x) → Tiny ‖v x‖

/-- With this test, if `v` is old it also fades in the ordinary sense at +∞. -/
theorem Vanishes.fade {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {v : Hy (V n → E)} (h : Vanishes v) (hv : Std 2 v) :
    Ev (Tendsto v (comap rad atTop) (𝓝 0)) := by
  have std := hv.map (fun f (ε : ℝ) => 0 < ε → ∀ᶠ x in comap rad atTop, dist (f x) 0 < ε)
  apply Ev.mono (p := fun [_i : UIdx] => ∀ ε : ℝ,
      0 < ε → ∀ᶠ x in comap rad atTop, dist (v x) 0 < ε) _ (fun h => Metric.tendsto_nhds.mpr h)
  refine std.ev_forall.mpr fun ε hε => ev_imp.mpr fun hp => ?_
  let r : Hy ℝ := log Freq.N ^ 2 * 1
  have near : Ev (∀ x, Real.exp r ≤ rad x → ‖v x‖ < ε) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hp' := hx.mono fun h => (exp_pos _).trans_le h
    have hr : Remote (ell x) := (remote_sq zero_lt_one).mono <|
      (hx.and hp').mono fun h => (le_log_iff_exp_le h.2).mpr h.1
    have ht := h x (hp'.mono rad_pos_iff.mp) hr
    have hs : ‖v x‖ ≺[sharp] 1 :=
      fun hn => ht (hn.mono (sharp_le.trans subpow_le_poly))
    exact (Budget.infinitesimal_level_iff.mp hs ε hε hp).mono (lt_of_abs_lt)
  filter_upwards [near] with i h
  filter_upwards [tendsto_comap (eventually_ge_atTop (Real.exp r))] with x hx
  simpa only [dist_zero_right] using h x hx

/-! Interpolate derivatives after a cutoff within the remote region. -/

open Cone.Slow in
theorem Vanishes.cnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Hy (V 4 → E)} (h : Vanishes v) (hv : CReg v)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (hr : Remote (ell x)) (k : ℕ) :
    Tiny (cnorm k v x) := by
  let a : Hy ℝ := ell x - 2
  have ha : Remote a := hr.sub_const 2
  let j : Hy (V 4 → ℝ) := jump a
  have hj : CReg j := by
    apply CNice.of_cdGauge
    intro l
    obtain ⟨c, hc⟩ := jump_cd (n := 4) l
    exact ⟨c, .of_forall (hc _), old_poly (.const _)⟩
  have reg : CReg (j • v) := by
    simpa only [one_mul] using! hj.smul hv
  have tiny (y : Hy (V 4)) : Tiny ‖(j • v) y‖ := by
    by_cases hz : Ev (j y = 0)
    · exact Tiny.zero.of_eq (hz.mono fun e => by rw [Pi.smul_apply', e, zero_smul, norm_zero])
    have hey : Ev (a ≤ ell y) := (ev_not.mpr hz).mono fun h =>
      le_of_not_gt fun hn => h (jump_left hn.le)
    have hy : Ev (y ≠ 0) := by
      filter_upwards [hey, ha.huge.pos] with i he hp
      intro e
      simpa [e, ell] using hp.trans_le he
    exact ((h y hy (ha.mono hey)).mul_left (hj.val y)).of_eq
      (.of_forall (norm_smul _ _).symm)
  refine Tiny.of_eq (reg.cnorm_small tiny hx k) ?_
  filter_upwards [hx] with i hx
  apply cnorm_congr
  have he : ∀ᶠ y in 𝓝 x, a + 1 ≤ ell y :=
    (contDiffAt_ell (m := 0) hx).continuousAt.eventually (le_mem_nhds (by dsimp [a]; linarith))
  filter_upwards [he, eventually_ne_nhds hx] with y he hy
  have e : j y = 1 := jump_right hy he
  rw [Pi.smul_apply', e, one_smul]

open Render Stat.D

/-- The underlying facts on the actual core: right-hand proximity for the
seed, and first-jet domination for the (eventually canonical) block. Both
cores with zero stress throughout; we omit stress from proximity claims. -/
structure East (d s : Core) : Prop where
  seed : ∃ σ c : ℝ, 0 < σ ∧ 0 < c ∧
    (∀ x, x ≠ 0 → ‖d.g x - s.g x‖ ≤ c * Real.exp (-σ * ell x)) ∧
    (∀ y p, y ≠ 0 → |d.launch y p - s.launch y p| ≤ c * Real.exp (-σ * ell y))
  block : ∃ c r : ℝ, ∀ x, x ≠ 0 → r ≤ rad x →
    ‖d.block x - s.block x‖ ≤ c * cnorm 1 (d.g - s.g) x

structure Meets (d s : Hy Core) : Prop where
  g : Vanishes (d.g - s.g)
  block : Vanishes (d.block - s.block)
  launch (y p : Hy (V 3)) : Ev (y ≠ 0) → Remote (ell y) →
    Tiny (d.launch y p - s.launch y p)

theorem meets {d s : Hy Core} (h : Ev (East d s))
    (hd : Std 2 d) (hs : Std 2 s) (bd : Background d) (bs : Background s) :
    Meets d s := by
  obtain ⟨σ, hσ, h₁⟩ := (Std.ev_exists (k := 2) (by ustd [hd, hs])).mp (h.mono East.seed)
  obtain ⟨c, hc, h₂⟩ := (Std.ev_exists (k := 2) (by ustd [hd, hs, hσ])).mp h₁
  have hp := h₂.mono And.left
  have hg : Vanishes (d.g - s.g) := by
    intro x hx hr
    refine hr.small hσ hp hc (.of_forall (norm_nonneg _)) ?_
    filter_upwards [h₂, hx] with _ h hx using h.2.2.1 _ hx
  refine ⟨hg, ?_, ?_⟩
  · obtain ⟨a, ha, h₁⟩ := (Std.ev_exists (k := 2) (by ustd [hd, hs])).mp (h.mono East.block)
    obtain ⟨r, sr, h₂⟩ := (Std.ev_exists (k := 2) (by ustd [hd, hs, ha])).mp h₁
    intro x hx hr
    have reg : CReg (d.g - s.g) := (bd.g.sub bs.g).mono_budget (sharp_le.trans subpow_le_poly)
    have ht := (hg.cnorm reg hx hr 1).mul_left (old_poly ha)
    refine ht.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [h₂, hx, hr.huge r sr] with _ h hx hl
    exact h _ hx (hl.le.trans (log_le_self (rad_nonneg _)))
  · intro y p hy hr
    have ht := (hr.exp hσ hp).mul_left (old_poly hc)
    refine ht.of_bound (.of_abs_le ?_)
    filter_upwards [h₂, hy] with _ h hy using (h.2.2.2 _ _ hy).trans (le_abs_self _)

end Distance

/-!
## Choosing room for a quiet core

Classical construction of old backgrounds from the inner-cap and
station gas data. Apply the operations above. In particular we
must choose an aperture for an entire family of patches, while
respecting a depth demand that depends on the aperture.
-/

section Shore

open Render Real Damping Stat.D
open Cone.Center Cone.Carve

/-- Room for the wave settings and background patch. -/
structure Slip where
  B : ℝ
  H : ℝ
  fake : Seed
  K : Set (EAlg.Ten ℝ)
  S : Set Seed

def Slip.r (q : Slip) := Real.exp (-5 * q.H) / 2

/-- The auxiliary replay background. Its block is the *actual*
core block. Periodic patching comes later. -/
def Slip.shadow (q : Slip) (d : Core) : Core :=
  (q.fake, 0, d.block)

def SlicedRegion : Set (EAlg.Ten ℝ) := {a | Sliced (EAlg.mat a)}

/-- Compatible geometry on actual core, fake, and station.
We also have a library which includes the periodic patches.
Wave propagation will need a quiet strip long compared to
the aperture `q.B`; hence the depth requirement. -/
structure Room (n : ℕ) (y s : Seed) (q : Slip) : Prop where
  aperture : 10 ^ 6 ≤ q.B
  roomy : ∀ a ∈ q.K, Stat.Chart.Roomy q.B a
  pos : 0 < q.H
  deep : n * q.B ≤ q.H
  compact : IsCompact q.K
  sliced : q.K ⊆ SlicedRegion
  range : MapsTo y.1 X q.K
  library : Library n q.K q.fake s q.S
  haven : Haven n n y q.fake
  shoal : ∃ b R, Shoal b R y q.fake ∧
    ∀ x, rad x ≤ Real.exp (-q.H) → Cone.Carve.radius b x ≤ R / 4
  match_g (x) : -8 * q.H ≤ ell x → y.1 x = q.fake.1 x
  hole (u) : u ≠ 0 → ell u ≤ -q.H → q.fake.2 u = 0

/-! ### Choice of room and replay -/

theorem sliced_open : IsOpen SlicedRegion := by
  unfold SlicedRegion
  simpa only [Set.preimage_ofPred_eq, EAlg.isSymm_mat, true_implies] using
    isOpen_sliced.preimage EAlg.mat.continuous

variable {K : Set (EAlg.Ten ℝ)}

theorem aperture (W : ℝ) (K : Set (EAlg.Ten ℝ))
    (hc : IsCompact K) (hs : K ⊆ SlicedRegion) :
    ∃ B, 10 ^ 6 ≤ B ∧ W ≤ B ∧ ∀ a ∈ K, Stat.Chart.Roomy B a := by
  obtain ⟨B, hB, r⟩ := Stat.Chart.exists_roomy hc hs
  exact ⟨max W B, hB.trans (le_max_right ..), le_max_left ..,
    fun a ha => (r a ha).mono (le_max_right ..)⟩

theorem speed {B : ℝ} (hB : 10 ^ 6 ≤ B) (r : ∀ a ∈ K, Stat.Chart.Roomy B a)
    {g : Tensor} (hg : MapsTo g X K) : SpeedLimit B g := by
  have b : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 10 ^ 6).trans hB
  refine ⟨b, fun x p hx hp => ?_⟩
  have vel : rad (Bichar.vel (met g x) p) ≤ B / 100000 :=
    ((r _ (hg hx)).2 _ (by rw [dist_self]; positivity)).2 p
      (rad_pos_iff.mp (by rw [hp]; norm_num))
  suffices ∀ v : V 3, rad (tx 1 v) ≤ 1 + rad v from
    (this (Bichar.vel (met g x) p)).trans (by linarith only [vel, hB])
  intro v
  apply le_of_sq_le_sq _ (by linarith only [rad_nonneg v])
  rw [rad_sq, Bichar.dot_tx, sp_tx, tx_zero, ← rad_sq]
  linarith only [rad_nonneg v]

theorem far {b R : ℝ} (hb : 0 ≤ b) (hR : 0 < R) (t : ℝ) :
    ∃ H : ℝ, 0 < H ∧ t ≤ H ∧ Real.exp (-H) < R ∧
      ∀ x, rad x ≤ Real.exp (-H) → Cone.Carve.radius b x ≤ R / 4 := by
  have lim : Tendsto (fun H => (1 + b) * Real.exp (-H)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_atTop_nhds_zero.const_mul (1 + b)
  obtain ⟨H, hh, h, ht⟩ := ((lim.eventually (gt_mem_nhds (show 0 < R / 4 by positivity))).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop t))).exists
  rw [add_mul, one_mul] at hh
  refine ⟨H, h, ht, by linarith [mul_nonneg hb (exp_pos (-H)).le], fun x hx => ?_⟩
  have hy : |x 0| ≤ Real.exp (-H) :=
    (norm_le_pi_norm x 0).trans ((norm_le_rad _).trans hx)
  exact (add_le_add hx (mul_le_mul_of_nonneg_left hy hb)).trans hh.le

variable {n : ℕ} {y s : Seed} {gL : Tensor}

theorem mem_metric (h : (seedC (gasMode 2) n).mem y) :
    (cdGauge n).mem y.1 :=
  h.imp fun _ h => h.1

theorem cont_metric (h : (seedC (gasMode 2) n).mem y) :
    ContinuousOn y.1 {0}ᶜ := by
  obtain ⟨_, (h : CdBall _ _ _)⟩ := mem_metric h
  exact fun _ hx => (h.isCd.contDiffAt hx).continuousAt.continuousWithinAt

theorem src (h : (seedC (gasMode 2) n).mem y) :
    (Gas.srcG 1 n).mem y :=
  h.imp fun _ h => ⟨h.1, h.2.2⟩

theorem replace_metric (h : (seedC (gasMode 2) n).mem y)
    {g : Tensor} (hg : (cdGauge n).mem g) :
    (seedC (gasMode 2) n).mem (g, y.2) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hg
  exact ⟨max a b, CdBall.mono hb (le_max_right ..), ha.2.1,
    Gas.phaseGauge_valid.mono ha.2.2 (le_max_left ..)⟩

theorem right (h : Stage n y s gL) : OnRight y.1 s.1 := by
  obtain ⟨σ, C, hσ, _, bound, _⟩ := h.right
  have lim : Tendsto (fun t => C * Real.exp (-σ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id, neg_mul, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσ)).const_mul C
  intro ε hε
  obtain ⟨t, ht⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds hε))
  exact ⟨t, fun x hx h => by rw [dist_eq_norm]; exact (bound x hx).trans (ht _ h)⟩

/-- Pick the aperture in response to the required compact range;
achieving roominess for all metrics valued in the range. -/
theorem shore [TransferAPI]
    (hn : 20 ≤ n) (stage : Stage n y s gL)
    (gen : Gentle n s.1) (mem : (seedC (gasMode 2) n).mem s)
    (css : IsCSS s) (W : ℝ) :
    ∃ q, Room n y s q ∧ W ≤ q.B := by
  -- Common compact range, then aperture (independent of how far left we fold).
  obtain ⟨R, hR, hleft, quiet⟩ := stage.left
  obtain ⟨v, hv⟩ := stage.flat.2
  have flat (x) (hx : x ≠ 0) (hl : ell x ≤ log R) : y.1 x = v :=
    (hleft _ ((log_le_log_iff (rad_pos_iff.mpr hx) hR).mp hl)).trans (hv _ hx)
  have echo := css.loops 1
  have hr := right stage
  obtain ⟨K, hK, hsub, Y, Z⟩ := hr.ranges echo.fst.echo sliced_open
    (cont_metric stage.mem) (cont_metric mem)
    (fun _ hx => stage.base.good _ hx) (fun _ hx => gen.base.good _ hx) flat
  obtain ⟨ε, hε, hsub'⟩ := hK.exists_cthickening_subset_open sliced_open hsub
  obtain ⟨B, hB, hok, r⟩ := aperture W _ hK.cthickening hsub'

  -- Depth; both geometric demands (Shoal) and wave demands (much deeper than B).
  have hb : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 10 ^ 6).trans hB
  have rK (a) (ha : a ∈ K) : Stat.Chart.Roomy B a :=
    r _ (Metric.self_subset_cthickening _ ha)
  obtain ⟨H, hH, deep, hsmall, far⟩ := far hb hR (n * B)
  let f : Seed := (replay (-9 * H) y.1, y.2)
  have F : MapsTo f.1 {0}ᶜ K := fun _ hx => Y (foldAt_ne _ hx)
  have eq (x) (hl : -8 * H ≤ ell x) : y.1 x = f.1 x :=
    (replay_eq _ (by linarith)).symm
  have shoal : Shoal B R y f := by
    refine ⟨speed hB rK Y, speed hB rK F, hR, ⟨v, ?_⟩, fun u hu => quiet _ hu.le, ?_⟩
    · intro x hx h
      rw [hleft _ ((le_add_of_nonneg_right (mul_nonneg hb (abs_nonneg _))).trans h.le), hv _ hx]
    · intro x h
      have hr : Real.exp (-H) < rad x :=
        lt_of_not_ge fun he => by linarith only [far x he, h, hR]
      exact eq x (le_trans (by linarith : -8 * H ≤ -H)
        ((le_log_iff_exp_le ((exp_pos _).trans hr)).mpr hr.le))

  -- Make the whole periodic library.
  have both : Both f.1 s.1 :=
    hr.both (fun _ hp => congrFun (css.fst _ hp)) _
  have fm : (seedC (gasMode 2) n).mem f :=
    replace_metric stage.mem (replay_mem (mem_metric stage.mem)
      (lt_trans (by linarith : -9 * H < -H) ((lt_log_iff_exp_lt hR).mpr hsmall)) flat)
  obtain ⟨S, lib⟩ := both.library (by omega) (replay_base _ stage.base)
    gen fm mem echo.fst.echo echo.snd.echo F Z hε
  have haven : Haven n n y f := ⟨hn, hn, stage.base, src stage.mem,
    lib.models _ (.of_forall lib.fake), src fm, rfl, .inr ⟨_, _, shoal⟩⟩

  refine ⟨⟨B, H, f, _, S⟩, ⟨hB, r, hH, deep, hK.cthickening, hsub',
    Y.mono_right (Metric.self_subset_cthickening _), lib, haven, ⟨_, _, shoal, far⟩, eq, ?_⟩, hok⟩
  intro u hu hl
  exact quiet _ (((log_le_iff_le_exp (rad_pos_iff.mpr hu)).mp hl).trans hsmall.le)

/-! ### Right asymptotics, including block -/

theorem safe (hc : IsCompact K) (hk : K ⊆ SlicedRegion) :
    ∃ N, ∀ a ∈ K, 1 ≤ N * |(EAlg.mat a).det| := by
  have pos (a) (ha : a ∈ K) : 0 < |(EAlg.mat a).det| :=
    abs_pos.mpr (show Sliced _ from hk ha).det_ne
  have cont : ContinuousOn (fun a => 1 / |(EAlg.mat a).det|) K :=
    continuousOn_const.div EAlg.mat.continuous.matrix_det.abs.continuousOn
      (fun a h => (pos a h).ne')
  obtain ⟨N, hN⟩ := hc.bddAbove_image cont
  exact ⟨N, fun a ha => (div_le_iff₀ (pos a ha)).mp (hN ⟨a, ha, rfl⟩)⟩

theorem Room.east {n : ℕ} {q : Slip} {d s : Core} {gL : Tensor}
    (h : Room n d.1 s.1 q) (stage : Stage n d.1 s.1 gL)
    (tail : ∃ r : ℝ, ∀ x, r ≤ rad x → d.block x = canonical d.g x)
    (canon : s.block = canonical s.g) : East d s := by
  refine ⟨stage.right, ?_⟩
  obtain ⟨N, hN⟩ := safe h.compact h.sliced
  obtain ⟨a, (hd : CdBall _ _ _)⟩ := mem_metric stage.mem
  obtain ⟨b, hb⟩ := h.library.gauge
  have hs : CdBall n s.g b := (hb _ h.library.station).1
  obtain ⟨r, hr⟩ := tail
  obtain ⟨C, _, lip⟩ := (canonical_controls 0).lip (max a b) N
  refine ⟨C, r, ?_⟩
  intro x hx he
  rw [hr x he, canon]
  have hn : 1 ≤ n := le_trans (by decide) h.haven.high
  let p := Gravity.Source.metric 1
  have d₁ : (p.loc x) d.g (max a b) := p.drop hx ((hd.lower hn).mono (le_max_left ..))
  have s₁ : (p.loc x) s.g (max a b) := p.drop hx ((hs.lower hn).mono (le_max_right ..))
  have ht := lip hx d₁ (hN _ (h.range hx))
    s₁ (hN _ (h.library.range _ h.library.station hx)) ⟨d₁.1.sub s₁.1, le_rfl⟩
  simpa only [cnorm_zero, Pi.sub_apply, zero_add] using ht.2

end Shore

section Layout

open Render Real Damping Ultra Stat Stat.D
open Cone.Carve

/-! ### Use in the wave limit

We will take the Slip and cores to be old. Now let the frequency be
given and the echo period in a polylog band. Here we work out
basic consequences on regions used to splice the waves. The fake and
patched backgrounds have uniform bounds from the library.
-/

theorem Library.reef {n j : ℕ} {K : Set (EAlg.Ten ℝ)} {f s : Seed} {S : Set Seed}
    (h : Library n K f s S) (hj : j + 8 ≤ n) : Reef j S := by
  intro d hd
  refine Gas.Gate.of_higher (.inl rfl) (h.models d hd) ?_ hj hj
  obtain ⟨C, hC⟩ := h.gauge
  refine ⟨C, hd.mono (fun hd => ⟨(hC _ hd).1, (hC _ hd).2.2⟩), .const _⟩

theorem step_wide (P : Hy ℕ) : ↑P ≲ step P := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨100 / log 2, by positivity, ?_⟩
  apply Ev.of_forall
  intro i
  change |(P : ℝ)| ≤ _ * |step P|
  rw [step, shift, Int.cast_natCast]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  apply le_of_eq
  field_simp

variable [Freq]

/-- An old slip and backgrounds, at the pitch for the station readout.
Here only fields, not chart settings. -/
structure Ribbon (n : Hy ℕ) (d s : Hy Core) (q : Hy Slip) (P : Hy ℕ) : Prop where
  huge : Huge 0 ↑n
  sn : Std 2 n
  sd : Std 2 d
  ss : Std 2 s
  sq : Std 2 q
  room : Ev (Room n d.1 s.1 q)
  east : Ev (East d s)
  bd : Background d
  bs : Background s
  clear : Ev (d.stress = 0 ∧ s.stress = 0)
  loops : Ev (Loops 1 s)
  size : Ev (log Freq.N ^ 2 ≤ P)

/-- The periodic proxy, patching the fake core and the station. -/
def Slip.proxy (q : Slip) (p : ℕ) (d s : Core) : Core :=
  issue p (q.shadow d) s

namespace Ribbon

variable {n P : Hy ℕ} {d s : Hy Core} {q : Hy Slip} (h : Ribbon n d s q P)
include h

theorem deep {B : Hy ℝ} (e : Ev (B = q.B)) : B ≺₀ q.H := by
  intro c hc
  filter_upwards [h.room, e, h.huge (1 / c) (.const _)] with i r e hn
  have hB : 0 < B := e ▸ lt_of_lt_of_le (by norm_num) r.aperture
  change |B| ≤ _ * |q.H|
  rw [abs_of_pos hB, abs_of_pos r.pos]
  calc
    B ≤ ((n : ℝ) * c) * B := le_mul_of_one_le_left hB.le ((div_lt_iff₀ hc).mp hn).le
    _ = c * ((n : ℝ) * B) := by ring
    _ ≤ c * q.H := mul_le_mul_of_nonneg_left (e.symm ▸ r.deep) hc.le

theorem reef (j : ℕ) : Ev (Reef j q.S) := by
  filter_upwards [h.room, h.huge ↑(j + 8) (.const _)] with _ r hj
  exact r.library.reef (Nat.cast_le.mp hj.le)

variable [Later]

theorem remote : Remote (step P / 2) := remote_step h.size

theorem late (p : Hy ℕ) (sp : Std 2 p) : Ev (p ≤ P) := by
  filter_upwards [h.size, Later.huge.log.one_lt,
    Later.huge.log _ (sp.map Nat.cast)] with _ hr hl hp
  exact Nat.cast_le.mp (hp.le.trans ((le_self_pow₀ hl.le (by decide : 2 ≠ 0)).trans hr))

theorem long : Ev (Long P) := by
  obtain ⟨p, hp⟩ := eventually_atTop.mp eventually_long
  exact (h.late p (.const _)).mono fun h => hp _ h

theorem member : Ev ((q.proxy P d s).1 ∈ q.S) := by
  have ex : Ev (∃ m, ∀ p : ℕ, m ≤ p → ream p q.fake s.1 ∈ q.S) :=
    h.room.mono fun r => eventually_atTop.mp r.library.patched
  obtain ⟨m, sm, hm⟩ := (Std.ev_exists (k := 2) (by ustd [h.sq, h.ss])).mp ex
  filter_upwards [hm, h.late m sm] with _ hm h using hm _ h

theorem proxy_loops : Ev (Loops P (q.proxy P d s)) := by
  filter_upwards [h.long, h.loops] with _ hp hs using issue_loops hp hs

theorem proxy_background {d' : Hy Core} (e : Ev (d' = q.proxy P d s)) :
    Background d' := by
  refine background (h.room.mono Room.library)
    (h.room.mono fun r => ⟨r.compact, r.sliced⟩)
    (h.sq.map _) (h.sq.map _) h.sn h.huge ?_ ?_
    ((prepared h.bd).patch (prepared h.bs) (h.sd.map _) (h.ss.map _)
      (h.loops.mono fun hs => hs.snd.snd.echo) h.long ?_)
  · filter_upwards [e, h.member] with _ e hm; rwa [e]
  · filter_upwards [e] with _ e; rw [e]; rfl
  · filter_upwards [e] with _ e; rw [e]; rfl

theorem meet : Meets d s := meets h.east h.sd h.ss h.bd h.bs

theorem shadow_meet : Meets (q.shadow d) s where
  g x hx hr := by
    refine (h.meet.g x hx hr).of_eq ?_
    filter_upwards [h.room, hr.huge _ (h.sq.map (fun q => -8 * q.H))] with _ r he
    rw [Pi.sub_apply, show d.g x = q.fake.1 x from r.match_g _ he.le]
    rfl
  block := h.meet.block
  launch y p hy hr := by
    refine (h.meet.launch y p hy hr).of_eq ?_
    filter_upwards [h.room] with _ r
    rw [show d.launch = q.fake.2 from r.haven.trace]
    rfl

theorem hole : Ev (∀ y, y ≠ 0 → ell y ∈ Icc (-step P) (-q.H) →
    (q.proxy P d s).launch y = 0) := by
  filter_upwards [h.room, h.long, h.loops] with _ r hp hs y hy hb
  exact (bandage_middle hp hs.fst.snd.echo hy
    ⟨hb.1, by linarith [hb.2, r.pos, hp.2]⟩).trans (r.hole y hy hb.2)

end Ribbon

/-! On the camera strip, from −1 to +12 steps, the difference
between a field and the patched field is negligible if the field
meets the station field remotely. Allow also a real-valued reading,
such as evaluation at a momentum. -/

variable {P : Hy ℕ} {m : ℕ} {x : Hy (V m)}

theorem tiny_bandage {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f s : Hy (V m → E)} {r : Hy (E → ℝ)}
    (scale : Ev (∀ a : ℝ, 0 ≤ a → ∀ z, r (a • z) = a * r z))
    (hp : Ev (Long P)) (hr : Remote (step P / 2)) (hs : Ev (Echo 1 s))
    (hx : Ev (x ≠ 0)) (hb : Ev (ell x ∈ Icc (-step P) (12 * step P)))
    (tiny : Remote (ell x) → Tiny (r (f x - s x))) :
    Tiny (r (f x - bandage P f s x)) := by
  by_cases h : Ev (ell x ≤ step P / 2)
  · refine Tiny.zero.of_eq ?_
    filter_upwards [hp, hs, hx, hb, h, scale] with _ hp hs hx hb h scale
    rw [bandage_middle hp hs hx ⟨hb.1, h⟩, sub_self]
    simpa using (scale _ le_rfl 0).symm
  replace h := tiny (hr.mono ((ev_not.mpr h).mono (fun hn => (not_le.mp hn).le)))
  refine h.of_bound (.of_abs_le ?_)
  filter_upwards [hp, hs, hx, hb, scale] with _ hp hs hx hb scale
  obtain ⟨a, ha, e⟩ := bandage_sub (f := f) hp hs hx
    (abs_le.mpr ⟨by linarith [hb.1, hp.2], by linarith [hb.2, hp.2]⟩)
  rw [e, scale _ ha.1, abs_mul, abs_of_nonneg ha.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ha.2

theorem tiny_bandage_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f s : Hy (V m → E)}
    (hp : Ev (Long P)) (hr : Remote (step P / 2)) (hs : Ev (Echo 1 s))
    (h : Vanishes (f - s))
    (hx : Ev (x ≠ 0)) (hb : Ev (ell x ∈ Icc (-step P) (12 * step P))) :
    Tiny ‖f x - bandage P f s x‖ := by
  refine tiny_bandage (r := norm) ?_ hp hr hs hx hb (h x hx)
  exact .of_forall (fun a ha z => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha])

theorem tiny_bandage_launch {f s : Hy Core} {y : Hy (V 3)} (p : Hy (V 3))
    (hp : Ev (Long P)) (hr : Remote (step P / 2)) (hs : Ev (Loops 1 s))
    (h : Meets f s) (hy : Ev (y ≠ 0)) (hb : Ev (ell y ∈ Icc (-step P) (12 * step P))) :
    Tiny (f.launch y p - bandage P f.launch s.launch y p) :=
  tiny_bandage (r := fun z => z p) (.of_forall (fun _ _ _ => rfl)) hp hr
    (hs.mono fun h => h.fst.snd.echo) hy hb (h.launch y p hy)

end Layout

/-! ## Station law -/

open Ultra Render Damping Stat Stat.D Studio
open PRS.Cone Cone.Center Cone.Carve Cone.Shell Cone.Shell.Camera

/-! ### Running the wave recipe at the proxy

The period is not old. But the Reef and mildness constants come
from the old library. For propagation speed, use roominess on the
old compact range, which we can ensure by choice of aperture.
-/

theorem mild [GasAPI] {k : ℕ} {K : Set (EAlg.Ten ℝ)}
    {f s : Seed} {S : Set Seed} (h : Library k K f s S) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ ∀ y ∈ S, Chart.Mild k p.1 p.2 y.1 := by
  let G := {g | ∃ f, (g, f) ∈ S}
  have model (g : Hy Tensor) (hg : Ev (g ∈ G)) : Modeled (Gentle k) g := by
    change Ev (∃ f, (g, f) ∈ S) at hg
    obtain ⟨f, hg⟩ := ev_exists.mp hg
    exact h.models _ hg
  obtain ⟨δ, hδ, C, _, hm⟩ := Chart.mild_uniform_of_modeled model
  exact ⟨(δ, C), hδ, fun y hy => ev_const.mp hm _ ⟨_, hy⟩⟩

theorem weather [Gas.StabilityAPI]
    {d : Hy Core} {S : Hy (Set Seed)} (hs : Std 2 S)
    (hm : Ev (d.1 ∈ S)) (reef : ∀ j, Ev (Reef j S)) :
    Weather d := by
  -- As in Weather.of_harbor.
  intro j
  have hu : Ev (∃ p : ℝ × ℝ, 0 < p.1 ∧ Gas.Uniform 1 j (Gas.tube 1 (j + 8) S p.1) p.2) := by
    filter_upwards [reef j] with _ h
    obtain ⟨δ, hδ, C, hC⟩ := h.uniform
    exact ⟨(δ, C), hδ, hC⟩
  obtain ⟨p, hp, hu⟩ := (Std.ev_exists (k := 2) (by ustd [hs])).mp hu
  exact ⟨S, p, hp, hm.and hu⟩

section
variable [Freq] [Later] [GasAPI] [Gas.StabilityAPI]
  {n P : Hy ℕ} {d s : Hy Core} {q : Hy Slip} {c : Hy Chart}

theorem Ribbon.proxy_guard (h : Ribbon n d s q P)
    (aper : Ev (c.B = q.B))
    (level : Ev (c.m ≤ n)) (station : Guard {s} c P) :
    Guard {q.proxy P d s} c P := by
  refine ⟨⟨station.reg.size, ?_, fun _ => h.proxy_background⟩, station.valid, ?_⟩
  · intro _ e
    filter_upwards [e, h.proxy_loops] with _ e hl
    rwa [mem_singleton_iff.mp e]
  intro p e
  change Ev (p = q.proxy P d s) at e
  have hm : Ev (p.1 ∈ q.S) := by
    filter_upwards [e, h.member] with _ e hm
    rwa [e]

  refine ⟨h.proxy_background e, weather (h.sq.map _) hm h.reef, station.valid, ?_, ?_⟩
  · filter_upwards [hm, h.room, aper] with _ hm r aper x hx
    rw [aper]
    exact r.roomy _ (r.library.range _ hm hx)
  · obtain ⟨b, hb, m⟩ := (h.sn.map₂ h.sq fun n q (p : ℝ × ℝ) =>
      0 < p.1 ∧ ∀ y ∈ q.S, Chart.Mild n p.1 p.2 y.1).ev_exists.mp
        (h.room.mono fun r => mild r.library)
    refine ⟨n, _, _, hb.map Prod.fst, hb.map Prod.snd, ?_⟩
    filter_upwards [m, level, hm] with _ m l hm
    exact ⟨m.1, l, m.2 _ hm⟩

theorem Ribbon.layout (h : Ribbon n d s q P)
    (aper : Ev (c.B = q.B))
    (level : Ev (c.m ≤ n)) (station : Guard {s} c P) :
    Layout d (q.shadow d) (q.proxy P d s) s c P (step P) q.H where
  proxy := h.proxy_guard aper level station
  station := station
  pos := (h.room.mono Room.pos).and (h.long.mono fun hp => step_pos hp.1)
  old := h.sq.map _
  deep := h.deep aper
  wide := step_wide P
  reef := by
    refine ⟨_, h.sq.map _, ?_, h.reef⟩
    filter_upwards [h.room, h.member] with _ r m using ⟨r.library.fake, m, r.library.station⟩
  haven := h.room.mono fun r => r.haven.lower le_rfl le_rfl r.haven.high r.haven.high
  shoal := h.room.mono Room.shoal
  outside := by
    filter_upwards [h.room, h.clear] with _ r clear
    refine ⟨fun _ _ => r.match_g _, fun _ _ _ => congrFun r.haven.trace _, ?_, ?_⟩
    · intros; rfl
    · intros; exact congrFun clear.1 _
  near := {
    g := fun _ => tiny_bandage_norm h.long h.remote (h.loops.mono fun l => l.fst.fst.echo)
      h.shadow_meet.g
    launch := fun _ p => tiny_bandage_launch p h.long h.remote h.loops h.shadow_meet
    block := fun _ => tiny_bandage_norm h.long h.remote (h.loops.mono fun l => l.snd.snd.echo)
      h.shadow_meet.block
    stress := by
      intro x _ _
      refine Tiny.zero.of_eq (.of_forall ?_)
      exact (norm_eq_zero.mpr (sub_self _)).symm
  }
  far := by
    have r (t : Hy ℝ) (ht : Ev (t ∈ Ici (step P))) : Remote t := by
      apply h.remote.mono
      filter_upwards [h.long, ht] with _ hp ht using
        (half_le_self (step_pos hp.1).le).trans ht
    refine ⟨fun x hx he => h.shadow_meet.g x hx (r _ he),
      fun y p hy he => h.shadow_meet.launch y p hy (r _ he),
      fun x hx he => h.shadow_meet.block x hx (r _ he), ?_⟩
    intro x _ _
    refine Tiny.zero.of_eq ?_
    filter_upwards [h.clear] with _ clear
    rw [clear.2]
    exact (norm_eq_zero.mpr (sub_self _)).symm
  seam := by
    filter_upwards [h.long, h.loops, h.clear] with _ hp hs clear
    exact ⟨fun _ => bandage_right hp hs.fst.fst.echo,
      fun _ => bandage_right hp hs.fst.snd.echo,
      fun _ => bandage_right hp hs.snd.snd.echo,
      fun _ _ _ => congrFun clear.2.symm _⟩
  hole := h.hole

end

/-! ### Tests at arrival -/

theorem print_mem [Freq] {t : Tune} {l P : Hy ℕ} {s : Hy Core}
    {X : Hy (Y → Tensor)} {y : Hy Y}
    (ht : t.Good) (bg : Background s) (hy : Ev (Imprint Freq.N t l s P X y))
    (hx : Ev ((cdGauge (t.k + 20)).mem (X y))) :
    Ev ((cdGauge 50).mem (readPrint s X y)) := by
  filter_upwards [Freq.huge.pos, (bg.g.cdGauge 50).mem, hy, hx] with _ pos hm hy hx
  have hw := yG_ball.mp hy.2.2
  have mid : 50 ≤ midLevel t.k := by unfold midLevel; omega
  rw [readPrint, pert, Y.u_apply]
  refine (cdGauge_valid _).add_mem hm ((cdGauge_valid _).add_mem
    ((cdGauge_valid _).add_mem ⟨_, (scC_ball pos).mp hw.1.1 _ mid⟩
      ⟨_, (scC_ball pos).mp hw.2.1.1 _ mid⟩) ?_)
  exact hx.imp fun _ h => CdBall.lower h (by have := ht.k; omega)

theorem small [Freq] [Later] {ε : Hy ℝ} {h : Hy Tensor}
    (old : Std 2 ε) (pos : Ev (0 < ε))
    (zero : h ≲g[subpow, cdGauge 0] Freq.N⁻¹)
    (one : h ≲g[subpow, cdGauge 1] 1) :
    Ev (∃ δ m, cdGauge 0 h δ ∧ cdGauge 1 h m ∧ δ ≤ ε ∧ δ * m ≤ ε) := by
  have tiny (x : Hy ℝ) (h : x ≺[sharp] 1) : Ev (x ≤ ε) :=
    (Budget.infinitesimal_level_iff.mp h _ old pos).mono fun h =>
      (le_abs_self _).trans h.le
  obtain ⟨δ, u, a⟩ := zero
  obtain ⟨m, v, b⟩ := one
  filter_upwards [u, v, tiny δ (by fgrow [a, sharp_le, Freq.large]),
    tiny (δ * m) (by fgrow [a, b, sharp_le, Freq.large])]
    with _ u v d dm using ⟨_, _, u, v, d, dm⟩

theorem loops_one {n : ℕ} {y : Seed}
    (h : MacroSeed n y) : Loops 1 (stationed y) := by
  rw [stationed, h.reg.exact]
  refine (h.css.prod (IsCSS.zero.prod ?_)).loops 1
  intro a ha
  rw [← canonical_dilate ha, h.css.fst a ha]

/-! ### Choice at ordinary scales

Get room, auxiliary background, and aperture. Use this geometry to
set gear for solving vacuum. Freeze all this in a state.
-/

structure Plan where
  q : Slip
  d : Core
  Ω : Weight
  op : Op
  ε : ℝ

structure Ready (k height n l budget : ℕ) (s : Core) (a : Plan) : Prop where
  level : l ≤ n
  room : Room n a.d.1 s.1 a.q
  east : East a.d s
  clear : s.stress = 0
  loops : Loops 1 s
  gear : Gear l budget k height a.d.1 a.q.r a.d a.Ω a.op a.ε

theorem plan [TransferAPI] [GearAPI] (k : ℕ) :
    ∃ (cost : ℕ → ℕ) (height : ℕ),
      ∀ {W : ℝ} {s : Seed} {n l budget : ℕ},
      coreLevel ≤ l → cost l ≤ n → MacroSeed n s → Berth n s →
        ∃ a, Ready k height n l budget (stationed s) a ∧ W ≤ a.q.B := by
  obtain ⟨cost, height, gear⟩ := GearAPI.gear k
  refine ⟨fun l => max (max 20 l) (cost l), height, ?_⟩
  rintro W s n l budget hl hn good ⟨dense, y, gL, h⟩
  rw [max_le_iff, max_le_iff] at hn
  obtain ⟨q, room, w⟩ := shore hn.1.1 h good.gentle good.mem good.css W
  obtain ⟨b, R, shoal, rad⟩ := room.shoal
  have small : 2 * q.r ≤ Real.exp (-q.H) := by
    calc
      2 * q.r = Real.exp (-5 * q.H) := by unfold Slip.r; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [room.pos])
  obtain ⟨d, Ω, op, ε, g⟩ := gear budget hn.2 hl good.css good.gentle good.mem good.reg.exact
    dense h room.haven shoal (r := q.r) (by unfold Slip.r; positivity)
    fun x hx => (rad x (hx.trans small)).trans (by linarith [shoal.pos])
  have e := g.seed
  subst y
  have east := Room.east (d := d) (s := stationed s) room h g.canon rfl
  exact ⟨⟨q, d, Ω, op, ε⟩, ⟨hn.1.2, room, east, good.reg.exact, loops_one good, g⟩, w⟩

/-! ### Wave and solve

At high odds one has the surface wave with the required literal
matching property. For each imprint meeting the tests, use it to
solve the vacuum system with asymptotics of the station field.
-/

def Verdict (ν : ℝ) (t : Tune) (l k budget : ℕ) (s : Core)
    (P : ℕ) (X : Y → Tensor) :=
  ∀ z, Imprint ν t l s P X z → (cdGauge (t.k + 20)).mem (X z) →
    (∃ p, 0 < p ∧ Echo p (readPrint s X z) ∧ Damped coreLevel (readPrint s X z)) →
      Dock budget k (readPrint s X z)

variable [Tape] [GasAPI] [Gas.StabilityAPI] [ClipAPI] [PhotoAPI] [HatchAPI]

theorem close [Freq] [Later] {k height : ℕ} {n l budget P : Hy ℕ}
    {s : Hy Core} {a : Hy Plan} {t : Tune} {c : Hy Chart}
    (old : Std 1 a) (ready : Ev (Ready k height n l budget s a))
    (cal : Calendar.Good (Calendar.one l a.d)) (r : Ribbon n a.d s a.q P)
    (ht : t.Good) (ag : t.ag = Tape.ag) (δ : t.δ = Tape.δ) (high : height ≤ t.k - 100)
    (aper : Ev (c.B = a.q.B)) (level : Ev (c.m ≤ n)) (guard : Guard {s} c P) :
    ∀ᶠ ω in odds, Ev (Verdict Freq.N t l k budget s P (poster Freq.N t c s P (@ω _))) := by
  have old₂ : Std 2 a := old.mono (by decide)
  obtain ⟨p, pipe, prop, quiet⟩ := ClipAPI.clip cal ht (old₂.map Plan.op)
    (ready.mono fun i => i.gear.outlet)
  have fade := (r.meet.g.fade (r.sd.map₂ r.ss (fun d s => d.g - s.g))).and
    (r.meet.block.fade (r.sd.map₂ r.ss (fun d s => d.block - s.block)))
  have layout := r.layout aper level guard
  filter_upwards [PhotoAPI.shoot layout cal ht ag δ] with ω h
  let XS : Hy (Y → Tensor) := poster Freq.N t c s P ω
  change Ev (Verdict Freq.N t l k budget s P XS)
  obtain ⟨X, wave, seam⟩ := h
  unfold Verdict
  refine ev_forall.mpr fun z => ev_imp.mpr fun imprint => ev_imp.mpr fun mem => ?_

  obtain ⟨u, v, zero, one, done⟩ := HatchAPI.hatch cal ht
    (ready.mono fun i => i.gear.hatch) (old.map Plan.Ω)
    (ready.mono fun i => i.gear.local_gas) prop quiet wave
    r.bs (ready.mono Ready.clear) fade imprint
    (mem.mono fun m => m.imp fun _ h => CdBall.lower h (by omega))
    (seam.mono fun e y => e y _)
  have tiny := small (old₂.map Plan.ε) (ready.mono fun i => i.gear.pos) zero one
  filter_upwards [ready, tiny, done, print_mem ht r.bs imprint mem]
    with _ i tiny done print
  obtain ⟨_, _, a, b, c, d⟩ := tiny
  exact i.gear.arrive high done.1 a b c d done.2 print

public theorem provider [TransferAPI] [GearAPI] : API where
  dock k := by
    obtain ⟨cost, height, plan⟩ := plan k
    refine ⟨cost, height + 100, ?_⟩
    intro W y n l budget sW sy sn sl sb huge hc hy hb
    let s : Hy Core := stationed y
    have ss : Std 1 s := sy.map _
    have ex : Ev (∃ a, Ready k height n l budget s a ∧ W ≤ a.q.B) := by
      filter_upwards [huge ↑coreLevel (.const _), hc, hy, hb] with _ hl c g b
      exact plan (Nat.cast_le.mp hl.le) c g b
    obtain ⟨a, old, ex⟩ := (Std.ev_exists (k := 1)
      (by ustd [ss, sn, sl, sb, sW])).mp ex
    obtain ⟨ready, w⟩ := ev_and.mp ex
    refine ⟨_, old.map (fun a => a.q.B), w, ready.mono (fun i => i.room.aperture), ?_⟩
    intro _ _ t c P ht ag δ high aper level guard
    have sd := old.map Plan.d
    have cal : Calendar.Good (Calendar.one l a.d) :=
      ⟨sl.map₂ sd Calendar.one, huge, .inr (ready.mono fun i =>
        ⟨rfl, rfl, _, rfl, i.gear.solo⟩)⟩
    have inc : Ev ((l : ℝ) ≤ n) := ready.mono fun i => Nat.cast_le.mpr i.level
    have ge : 1 ≤ 2 := by decide
    have r : Ribbon n a.d s a.q P := {
      huge := huge.mono inc
      sn := sn.mono ge
      sd := sd.mono ge
      ss := ss.mono ge
      sq := (old.map Plan.q).mono ge
      room := ready.mono Ready.room
      east := ready.mono Ready.east
      bd := cal.bg (.of_forall (mem_singleton _))
      bs := guard.reg.background (.of_forall (mem_singleton _))
      clear := ready.mono fun i => ⟨i.gear.stress, i.clear⟩
      loops := ready.mono Ready.loops
      size := guard.reg.size.mono And.left
    }
    apply close old ready cal r ht ag δ (by omega) aper _ guard
    filter_upwards [level, inc] with _ h e using h.trans e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Vacuum.Docket.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Docket
