module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad

/-!
# A player for reading and comparing low echoes

Cf. Cg2.2, Cl. Construct the low playback, using actual station
solutions and taking account of the rolling scale gauge. We assume
an interface for reading off the indirect words at a slice (`Screen`).
Here we reduce the estimates and compatibility requirements to the
corresponding estimates on station responses; in particular we give
rules for changing spatial mask. We also explain the reduction of
the pure echo analysis to a Ward identity on single tones.

## Force mask

Break the external force up by cycles for input to the solver. It
is also useful to handle any finite sum of these pieces as a single
input, particularly when playing back a whole window of excitation.

We use spatial masking by clipping, extending to the auxiliary torus.
This keeps the bounds throughout the auxiliary domain and in all the
required derivatives, at the expense of an extra (arbitrarily small)
shrinkage of the chamber of exact agreement. To use the same segmentation
for the whole chamber, we consider a family of masks and exploit their
compatibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

section
open scoped Ultra.UPar

open Ultra Param Cal PDE Filter Set
open scoped ContDiff Topology

structure Mask where
  core : ℝ
  rim : ℝ
deriving Inhabited

namespace Mask

def full : Mask := ⟨Rcpu, 0.133⟩

structure Good (m : Mask) : Prop where
  wide : 0.132 < m.core
  cap : m.core ≤ Rcpu
  core_lt : m.core < m.rim
  rim_lt : m.rim < 1/2

lemma good_full : full.Good := by constructor <;> norm_num [full, Rcpu]

variable {m : Mask}

lemma Good.core_nonneg (h : m.Good) : 0 ≤ m.core := (by norm_num : (0:ℝ) ≤ 0.132).trans h.wide.le

def clip (m : Mask) (x : V 4) : V 4 := tx (x 0) (clipRad m.core m.rim (sp x))
@[simp] lemma clip_time (m : Mask) (x : V 4) : m.clip x 0 = x 0 := by simp [clip]

lemma Good.clip_eq (h : m.Good) {x : V 4} (hx : rad (sp x) ≤ m.core) : m.clip x = x := by
  rw [clip, clipRad_eq h.core_nonneg h.core_lt h.rim_lt hx]
  simp

lemma Good.clip_rad (h : m.Good) (x : V 4) : rad (sp (m.clip x)) < m.rim := by
  rw [clip, sp_tx]
  exact clipRad_lt h.core_nonneg h.core_lt _

lemma Good.smooth (h : m.Good) : ContDiff ℝ ∞ m.clip :=
  (txCLE 3).contDiff.comp <| (contDiff_apply ℝ ℝ 0).prodMk
    ((contDiff_clipRad h.core_nonneg h.core_lt h.rim_lt).comp (txCLE 3).symm.contDiff.snd)

lemma clip_lattice (m : Mask) (x : V 4) (n : Fin 3 → ℤ) :
    m.clip (x + latt4 n) = m.clip x := by
  rw [clip, clip, time_add_latt4, sp_add_latt4, (isPeriodic_clipRad _ _).add_latt]

end Mask

namespace Segment

variable (c : Calendar)

def mark (i : ℤ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - c.time i) / c.P)

def stripe (i : ℤ) (t : ℝ) : ℝ :=
  mark c i t - mark c (i+1) t

def stripes (F : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ i ∈ F, stripe c i t

def near (t : ℝ) : Finset ℤ := {c.cycle t - 1, c.cycle t}

lemma smooth (F : Finset ℤ) : ContDiff ℝ ∞ (stripes c F) := by
  have h (i) : ContDiff ℝ ∞ (mark c i) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
  exact ContDiff.sum fun _ _ => (h _).sub (h _)

lemma near_dist {t : ℝ} {i : ℤ} (hi : i ∈ near c t) :
    t - c.time i ∈ Icc 0 (2*c.P) := by
  have a := c.time_le t
  have b := c.lt_time_add_one t
  rw [Calendar.time_add_one] at b
  simp only [near, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have h := c.time_add_one (c.cycle t - 1)
    rw [sub_add_cancel] at h
    constructor <;> rarith [a,b,h]
  · constructor <;> rarith [a,b]

lemma mark_zero {t : ℝ} {i : ℤ} (h : t ≤ c.time i) : mark c i t = 0 :=
  Real.smoothTransition.zero_of_nonpos <| div_nonpos_of_nonpos_of_nonneg
    (by rarith [h]) c.P_pos.le

lemma mark_one {t : ℝ} {i : ℤ} (h : c.time i + c.P/2 ≤ t) : mark c i t = 1 :=
  Real.smoothTransition.one_of_one_le <| (le_div_iff₀ c.P_pos).mpr (by rarith [h])

/-- On short local intervals the partition uses at most two cells. -/
lemma stripes_window (F : Finset ℤ) {j : ℤ} {u : ℝ}
    (hl : c.time j - c.P/2 ≤ u) (hr : u ≤ c.time (j+1)) :
    stripes c F u = (if j-1 ∈ F then 1 - mark c j u else 0) +
      (if j ∈ F then mark c j u else 0) := by
  have left {i} (hi : i < j) : mark c i u = 1 := by
    apply mark_one
    have h := c.time_strictMono.monotone (show i+1 ≤ j by omega)
    rw [Calendar.time_add_one] at h
    rarith [h,hl]
  have right {i} (hi : j < i) : mark c i u = 0 :=
    mark_zero _ <| hr.trans (c.time_strictMono.monotone (by omega))
  have h (i) : stripe c i u = (if i = j-1 then 1 - mark c j u else 0) +
      (if i = j then mark c j u else 0) := by
    unfold stripe
    split
    · subst i
      rw [sub_add_cancel, ite_eq_right (by omega), left (by omega), add_zero]
    · split
      · subst i
        rw [right (i := j+1) (by omega), zero_add, sub_zero]
      · rcases lt_or_ge i j with h | h
        · rw [left h, left (by omega), sub_self, add_zero]
        · rw [right (by omega), right (by omega), sub_self, add_zero]
  simp only [stripes, h, Finset.sum_add_distrib, Finset.sum_ite_eq']

noncomputable def pattern (fl fr : Bool) (s : ℝ) : ℝ :=
  (if fl then 1 - mark c 0 s else 0) + (if fr then mark c 0 s else 0)

lemma pattern_smooth (fl fr : Bool) : ContDiff ℝ ∞ (pattern c fl fr) := by
  have h : ContDiff ℝ ∞ (mark c 0) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)
  unfold pattern
  apply ContDiff.add <;> split
  · exact contDiff_const.sub h
  · exact contDiff_const
  · exact h
  · exact contDiff_const

lemma stripes_pattern (F : Finset ℤ) (t : ℝ) :
    let j := c.cycle t
    stripes c F =ᶠ[𝓝 t]
      fun u => pattern c (decide (j-1 ∈ F)) (decide (j ∈ F)) (u - c.time j) := by
  intro j
  have hl : c.time j - c.P/2 < t :=
    (sub_lt_self _ (half_pos c.P_pos)).trans_le (c.time_le _)
  filter_upwards [Icc_mem_nhds hl (c.lt_time_add_one t)] with u hu
  rw [stripes_window _ _ hu.1 hu.2]
  simp [pattern, mark, Calendar.time_zero]

lemma stripes_zero {F : Finset ℤ} {t : ℝ} (h : ∀ i ∈ near c t, i ∉ F) :
    stripes c F =ᶠ[𝓝 t] 0 := by
  filter_upwards [stripes_pattern c F t] with u hu
  simpa [pattern, h (c.cycle t-1) (by simp [near]), h (c.cycle t) (by simp [near])] using hu

lemma stripes_one {F : Finset ℤ} {t : ℝ} (h : near c t ⊆ F) :
    stripes c F t = 1 := by
  rw [(stripes_pattern c F t).self_of_nhds]
  simp [pattern, h (show c.cycle t-1 ∈ _ by simp [near]),
    h (show c.cycle t ∈ _ by simp [near])]

end Segment

/-- Input prepared from any finite block of cycles. -/
def feed (c : Calendar) (m : Mask) (F : Finset ℤ) : Fld →ₗ[ℝ] Fld where
  toFun R x := Segment.stripes c F (x 0) • R (m.clip x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' r _ := funext fun _ => smul_comm _ r _

section
variable (c : Calendar) (m : Mask) (F : Finset ℤ) (R : Fld)

lemma feed_apply (x : V 4) :
    feed c m F R x = Segment.stripes c F (x 0) • R (m.clip x) :=
  rfl

lemma feed_sum :
    feed c m F R = ∑ i ∈ F, feed c m {i} R := by
  funext x
  simp only [feed_apply, Segment.stripes, Finset.sum_apply, Finset.sum_singleton, Finset.sum_smul]

lemma feed_lattice (x : V 4) (n : Fin 3 → ℤ) :
    feed c m F R (x + latt4 n) = feed c m F R x := by
  rw [feed_apply, feed_apply, time_add_latt4, Mask.clip_lattice]

lemma feed_dormant {x : V 4} (h : ∀ i ∈ Segment.near c (x 0), i ∉ F) :
    feed c m F R =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (Segment.stripes_zero _ h)] with y hy
  simp only [feed_apply, hy, Pi.zero_apply, zero_smul]

lemma feed_active {x : V 4} (h : feed c m F R x ≠ 0) :
    ∃ i ∈ F, x 0 - c.time i ∈ Icc 0 (2*c.P) := by
  by_contra! he
  exact h <| (feed_dormant _ _ _ _ (fun i hi hi' => he i hi' (Segment.near_dist _ hi))).self_of_nhds

lemma feed_single {i : ℤ} {x : V 4} (h : feed c m {i} R x ≠ 0) :
    x 0 - c.time i ∈ Icc 0 (2*c.P) := by
  simpa using feed_active _ _ _ _ h

lemma feed_compact :
    ∃ B : ℝ, ∀ x : V 4, B < |x 0| → feed c m F R x = 0 := by
  obtain ⟨K,hK⟩ := ((F.finite_toSet).image (fun i => |c.time i|)).bddAbove
  refine ⟨K+2*c.P, fun x hx => ?_⟩
  by_contra h
  obtain ⟨i,hi,h₁,h₂⟩ := feed_active _ _ _ _ h
  have := abs_le.mp (show |c.time i| ≤ K from hK ⟨i,hi,rfl⟩)
  rw [lt_abs] at hx
  rcases hx with hx | hx <;> rarith [hx,h₁,h₂,this.1,this.2]

variable {m} (hm : m.Good)
include hm

lemma feed_full {x : V 4} (hx : rad (sp x) ≤ m.core) :
    feed c m F R x = feed c .full F R x := by
  rw [feed_apply, feed_apply, hm.clip_eq hx, Mask.good_full.clip_eq (hx.trans hm.cap)]

lemma feed_smooth (h : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (feed c m F R) :=
  ((Segment.smooth _ _).comp (contDiff_apply ℝ ℝ 0)).smul (h.comp hm.smooth)

end

/-! ### Estimates after masking -/

variable [Scale]

structure Fitting (m : Hy Mask) : Prop where
  standard : Std YY m
  good : Ev m.Good
  inside : Ev (m.rim < Rcpu)

section
variable [Fact Scale.Ok]

lemma Fitting.clip_rad_typed {m : Hy Mask} (hm : Fitting m) (x : Hy (V 3)) :
    Typed 0 0 (clipRad m.core m.rim) x := by
  let n : Hy (Fin 3 → ℤ) := (exists_reduce x).choose
  have hl : Lim ‖latt n + x‖ := by
    have : Ev (‖latt n + x‖ ≤ (1:ℝ)/2) := .of_forall (by
      intro i
      rw [add_comm, ← (exists_reduce x).choose_spec]
      exact norm_reduce_le x)
    unfold Lim
    ugrow [this]
  have h : Typed 0 0 (clipRad m.core m.rim) (latt n + x) :=
    (Warm.of_lim hl).typed (hm.standard.map (fun m => clipRad m.core m.rim))
      (hm.good.mono fun h _ _ => (contDiff_clipRad h.core_nonneg h.core_lt h.rim_lt).contDiffAt)
  refine h.shift.congr (.of_forall ?_)
  intro _
  apply Eventually.of_forall
  intro y
  simp only [add_comm (latt n), (isPeriodic_clipRad _ _).add_latt]

lemma Fitting.clip_typed {m : Hy Mask} (hm : Fitting m) (x : Hy (V 4)) :
    Typed 0 0 (fun y => m.clip y - m.clip x) x := by
  have hi : Typed 0 0 (fun y => y - x) x := .id_sub
  have ht := hi.apply 0
  have hs : Typed 0 0 (fun y => sp y - sp x) x := hi.map (spCLM 3)
  have hg := ((hm.clip_rad_typed (sp x)).comp_centered (f := sp) hs).center
  refine ((ht.prodMk hg).map (txCLE 3).toContinuousLinearMap).congr ?_
  exact .of_forall (Eventually.of_forall fun z => (tx_sub ..).symm)

end

variable [Device] [DeviceOK]

omit [Scale] in
lemma near_lim {t : Hy ℝ} {i : Hy ℤ} (h : Ev (i ∈ Segment.near cal t)) :
    Lim (t - cal.time i) := by
  have e : Ev (|t - cal.time i| ≤ 2 * cal.P) :=
    h.mono fun hi => by
      obtain ⟨h₁,h₂⟩ := Segment.near_dist _ hi
      rwa [abs_of_nonneg h₁]
  unfold Lim
  ugrow [e, std_cal_P.level_bound]

lemma stripes_typed [Fact Scale.Ok] (F : Hy (Finset ℤ)) (t : Hy ℝ) :
    Typed 0 0 (Segment.stripes cal F) t := by
  let j : Hy ℤ := cal.cycle t
  let l : Hy Bool := decide (j-1 ∈ F)
  let r : Hy Bool := decide (j ∈ F)
  have hl := near_lim (t := t) (i := j) (.of_forall (by simp [j, Segment.near]))
  have hw : Lim ‖t - cal.time j‖ := by unfold Lim at *; ugrow [hl]
  have sb (b : Hy Bool) : Std YY b :=
    Std.of_mem_finite (.const univ) (.of_forall finite_univ) (.of_forall (mem_univ _))
  have hg : Typed 0 0 (Segment.pattern cal l r) (t - cal.time j) :=
    (Warm.of_lim hw).typed (by change Std YY (Segment.pattern cal.thaw l r); ustd [std_cal, sb l, sb r])
      (.of_forall (fun _ _ => (Segment.pattern_smooth ..).contDiffAt))
  have h : Typed 0 0 (fun u => u - cal.time j - (t - cal.time j)) t := by
    simp only [sub_sub_sub_cancel_right]
    exact .id_sub
  exact (hg.comp_centered (f := fun u => u - cal.time j) h).congr (.of_forall (Segment.stripes_pattern ..))

variable {a : Hy ℝ} {k : Hy ℕ} {m : Hy Mask}
variable {F : Hy (Finset ℤ)} {R : Hy Fld}

lemma feed_jet [Fact Scale.Ok] (hm : Fitting m) (sk : Std YY k)
    (hR : ∀ i : Hy ℤ, Ev (i ∈ F) → ∀ y : Hy (V 4), Inner y → Lim (y 0 - cal.time i) →
      Jet k 0 a R y)
    (x : Hy (V 4)) : Jet k 0 a (feed cal m F R) x := by
  by_cases h : Ev (∃ i ∈ Segment.near cal (x 0), i ∈ F)
  · obtain ⟨i,h⟩ := ev_exists.mp h
    have hy : Inner (m.clip x) :=
      ⟨_, hm.standard.map Mask.rim, hm.inside.and <| hm.good.mono fun g => (g.clip_rad _).le⟩
    have h₁ := hR i (h.mono fun h => h.2) _ hy (by
      simp only [Mask.clip_time]; exact near_lim (h.mono fun h => h.1))
    have hi : Typed 0 0 (fun y => y - x) x := .id_sub
    have h₂ : Typed 0 0 (fun y => Segment.stripes cal F (y 0)) x :=
      (stripes_typed F (x 0)).comp_centered (f := fun z : V 4 => z 0) (x := x) (hi.apply 0)
    exact ((h₂.jet sk).smul (h₁.comp_centered ((hm.clip_typed x).jet sk) sk) sk).congr_cost
      (.of_forall (zero_add _))
  · exact Jet.zero.congr <| (ev_not.mpr h).mono fun h =>
      feed_dormant _ _ _ _ fun i h₁ h₂ => h ⟨i,h₁,h₂⟩

lemma alive_time {i : Hy ℤ} (hi : AliveCycle i) : Alive (cal.time i) := by
  apply AliveYear.alive
  simp only [Calendar.year_time]
  exact hi

lemma feed_single_jet (hm : Fitting m) {i : Hy ℤ} (hi : AliveCycle i)
    (hR : ∀ t : Hy ℝ, Lim (t - cal.time i) → Low.FldJet (S+1000) t a R)
    (x : Hy (V 4)) :
    Jet (S+1000) 0 a (feed cal m {i} R) x := by
  have ht := alive_time hi
  have : Fact Scale.Ok := ⟨ht.ok⟩
  refine feed_jet hm (by upar) (fun j hj y hy hl => ?_) x
  simp only [Finset.mem_singleton] at hj
  have he : Ev (y 0 - cal.time i = y 0 - cal.time j) := hj.mono fun h => by rw [h]
  have h : Lim (y 0 - cal.time i) := by unfold Lim at *; ugrow [he, hl]
  exact hR _ h y ⟨ht.shift (Budget.Bound.mono h level_le_powb),hy⟩ (.of_forall rfl)

def Season (F : Hy (Finset ℤ)) : Prop :=
  ∀ i : Hy ℤ, Ev (i ∈ F) → Alive (cal.time i)

lemma Season.single {i : Hy ℤ} (hi : AliveCycle i) : Season {i} := by
  intro j hj
  simp only [Finset.mem_singleton] at hj
  exact alive_time (hi.congr_cycle (hj.mono fun h => h.symm))

lemma Season.book {c : Hy ℝ} {b : Hy Low.Book} (hc : Alive c) (hb : Low.BookOk c b) :
    Season b.forces := by
  intro i hi
  apply hc.shift
  ugrow [hc.ok.L_sub, sub_le_powb, hb.near i (hi.mono Or.inr)]

lemma Season.of_disk [Fact Scale.Ok] (hF : Season F) (hm : Fitting m) (sk : Std YY k)
    (hR : DiskJet k 0 a R) (x : Hy (V 4)) : Jet k 0 a (feed cal m F R) x :=
  feed_jet hm sk (fun _ hi y hy hl =>
    (Scaled.now hR) y ⟨(hF _ hi).shift (Budget.Bound.mono hl level_le_powb),hy⟩) x

/-- Coarse isotropic cost from two reserves worth of extra derivatives. -/
@[upar_def] def heavy : Hy ℝ := A - 2 * b * B

lemma Season.high [ForceAPI] [Fact Scale.Ok] (hF : Season F) (hm : Fitting m)
    (hR : Force A R) (x : Hy (V 4)) :
    Jet (S+2*B) 0 heavy (feed cal m F R) x := by
  have h := hF.of_disk hm (hR := hR.raised (k := 2*B) (by upar) (by upar)) (by upar) x
  exact (h.of_le (by upar)).mono_cost (by upar)

lemma Season.low [Fact Scale.Ok] (hF : Season F) (hm : Fitting m)
    (hR : Force A R) (x : Hy (V 4)) :
    Jet (S+1000) 0 A (feed cal m F R) x :=
  hF.of_disk hm (by upar) hR.2 x

lemma feed_book {c : Hy ℝ} {bk : Hy Low.Book} (hc : Alive c)
    (hb : Low.BookOk c bk) (hm : Fitting m)
    {x : Hy (V 4)} (hx : Ev (rad (sp x) ≤ m.core)) (ht : NearTime c (x 0)) :
    Ev (feed cal m bk.forces R x = R x) := by
  have key (i : Hy ℤ) (hi : Ev (i ∈ Segment.near cal (x 0))) : Ev (i ∈ bk.forces) := by
    apply hb.full
    have he : Ev (cal.time i - c = x 0 - c - (x 0 - cal.time i)) := .of_forall (by intro; ring)
    have hl := near_lim hi
    unfold Lim at hl
    unfold NearTime at *
    ugrow [ht, hl, he, hc.ok.one_strict_L]
  have he : Ev (Segment.near cal (x 0) ⊆ bk.forces) := by
    change Ev (∀ i, i ∈ Segment.near cal (x 0) → i ∈ bk.forces)
    exact ev_forall.mpr fun i => ev_imp.mpr (key i)
  filter_upwards [he, hm.good, hx] with _ h g hx
  rw [feed_apply, Segment.stripes_one _ h, g.clip_eq hx, one_smul]

omit [Device] [DeviceOK] in
lemma fit {x : Hy (V 4)} (hx : Inner x) :
    ∃ m : Hy Mask, Fitting m ∧ ∀ y : Hy (V 4), Mic 0 x y → Ev (rad (sp y) < m.core) := by
  obtain ⟨r,s,e⟩ := hx
  let m : Hy Mask :=
    ⟨(max r 0.132 + Rcpu)/2, ((max r 0.132 + Rcpu)/2 + Rcpu)/2⟩
  have sg : Std YY m := by dsimp [m]; ustd [s]
  have h : Ev (m.Good ∧ m.rim < Rcpu ∧ r < m.core) := by
    filter_upwards [e] with _ he
    have em : max r 0.132 < Rcpu := max_lt he.1 (by norm_num [Rcpu])
    have er : Rcpu < 1/2 := by norm_num [Rcpu]
    have h₁ := left_lt_add_div_two.mpr em
    have h₂ := add_div_two_lt_right.mpr em
    have h₃ := add_div_two_lt_right.mpr h₂
    exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) h₁,h₂.le,left_lt_add_div_two.mpr h₂,h₃.trans er⟩,
      h₃,lt_of_le_of_lt (le_max_left _ _) h₁⟩
  refine ⟨m, ⟨sg,h.mono And.left,h.mono fun h => h.2.1⟩, fun y hy => ?_⟩
  have b : rad (sp y) - rad (sp x) ≺[Budget.level YY] 1 := by
    have h : Ev (|rad (sp y) - rad (sp x)| ≤ ‖sp y - sp x‖ * Real.sqrt ((3 : ℕ) : ℝ)) :=
      .of_forall ((abs_rad_sub_rad_le ..).trans ((rad_le _).trans_eq (mul_comm ..)))
    ugrow [hy.sp.tiny, h]
  have he := Budget.infinitesimal_level_iff.mp b (m.core - r) (by ustd [sg,s])
    (h.mono fun h => sub_pos.mpr h.2.2)
  filter_upwards [e, he] with _ h₁ h₂
  rarith [h₁.2, (abs_lt.mp h₂).2]

end

/-!
## The player and its reading rules

Use the full mask to get a globally linear playback. To study it on
a smaller disk we can listen with other masks. Here we formalize the few
rules used to absorb such changes at the readout level. The disk
compatibility itself, and the estimates on inputs to these rules, will
follow from the response estimates.

This also gives the rules for the no-force case, more simply.
-/

section

open Ultra Param Cal Stab Low Weyl Filter Set
open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "Field" => Ground (EAlg.Ten ℝ)

def pipe : Fld →ₗ[ℝ] Field where
  toFun := Ground.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem uncurry_pipe (f : Fld) : (pipe f).uncurry = f := Ground.uncurry_curry f

section
variable [Bench] [Scope] [Stock] [Annual] [Venue] [Display] [Device]

variable [Tracks]

def byWord : Family (Plate → (ℤ → EndW) →ₗ[ℝ] Song turf) :=
  fun z => (take z).response ∘ₗ (take z).wordDrive

def byForce : Family (Plate → Mask → Finset ℤ → Fld →ₗ[ℝ] Song turf) :=
  fun z m F => (take z).response ∘ₗ Drive.accel ∘ₗ pipe ∘ₗ feed cal m F

def byBook : Family (Plate → Mask → Book → Fld → Song turf) :=
  fun z m bk R => byWord z bk.pages + byForce z m bk.forces R

variable [Screen]

@[instance_reducible] def makePlayback : Playback where
  rates := fun z => Scope.rates (ticket z)
  film := fun z => Weyl.Dv turf.L (Scope.tape (ticket z))
  wake := fun z => listen z ∘ₗ byWord z
  fuel := fun z p => listen z ∘ₗ byForce z .full {p}

class Connected [Playback] : Prop where
  eqn : Ev (fuel = fun z p => listen z ∘ₗ byForce z .full {p})

section
attribute [local instance] makePlayback

theorem makePlant : Plant := ⟨.of_forall rfl, .of_forall rfl⟩
theorem makePlayKey : PlayKey := ⟨.of_forall rfl⟩
theorem makeConnected : Connected := ⟨.of_forall rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.makePlayback SmoothBranching.CPU.Play.makePlant
  SmoothBranching.CPU.Play.makePlayKey SmoothBranching.CPU.Play.makeConnected

end

theorem play_eq [Playback] [PlayKey] [Connected] :
    Ev (∀ z R bk, play z R bk = listen z (byBook z .full bk R)) := by
  filter_upwards [PlayKey.eqn, Connected.eqn] with _ hw hf z R bk
  unfold play byBook
  rw [hw, hf, map_add]
  congr 1
  simp only [byForce, LinearMap.comp_apply]
  rw [feed_sum _ _ bk.forces]
  simp only [map_sum]

end

/-- Field correction for rolling the scale gauge. -/
def veil (r : Ha.Roll) (u : Field) : Fld := u.uncurry - (r.adjust u).uncurry

lemma veil_witness (r : Ha.Roll) (hr : r.Valid) (k : ℕ) :
    ∃ C : ℝ, ∀ u : Field, Continuous u.uncurry → ∀ x : V 4, ∃ y : V 4,
      rad (sp y) ≤ 0.13 ∧ |y 0 - x 0| ≤ 2 * r.T ∧
      jnorm k (veil r u) x ≤ C * ‖u.uncurry y‖ := by
  obtain ⟨C, -, hC⟩ := hr.jnorm_adjust k
  refine ⟨C, fun u hu x => ?_⟩
  let i := cycle r.T (x 0)
  let S := insert (tx (x 0) (0 : V 3)) (r.port (i-1) ∪ r.port i)
  have hc : IsCompact S := ((r.isCompact_port _).union (r.isCompact_port _)).insert _
  obtain ⟨y,hy,h⟩ := hc.exists_isMaxOn (insert_nonempty _ _) hu.norm.continuousOn
  have hj : jnorm k (veil r u) x ≤ C * ‖u.uncurry y‖ := by
    have a := hr.listen_bound (j := i-1) (fun z hz => show ‖u.uncurry z‖ ≤ _ from h (Or.inr (Or.inl hz)))
    have b := hr.listen_bound (j := i) (fun z hz => show ‖u.uncurry z‖ ≤ _ from h (Or.inr (Or.inr hz)))
    simpa [veil] using! hC u x 0 _ (by simpa [i] using a) (by simpa [i] using b)
  refine ⟨y, ?_⟩
  have ht := hr.pos
  obtain ⟨hxl,hxr⟩ := mem_cycle ht (x 0)
  rcases hy with rfl | hp | hp
  · exact ⟨by simp; norm_num, by simp; positivity, hj⟩
  · refine ⟨hp.2.trans (by norm_num), ?_, hj⟩
    obtain ⟨l,h⟩ := (cycle_eq_iff ht).mp (hr.period_port hp)
    simp only [i, Int.cast_sub, Int.cast_one, sub_mul, one_mul] at l h
    rw [abs_le]
    constructor <;> rarith [hxl,hxr,l,h]
  · refine ⟨hp.2.trans (by norm_num), ?_, hj⟩
    obtain ⟨l,h⟩ := (cycle_eq_iff ht).mp (hr.period_port hp)
    dsimp [i] at l h
    rw [abs_le]
    constructor <;> rarith [hxl,hxr,l,h]

lemma adjust_sub {r : Ha.Roll} (h : r.Valid) (f g : Field) (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) (x : V 4) :
    (r.adjust f).uncurry x - (r.adjust g).uncurry x =
      f.uncurry x - g.uncurry x - veil r (f-g) x := by
  change _ = _ - (f.uncurry x - g.uncurry x - _)
  rw [sub_sub_cancel, ← h.adjustLinear_eq (u := f) (fun _ _ _ => hf.continuousAt),
    ← h.adjustLinear_eq (u := g) (fun _ _ _ => hg.continuousAt),
    ← h.adjustLinear_eq (u := f-g) (fun _ _ _ => hf.continuousAt.sub hg.continuousAt), map_sub]
  rfl

section
variable [Scale]

lemma exists_fitting : ∃ m : Hy Mask, Fitting m := by
  have h : Inner 0 := Inner.of_le (by norm_num [Rcpu] : (0:ℝ) < _) (.of_forall (by intro; simp))
  obtain ⟨m,h,-⟩ := fit h
  exact ⟨m,h⟩

end

/-- Hypotheses for reading one song at a slice. -/
structure Heard [Scale] (k : Hy ℕ) (t a : Hy ℝ) (s : Family (Song turf)) : Prop where
  continuous : Ev (Continuous s.u.uncurry)
  bright : Bright t a s.body
  field (x : Hy (V 4)) : Lim (x 0 - t) → Jet k 0 a s.u.uncurry x

structure HeardClose [Scale] (t : Hy ℝ) (s s' : Family (Song turf)) : Prop where
  slots : ‖s.slots t - s'.slots t‖ ≺[powb] 1
  field (x : Hy (V 4)) : Lim (x 0 - t) → Ev (rad (sp x) ≤ Rcpu) →
    ‖s.u.uncurry x - s'.u.uncurry x‖ ≺[powb] 1

variable [Bench] [Scope] [Stock] [Annual]

structure Tone (z : Hy Plate) : Prop where
  roll_std : Std YY (rollT (ticket z))
  roll_valid : Ev ((rollT (ticket z)).Valid)

variable [Screen]

structure Listened (z : Hy Plate) (d : Hy ℝ) (s : Family (Song turf))
    (v : Hy Low.Pair) : Prop where
  field : Ev (∀ x, rad (sp x) ≤ d → v.1 x = ((rollT (ticket z)).adjust s.u).uncurry x)
  halo : Ev (v.2 = Screen.halo z s.body)

theorem Listened.of_eq {z : Hy Plate} {s : Family (Song turf)} {v : Hy Low.Pair}
    (tone : Tone z) (hv : Ev (v = listen z s))
    (hc : Ev (Continuous s.u.uncurry)) :
    Listened z Rcpu s v where
  field := by
    filter_upwards [hv, tone.roll_valid, hc] with _ hv h hc x hx
    rw [hv]
    change confine ((rollT (ticket z)).adjustLinear s.u) x = _
    rw [confine_apply, ite_eq_left hx, h.adjustLinear_eq (fun _ _ _ => hc.continuousAt)]
  halo := hv.mono fun h => congrArg Prod.snd h

variable [Scale]
variable {z z' : Hy Plate} {k : Hy ℕ} {x : Hy (V 4)} {a d t : Hy ℝ}
variable {s s' : Family (Song turf)} {v v' : Hy Low.Pair}

omit [Screen] [Scale] in
theorem Tone.veil_bound (tone : Tone z) (sk : Std YY k)
    {f : Hy Field} (hc : Ev (Continuous f.uncurry)) (ht : Lim (x 0 - t)) :
    ∃ y : Hy (V 4), Ev (rad (sp y) ≤ 0.13) ∧ Lim (y 0 - t) ∧
      jnorm k (veil (rollT (ticket z)) f) x ≲[Budget.level YY] ‖f.uncurry y‖ := by
  have e := tone.roll_valid.mono fun h => veil_witness _ h k
  obtain ⟨C, hC, e⟩ := (Std.ev_exists (k := YY) (by ustd [tone.roll_std, sk])).mp e
  obtain ⟨y,e⟩ := ev_exists.mp ((e.and hc).mono fun ⟨e,h⟩ => e _ h x)
  refine ⟨y, e.mono And.left, ?_, ?_⟩
  · have he : Ev (y 0 - t = (y 0 - x 0) + (x 0 - t)) := .of_forall (by intro; ring)
    unfold Lim at *
    ugrow [he, e.mono fun h => h.2.1, (tone.roll_std.map Ha.Roll.T).level_bound, ht]
  · have hn : Ev (0 ≤ jnorm k (veil (rollT (ticket z)) f) x) := .of_forall (jnorm_nonneg ..)
    ugrow [hn, e.mono fun h => h.2.2, hC.level_bound]

omit [Screen] in
theorem Heard.veil_jet {j : Hy ℕ} (h : Heard k t a s)
    (tone : Tone z) (sj : Std YY j) (ht : Lim (x 0 - t)) :
    Jet j 0 a (veil (rollT (ticket z)) s.u) x := by
  obtain ⟨y,-,hy,e⟩ := tone.veil_bound sj h.continuous ht
  rw [Jet.zero_iff]
  refine ⟨?_, (Budget.Bound.mono e level_le_sub).trans (h.field y hy).val⟩
  exact tone.roll_valid.mono fun h => ((h.smooth_adjust_offset _).of_le
    (WithTop.coe_le_coe.mpr le_top)).contDiffAt

theorem Listened.jet [Fact Scale.Ok] (hl : Listened z d s v) (tone : Tone z)
    (h : Heard k t a s) (sk : Std YY k) (ht : Lim (x 0 - t))
    (hx : Ev (rad (sp x) < d)) :
    Jet k 0 a v.1 x := by
  refine ((h.field x ht).sub (h.veil_jet tone sk ht)).congr ?_
  filter_upwards [hl.field,hx] with _ he hx
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  simp [he y hy.le, veil]

theorem Listened.tiny_sub (hl : Listened z d s v) (hl' : Listened z' d s' v') (tone : Tone z)
    (same : Ev (rollT (ticket z) = rollT (ticket z')))
    (h : Heard k t 0 s) (h' : Heard k t 0 s') (g : HeardClose t s s')
    (ht : Lim (x 0 - t)) (hx : Ev (rad (sp x) ≤ d)) (hr : Ev (rad (sp x) ≤ Rcpu)) :
    ‖v.1 x - v'.1 x‖ ≺[powb] 1 := by
  have e : Ev (v.1 x - v'.1 x = s.u.uncurry x - s'.u.uncurry x -
      veil (rollT (ticket z)) (s.u - s'.u) x) := by
    filter_upwards [hl.field,hl'.field,hx,same,h.continuous,h'.continuous,tone.roll_valid] with
      _ a b hx e hf hg hv
    rw [a x hx,b x hx, ← e,adjust_sub hv _ _ hf hg]
  have hc : Ev (Continuous (s.u - s'.u).uncurry) :=
    (h.continuous.and h'.continuous).mono fun ⟨a,b⟩ => a.sub b
  obtain ⟨y,yr,yt,e₂⟩ := tone.veil_bound (.const 0) hc ht
  simp only [jnorm_zero] at e₂
  have hy : ‖(s.u - s'.u).uncurry y‖ ≺[powb] 1 :=
    g.field y yt (yr.mono fun h => h.trans (by norm_num [Rcpu]))
  vgrow [e,g.field x ht hr,e₂,hy,level_le_powb]

variable [Device]

/-- Read off observations of the same pair via any choice of mask. -/
theorem observed [Fact Scale.Ok] [ScreenOk] (hz : AlivePlate z) (tone : Tone z) (sk : Std YY k)
    (sa : Std YY a) (read : ∀ m : Hy Mask, Fitting m →
      ∃ s : Family (Song turf), Heard k t a s ∧ Listened z m.core s v) :
    Observed k t a v := by
  have hf : FldJet k t a v.1 := by
    intro x hx xt
    obtain ⟨m,hm,r⟩ := fit hx.inner
    obtain ⟨s,h,l⟩ := read m hm
    apply l.jet tone h sk _ (r x (.refl _))
    have e := xt.mono fun h => sub_eq_zero.mpr h
    unfold Lim
    ugrow [e]
  obtain ⟨m,hm⟩ := exists_fitting
  obtain ⟨s,h,l⟩ := read m hm
  obtain ⟨-,dep,j⟩ := ScreenOk.read hz sa h.bright
  refine ⟨hf,j.congr (l.halo.mono fun h => Eventually.of_forall (congrFun h)),?_⟩
  filter_upwards [dep,l.halo] with _ d h
  rwa [h]

/-- Read off coherence via any choice of mask. -/
theorem ghost [ScreenOk] (hz : AlivePlate z) (hz' : AlivePlate z') (e : Ev (cal.Adj z z'))
    (tone : Tone z) (same : Ev (rollT (ticket z) = rollT (ticket z')))
    (read : ∀ m : Hy Mask, Fitting m →
      ∃ s s' : Family (Song turf), Heard k t 0 s ∧ Heard k t 0 s' ∧ HeardClose t s s' ∧
        Listened z m.core s v ∧ Listened z' m.core s' v') :
    Ghost t (v-v') := by
  constructor
  · intro x hx xt
    obtain ⟨m,hm,r⟩ := fit hx.inner
    obtain ⟨s,s',h,h',g,l,l'⟩ := read m hm
    have hr := (r x (.refl _)).mono fun h => h.le
    apply l.tiny_sub l' tone same h h' g _ hr (hx.inner.lt.mono fun h => h.le)
    have e := xt.mono fun h => sub_eq_zero.mpr h
    unfold Lim
    ugrow [e]
  · obtain ⟨m,hm⟩ := exists_fitting
    obtain ⟨s,s',h,h',g,l,l'⟩ := read m hm
    have hv : Ev ((v-v').2 t = halo z s.body t - halo z' s'.body t) :=
      (l.halo.and l'.halo).mono fun ⟨a,b⟩ => congrArg₂ (· - ·) (congrFun a _) (congrFun b _)
    have hh (y : Hy (V 3)) (hy : Ev (rad y ≤ 0.13)) :
        ‖s.u t y - s'.u t y‖ ≺[powb] 1 := by
      have ht : Lim (tx t y 0 - t) := by simp; unfold Lim; ugrow []
      simpa using g.field _ ht (hy.mono fun h => by simpa using h.trans (by norm_num [Rcpu] : (0.13:ℝ) ≤ Rcpu))
    vgrow [hv, ScreenOk.close hz hz' e h.bright h'.bright g.slots hh]

end

/-!
## Changing mask

Solutions on a chamber disk are isolated from changes of the compact-in-time
smooth force outside that disk. This same compatibility carries over to
the reading (`Listened`), since both the chamber-wide scale adjustment
and screening for indirect word measurements need only data from a much
smaller disk.

Here we prepare this argument as a reduction, depending just on an
isolation property of the station.
-/

section
open SmoothBranching.Extensions

open Ultra Param Cal Stab Low _root_.Filter _root_.Set PDE
open scoped Topology Matrix.Norms.Elementwise _root_.ContDiff

structure Packed (f : Fld) : Prop where
  smooth : ContDiff ℝ ∞ f
  lattice (x : V 4) (n : Fin 3 → ℤ) : f (x + latt4 n) = f x
  compact : ∃ B : ℝ, ∀ x : V 4, B < |x 0| → f x = 0

variable {f : Fld}

lemma Packed.feed {c : Calendar} {m : Mask} {F : Finset ℤ} {R : Fld}
    (hm : m.Good) (h : ContDiff ℝ ∞ R) : Packed (feed c m F R) where
  smooth := feed_smooth _ _ _ hm h
  lattice _ _ := feed_lattice ..
  compact := feed_compact ..

lemma Packed.per (h : Packed f) : (pipe f).Per univ := by
  intro t _ x n
  change f (tx _ (x + latt n)) = _
  rw [tx_add_latt, h.lattice]
  rfl

lemma Packed.cd (h : Packed f) (k : ℕ) :
    ContDiff ℝ k (pipe f).uncurry := by
  rw [uncurry_pipe]
  exact h.smooth.of_le (WithTop.coe_le_coe.mpr le_top)

lemma Packed.jnorm_bound (h : Packed f) (k : ℕ) :
    ∃ C ≥ 0, ∀ x, jnorm k f x ≤ C := by
  obtain ⟨B,hB⟩ := h.compact
  have hp : PerOn (Icc (-B) B) (jnorm k f) := by
    refine PerOn.mk (fun x _ n => ?_)
    rw [← jnorm_comp_add_right]
    exact jnorm_congr (.of_forall (fun x => h.lattice x n))
  have hc : Continuous (jnorm k f) :=
    (h.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm
  obtain ⟨C,hC⟩ := (hp.isCompact_image isCompact_Icc hc.continuousOn).bddAbove
  refine ⟨max C 0,le_max_right _ _, fun x => ?_⟩
  rcases le_or_gt |x 0| B with hx | hx
  · exact le_trans (hC ⟨_,abs_le.mp hx,rfl⟩) (le_max_left ..)
  · have hz : f =ᶠ[𝓝 x] 0 :=
      ((continuous_apply 0).abs.continuousAt.eventually (lt_mem_nhds hx)).mono hB
    rw [jnorm_congr hz, jnorm_zero_fun]
    exact le_max_right _ _

variable {θ : Turf} [Tracks]

def onFuel (τ : Take θ) : Fld →ₗ[ℝ] Song θ :=
  τ.response ∘ₗ Drive.accel ∘ₗ pipe

/-- Compatibility of readings for songs differing by two isolated responses. -/
structure Within (d : ℝ) (s s' : Song θ) : Prop where
  slots : s.slots = s'.slots
  field : ∀ x, rad (sp x) ≤ d → s.u.uncurry x = s'.u.uncurry x
  delta : Continuous (s.u.uncurry - s'.u.uncurry)

structure Isolation (τ : Take θ) : Prop where
  disk {f g : Fld} {d : ℝ} : Packed f → Packed g → d ∈ Icc 0.132 Rcpu →
    (∀ x, rad (sp x) ≤ d → f x = g x) → Within d (onFuel τ f) (onFuel τ g)

section
omit [Tracks]
variable {s s' : Song θ} {d : ℝ}

theorem Within.add_left (h : Within d s s') (b : Song θ) : Within d (b+s) (b+s') where
  slots := congrArg (b.slots + ·) h.slots
  field x hx := congrArg (b.u.uncurry x + ·) (h.field x hx)
  delta := by
    change Continuous (b.u.uncurry + s.u.uncurry - (b.u.uncurry + s'.u.uncurry))
    simpa using h.delta

theorem Within.continuous (h : Within d s s') (hc : Continuous s'.u.uncurry) :
    Continuous s.u.uncurry := by
  simpa using h.delta.add hc

theorem Within.adjust (h : Within d s s') (hd : 0.13 ≤ d) (r : Ha.Roll) (hr : r.Valid)
    (x : V 4) (hx : rad (sp x) ≤ d) :
    (r.adjust s.u).uncurry x = (r.adjust s'.u).uncurry x := by
  have he : r.listen s.u = r.listen s'.u :=
    funext fun _ => hr.listen_congr fun y hy =>
      h.field y (hy.2.trans ((by norm_num : (1:ℝ)/16 ≤ 0.13).trans hd))
  have h₁ := h.field x hx
  rw [Ground.uncurry_apply, Ground.uncurry_apply] at h₁ ⊢
  rw [Ha.Roll.adjust, Ha.Roll.adjust, h₁, he]

end

variable [Bench] [Scope] [Stock] [Annual] [Device] [Screen] [Scale] [ScreenOk]
variable {z : Hy Plate} {m : Hy Mask} {v : Hy Low.Pair}

omit [Tracks] in
lemma Listened.of_within (hz : AlivePlate z) (tone : Tone z) (hm : Fitting m)
    {s s' : Family (Song turf)}
    (hv : Ev (v = listen z s)) (hc : Ev (Continuous s'.u.uncurry))
    (hw : Ev (Within m.core s s')) :
    Listened z m.core s' v := by
  have h := Listened.of_eq tone hv ((hw.and hc).mono fun ⟨w,c⟩ => w.continuous c)
  have hd : Ev (0.13 ≤ m.core) :=
    hm.good.mono fun h => (by norm_num : (0.13:ℝ) ≤ 0.132).trans h.wide.le
  constructor
  · filter_upwards [h.field,hw,hd,hm.good,tone.roll_valid] with _ h w d m hr x hx
    exact (h x (hx.trans m.cap)).trans (w.adjust d _ hr x hx)
  · filter_upwards [h.halo, hw, hd, ScreenOk.locality hz] with _ h w d local'
    refine h.trans (funext fun t => local' _ _ _ (congrFun w.slots t) (fun y hy => ?_))
    simpa using w.field (tx t y) (by simpa using hy.trans d)

variable [Venue] [Display] {R : Hy Fld}

omit [Screen] [Scale] [ScreenOk] in
lemma within_byForce (iso : Ev (Isolation (take z))) (hr : Ev (ContDiff ℝ ∞ R))
    (hm : Fitting m) (F : Hy (Finset ℤ)) :
    Ev (Within m.core (byForce z .full F R) (byForce z m F R)) := by
  filter_upwards [iso,hr,hm.good] with _ iso hr hm
  exact iso.disk (.feed Mask.good_full hr) (.feed hm hr) ⟨hm.wide.le,hm.cap⟩
    fun x hx => (feed_full _ _ _ hm hx).symm

variable [Playback] [Connected]

theorem Listened.fuel (hz : AlivePlate z) (tone : Tone z) (iso : Ev (Isolation (take z)))
    (hr : Ev (ContDiff ℝ ∞ R)) (hm : Fitting m) {p : Hy ℤ}
    (hc : Ev (Continuous (byForce z m {p} R).u.uncurry)) :
    Listened z m.core (byForce z m {p} R) (fuel z p R) :=
  .of_within hz tone hm (Connected.eqn.mono fun h => by rw [h]; rfl)
    hc (within_byForce iso hr hm {p})

theorem Listened.play [PlayKey] (hz : AlivePlate z) (tone : Tone z) (iso : Ev (Isolation (take z)))
    (hr : Ev (ContDiff ℝ ∞ R)) (hm : Fitting m) {bk : Hy Book}
    (hc : Ev (Continuous (byBook z m bk R).u.uncurry)) :
    Listened z m.core (byBook z m bk R) (play z R bk) :=
  .of_within hz tone hm (play_eq.mono fun h => h z R bk)
    hc ((within_byForce iso hr hm bk.forces).mono fun h => h.add_left _)

end

/-!
## Pure playback reduction

The calculation to be supplied by the station is a single-tone Ward
identity for pure echo drives. For those drives one can choose a special
solution; its playback has zero adjusted body on the chamber. We may
reason entirely in terms of the response by uniqueness.

Here we do the reduction to that identity. All spins transporting pure
words act trivially (only dilation factors remain); in particular the
reduction uses **real** single-tone echoes.
-/

open Ultra Param Cal Stab Low Weyl Weyl.Hue Filter Set
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def toneWord (m : Mono) (d : Fin 4) : EndW := WOp.single m (color d)

/-- Reduction of a linear identity on pure words. -/
theorem glint_induction {a : ℕ} (P : EndW → Prop) (zero : P 0)
    (add : ∀ w v, P w → P v → P (w + v))
    (smul : ∀ w, P w → ∀ t : ℝ, P (t • w))
    (tone : ∀ m d, Clear a m d → P (toneWord m d))
    (w : EndW) (hw : WOp.glint a w = w) : P w := by
  classical
  rw [←hw]
  clear hw
  induction w using WOp.induction with
  | zero => simpa
  | add w v iw iv => rw [map_add]; exact add _ _ iw iv
  | single m A =>
    change P ((WOp.glint a) ((WOp.singleₗ m) A))
    rw [← resume A, map_sum, map_sum]
    refine Finset.sum_induction _ P add zero fun d _ => ?_
    rw [map_smul, map_smul]
    apply smul
    change P (WOp.glint _ (WOp.single _ _))
    rw [WOp.glint_single_color]
    split
    · exact tone _ _ ‹_›
    · exact zero

def toneGain (r : Frame.Rates) (m : Mono) : ℝ := -m.gain r.weight

variable {a : ℕ} {r : Frame.Rates} {m : Mono} {d : Fin 4}

theorem norm_toneWord : ‖toneWord m d‖ = 1 := by rw [toneWord, WOp.norm_single, norm_color]

theorem tone_clean (h : Clear a m d) : m = 0 ∨ m.Drift a :=
  h.elim And.right (fun h => .inl h.2)

theorem tone_depth (h : Clear a m d) (ha : 1 ≤ a) :
    (toneWord m d).depth ≤ a + 1 := by
  apply (WOp.depth_single _ _).trans
  rcases tone_clean h with rfl | hd
  · simp
  · exact hd.depth_le ha

theorem tone_gain (h : Clear a m d) (hr : r.Valid a) :
    toneGain r m ∈ Icc 0 1 := by
  rcases tone_clean h with rfl | hd
  · simp [toneGain]
  · exact ⟨neg_nonneg.mpr (hd.gain hr).2, neg_le.mpr (hd.gain hr).1⟩

theorem move_tone (h : Clear a m d) (hr : r.Valid a) (t : ℝ) :
    r.move t (toneWord m d) = Real.exp (toneGain r m * r.κ * t) • toneWord m d := by
  classical
  unfold toneWord
  have e := r.move_glint_eq t (WOp.single m (color d)) a
  rw [WOp.glint_single_color, ite_eq_left h, WOp.scale_single] at e
  rw [e, ← Frame.Rates.moveFactor, hr.moveFactor_eq, toneGain]
  congr 2
  ring

variable {θ : Turf}

lemma drive_shift (τ : Take θ) (w : ℤ → EndW) (n : ℤ) :
    Drive.shift τ.P n (τ.wordDrive w) = τ.wordDrive (fun p => w (p+n)) := rfl

lemma shift_tone (τ : Take θ) (h : Clear a m d) (hr : τ.rates.Valid a) :
    let D := τ.wordDrive (τ.score (toneWord m d))
    Drive.shift τ.P 1 D = Real.exp (toneGain τ.rates m * τ.rates.κ * τ.P) • D := by
  dsimp only
  rw [drive_shift, ← map_smul]
  congr 1
  funext n
  rw [Pi.smul_apply, Take.score_apply, Int.cast_add, Int.cast_one, add_mul,
    one_mul, Frame.Rates.move_add, move_tone h hr, map_smul]
  rfl

variable [Tracks]

def hum (τ : Take θ) : EndW →ₗ[ℝ] Song θ :=
  τ.response ∘ₗ τ.wordDrive ∘ₗ τ.score

def muted (r : Ha.Roll) : Song θ →ₗ[ℝ] Fld :=
  confine ∘ₗ r.adjustLinear ∘ₗ Body.u ∘ₗ Song.body

structure Cancellation (τ : Take θ) (r : Ha.Roll) (w : EndW) : Prop where
  zero : muted r (hum τ w) = 0
  rates : (hum τ w).rates = 0
  high (t) : (τ.tip.dcenter (hum τ w).tip t + τ.tip.center t * τ.rates.move t w).On
    (fun p => 0.001 * θ.α^2 * Cusp.N θ ≤ p.gain τ.rates.weight)

def ClearTake (τ : Take θ) (r : Ha.Roll) : Prop :=
  ∀ w, WOp.glint θ.a w = w → Cancellation τ r w

lemma ClearTake.of_tone (τ : Take θ) (r : Ha.Roll) (ha : 1 ≤ θ.a)
    (ho : ∀ t, (τ.tip.frame t).OK)
    (h : ∀ m d, Clear θ.a m d → Cancellation τ r (toneWord m d)) :
    ClearTake τ r := by
  refine glint_induction _ ?_ ?_ ?_ h
  · refine ⟨by simp, by simp, fun t => ?_⟩
    have hd : τ.tip.dcenter 0 t = 0 := (τ.tip.lin_dcenter t ha (ho t)).map_zero
    simp [hd]
  · intro w v hw hv
    refine ⟨by rw [map_add, map_add, hw.zero, hv.zero, add_zero], ?_, fun t => ?_⟩
    · rw [map_add]
      change (hum τ w).rates + (hum τ v).rates = 0
      rw [hw.rates, hv.rates, add_zero]
    · have hd := (τ.tip.lin_dcenter t ha (ho t)).map_add
        (hum τ w).tip (hum τ v).tip
      rw [map_add, map_add, map_add, hd, WOp.mul_add, add_add_add_comm]
      exact (hw.high t).add (hv.high t)
  · intro w hw t
    refine ⟨by rw [map_smul, map_smul, hw.zero, smul_zero], ?_, fun u => ?_⟩
    · rw [map_smul]
      change t • (hum τ w).rates = 0
      rw [hw.rates, smul_zero]
    · have hd := (τ.tip.lin_dcenter u ha (ho u)).map_smul t (hum τ w).tip
      rw [map_smul, map_smul, map_smul, hd, WOp.mul_smul, ← smul_add]
      exact (hw.high u).smul _

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Device]

class PureChannel : Prop where
  clear [Scale] {z : Hy Plate} : AlivePlate z →
    Ev (ClearTake (take z) (rollT (ticket z)))

theorem makePure [PureChannel] : Pure where
  ward hz := (PureChannel.clear hz).mono fun h w hw => ⟨(h w hw).rates, (h w hw).high⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.makePure

theorem shadow_zero [Screen] [Playback] [Plant] [PlayKey] [PureChannel] [Scale]
    {z : Hy Plate} (hz : AlivePlate z) (period : Ev ((take z).P = cal.P))
    (t : Hy ℝ) (w : Hy EndW) (hw : Glint w) :
    Ev ((shadow z t w).1 = 0) := by
  filter_upwards [PureChannel.clear hz, hw, shadow_score period] with _ h hw e
  rw [e]
  exact (h _ (by rw [← Frame.Rates.move_glint, show WOp.glint turf.a w = w from hw])).zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play
