module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong

/-!
# Setting tools

Part of the flight construction (PRS III–IV).
We construct through rays at a pair of arenas (Basic, before testing
nonfocusing).

* Elementary consequences and canonicity for a pair of arenas.
* Ring crossings near the overlap are unambiguous and transverse.
  From inside the sheet these are reached on the home branch.
* Strong convergence, including these crossings.
* On the ring the swap is a conformal change; thus the away branch
  matches the home branch all through the overlap, and likewise has
  strong convergence; then it reaches the opposite past end.
* Time translation and scaling of the constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open Stab.Port Geometry Cyl
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Expression-first convenience. -/
@[elab_without_expected_type]
theorem Extensions.ContDiffAt.andThenCd
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ∞ω} {x : E} {f : E → F} (h : ContDiffAt ℝ k f x)
    {g : F → G} (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun x => g (f x)) x := hg.comp x h

namespace Flight

/-- Closed chamber. -/
def disk : Set (V 4) := {z | rad (sp z) ≤ radius}

/-- Region for finite-window comparisons. -/
def wide : Set (V 4) := {z | rad (sp z) < 0.14}

@[simp] theorem tx_mem_disk {s : ℝ} {x : V 3} : tx s x ∈ disk ↔ rad x ≤ radius := by simp [disk]

theorem radius_lt : radius < 0.14 := by norm_num [radius]
theorem disk_subset : disk ⊆ wide := fun _ hz => lt_of_le_of_lt hz radius_lt

theorem shell_eq_disk : shell 0 radius = disk := by
  ext; simp [shell, disk, rad_nonneg]

theorem unique_sheet {m : Met} {P ξ : ℝ} {h h' : Sheet}
    (ha : h.Arena m P radius ξ) (hv : h'.Valid m)
    (hi : ∀ s x, h'.r s x ≤ radius) : h = h' := by
  apply ha.setting.valid.canonical.ext hv.canonical
  intro s x hx
  have ht := ha.only s (h'.phase s x) (fun t => ⟨hv.lives s x t, fun u _ => by
    rw [shell_eq_disk, tx_mem_disk]
    change rad (pRay m s (h'.phase s x) u).1 ≤ _
    rw [hv.invariant, hv.rad_phase]
    exact hi ..⟩)
  rwa [normed_eq (hv.unit s x), Sheet.defect, hv.state_phase, hv.angle_phase, angle_eq hx,
    sub_eq_zero, eq_comm] at ht

theorem canonical_sheet {g : Fabric} {b : Bool} {P ξ : ℝ} {h : Sheet}
    (ha : h.Arena (shrink b g) P radius ξ) : sheet g b = h := by
  unfold sheet
  obtain ⟨_, _, hv⟩ := Classical.epsilon_spec (p := fun h : Sheet =>
    ∃ Q η, h.Arena (shrink b g) Q radius η) ⟨h, _, _, ha⟩
  exact unique_sheet hv ha.setting.valid (fun _ _ => (ha.setting.inside ..).2.le)

theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity

theorem cap_anti : Antitone cap :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (by gcongr)

variable {p q : ℕ} {h : Sheet} {m : Met}

theorem per_int {E : Type*} {f : ℝ → E} (hf : Function.Periodic f (shift p)) (k : ℤ) :
    Function.Periodic f (shift (k*p)) := by rw [shift_mul, ← zsmul_eq_mul]; exact hf.zsmul k

theorem per_dvd {E : Type*} {f : ℝ → E} (hf : Function.Periodic f (shift p)) (hd : p ∣ q) :
    Function.Periodic f (shift q) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.cast_mul, mul_comm]
  exact per_int hf k

theorem repeat_dvd (hp : h.Periodic m (shift p)) (hq : 0 < q) (hd : p ∣ q) :
    h.Periodic m (shift q) :=
  ⟨shift_pos (Int.natCast_pos.mpr hq),
    by simpa using per_dvd (regionShift_periodic hp.metric) hd 0,
    by simpa [Sheet.shift_zero] using per_dvd (shift_periodic hp.sheet) hd 0⟩

end Flight

open Flight

namespace Course

namespace Basic

variable {n p : ℕ} {g : Fabric} (H : Basic n p g)
include H

theorem larger {m q} (hm : m ≤ n) (hq : 0 < q) (hd : p ∣ q) : Basic m q g :=
  { H with
    pos := hq
    echo := H.echo.of_dvd hd
    arena b := (H.arena b).imp fun _ ⟨h, ha⟩ =>
      ⟨h.trans_le (cap_anti hm),
       ⟨{ ha.setting with periodic := repeat_dvd ha.setting.periodic hq hd }, ha.gentle, ha.only⟩⟩ }

/-- Select a rate witness. -/
def pace (b : Bool) : ℝ := (H.arena b).choose

theorem pace_lt (b : Bool) : H.pace b < cap n := (H.arena b).choose_spec.1

theorem ha (b : Bool) : (sheet g b).Arena (shrink b g) (shift p) radius (H.pace b) :=
  (H.arena b).choose_spec.2

theorem pace_pos (b : Bool) : 0 < H.pace b := (H.ha b).gentle.pos

theorem valid (b : Bool) : (sheet g b).Valid (shrink b g) := (H.ha b).setting.valid

theorem per (b : Bool) : (sheet g b).Periodic (shrink b g) (shift p) :=
  (H.ha b).setting.periodic

theorem eq_valid {b : Bool} {h : Sheet} (hv : h.Valid (shrink b g))
    (hi : ∀ s x, h.r s x ≤ radius) : sheet g b = h :=
  unique_sheet (H.ha b) hv hi

theorem eq_poles [RayAPI] {b : Bool} {a z : ℝ → V 3} (h : Poles g b p a z) :
    src g b = a ∧ sink g b = z := by
  have ha : ∃ q, 0 < q ∧ ∃ r, Poles g b q (src g b) r :=
    Classical.epsilon_spec (p := fun a => ∃ q, 0 < q ∧ ∃ r, Poles g b q a r) ⟨a, p, H.pos, z, h⟩
  have hz : ∃ q, 0 < q ∧ ∃ l, Poles g b q l (sink g b) :=
    Classical.epsilon_spec (p := fun z => ∃ q, 0 < q ∧ ∃ l, Poles g b q l z) ⟨z, p, H.pos, a, h⟩
  obtain ⟨_, _, _, ha⟩ := ha
  obtain ⟨_, _, _, hz⟩ := hz
  exact ⟨(h.ns.unique (H.valid b) (H.per b) (by simp) ha.ns).1,
    (h.ns.unique (H.valid b) (H.per b) (by simp) hz.ns).2⟩

end Basic

theorem Bare.larger {n p : ℕ} {g : Fabric} (H : Bare n p g) {m q} (hm : m ≤ n)
    (hq : 0 < q) (hd : p ∣ q) : Bare m q g :=
  ⟨H.toBasic.larger hm hq hd, H.track⟩

theorem larger {n p : ℕ} {g : Fabric} (H : Course n p g) {m q} (hm : m ≤ n)
    (hq : 0 < q) (hd : p ∣ q) : Course m q g :=
  ⟨H.toBare.larger hm hq hd, fun b => ⟨(H.poles b).ns,
    per_dvd (H.poles b).q_period hd, per_dvd (H.poles b).r_period hd⟩⟩

end Course

/-! ## Ring crossings

In a collar wider than the overlap, all rays cross strictly toward increasing
radius. We use `Lives` in this argument, not needing to check confinement in
the disk up to a proposed crossing.
-/

namespace Flight

abbrev collar := Icc enter radius
abbrev belt := Icc (0.112 : ℝ) 0.14

/-- Radius. -/
def rpos (z : V 4) : ℝ := rad (sp z)

@[simp] theorem rpos_tx (s : ℝ) (x : V 3) : rpos (tx s x) = rad x := by simp [rpos]

theorem continuous_rpos : Continuous rpos :=
  continuous_rad.comp (spCLM 3).continuous

theorem cd_rpos {z : V 4} {k : ℕ∞ω} (hr : 0 < rpos z) : ContDiffAt ℝ k rpos z :=
  (contDiffAt_rad (rad_pos_iff.mp hr)).comp _ (spCLM 3).contDiff.contDiffAt

theorem wide_open : IsOpen wide := isOpen_lt continuous_rpos continuous_const

theorem small_enter : 0.11 < enter := lt_trans (by norm_num) enter_range.1

theorem enter_lt : enter < radius := enter_range.2.trans (by norm_num [radius])

theorem enter_mem : enter ∈ collar := left_mem_Icc.mpr enter_lt.le
theorem radius_mem : radius ∈ collar := right_mem_Icc.mpr enter_lt.le

theorem belt_pos {r} (hr : r ∈ belt) : 0 < r := lt_of_lt_of_le (by norm_num) hr.1

theorem belt_radius : radius ∈ belt := by constructor <;> norm_num [radius]
theorem belt_top : 0.14 ∈ belt := by constructor <;> norm_num

theorem collar_belt : collar ⊆ belt :=
  Icc_subset_Icc enter_range.1.le radius_lt.le

theorem belt_mem_nhds {r} (hr : r ∈ collar) : belt ∈ 𝓝 r :=
  Icc_mem_nhds (enter_range.1.trans_le hr.1) (hr.2.trans_lt radius_lt)

theorem collar_pos {r} (hr : r ∈ collar) : 0 < r := belt_pos (collar_belt hr)

theorem invR_mem {r} (hr : r ∈ collar) : invR r ∈ collar := by
  have nn : (0 : ℝ) ≤ 0.125^2 := sq_nonneg _
  refine ⟨div_le_div_of_nonneg_left nn (collar_pos hr) hr.2, le_trans ?_ invR_enter.le⟩
  exact div_le_div_of_nonneg_left nn (collar_pos enter_mem) hr.1

variable {n p : ℕ} {g : Fabric} {b : Bool} {u : Sky} {r s t : ℝ}

abbrev runs (g : Fabric) (b : Bool) (u : Sky) := u.LivesTo (shrink b g)

abbrev goes (g : Fabric) (b : Bool) (u : Sky) := u.ThroughTo (shrink b g) disk

theorem goes_shell (h : goes g b u t) :
    Through (shrink b g) (shell 0 radius) u.t u.phase t := shell_eq_disk.symm ▸ h

theorem runs_between (hs : runs g b u s) (ht : runs g b u t)
    {v} (hv : v ∈ uIcc s t) : runs g b u v := by
  rcases uIcc_subset_uIcc_union_uIcc (b := u.t) hv with h | h
  · exact hs.sub ((uIcc_comm s u.t) ▸ h)
  · exact ht.sub h

@[simp] theorem home_self (g : Fabric) (b : Bool) (u : Sky) : home g b u u.t = u :=
  Sky.atTime_self ..

theorem continuousAt_rad_home (ht : runs g b u t) :
    ContinuousAt (fun v => rpos (home g b u v).1) t :=
  continuous_rpos.continuousAt.comp ht.base_deriv.continuousAt

theorem rise (H : Base (face b g)) (ht : runs g b u t)
    (hr : rpos (home g b u t).1 ∈ belt) :
    0 < deriv (fun v => rpos (home g b u v).1) t := by
  have hd := ((cd_rpos (k := 1) (belt_pos hr)).differentiableAt one_ne_zero).hasFDerivAt
  have e := hd.comp_hasDerivAt t (f := fun v => (home g b u v).1) ht.base_deriv
  exact lt_of_lt_of_eq (H.rad_i hr _ (tang_causal ht.finish.1.sliced ht.finish.2)
    (fun e => one_ne_zero (congrFun e 0))) e.deriv.symm

theorem after (H : Base (face b g)) (hr : r ∈ belt)
    (hs : runs g b u s) (ht : runs g b u t) (hst : s < t)
    (h : r ≤ rpos (home g b u s).1) : r < rpos (home g b u t).1 := by
  have hrun (v) (hv : v ∈ Icc s t) : runs g b u v :=
    runs_between hs ht (mem_uIcc_of_le hv.1 hv.2)
  have hc (v) (hv : v ∈ Icc s t) := (continuousAt_rad_home (hrun v hv)).sub_const r
  apply sub_pos.mp
  refine propagate_simple (f := fun v => rpos (home g b u v).1 - r) hst
    (fun v hv h => (hc v hv).eventually (gt_mem_nhds h))
    (fun v hv h => (hc v hv).eventually (lt_mem_nhds h)) (fun v hv h => ?_) (sub_nonneg.mpr h)
  rw [deriv_sub_const]
  exact rise H (hrun v hv) (by rwa [sub_eq_zero.mp h])

theorem confined (H : Base (face b g)) (hr : r ∈ belt)
    (ht : runs g b u t) (hu : rpos u.1 ≤ r) (he : rpos (home g b u t).1 ≤ r) :
    Through (shrink b g) {x | rpos x ≤ r} u.t u.phase t := by
  have aux {x y} (hx : runs g b u x) (hy : runs g b u y) (hle : x ≤ y)
      (h : rpos (home g b u y).1 ≤ r) : rpos (home g b u x).1 ≤ r :=
    hle.eq_or_lt.elim (fun e => e ▸ h)
      (fun hlt => le_of_not_gt fun ha => h.not_gt (after H hr hx hy hlt ha.le))
  refine ⟨ht, fun v hv => ?_⟩
  rcases mem_uIcc.mp hv with h | h
  · exact aux (ht.sub hv) ht h.2 he
  · exact aux (ht.sub hv) (ht.sub left_mem_uIcc) h.2 (by rwa [home_self])

/-- Ray crosses the belt at the given time. -/
structure Passed (g : Fabric) (b : Bool) (u : Sky) (r t : ℝ) : Prop where
  base : Base (face b g)
  start : rpos u.1 ≤ 0.14
  mem : r ∈ belt
  run : runs g b u t
  rad : rpos (home g b u t).1 = r

namespace Passed
variable (h : Passed g b u r t)
include h

theorem transverse : 0 < deriv (fun v => rpos (home g b u v).1) t :=
  rise h.base h.run (by rw [h.rad]; exact h.mem)

theorem le (hs : runs g b u s) : rpos (home g b u s).1 ≤ r ↔ s ≤ t := by
  constructor
  · exact fun ha => le_of_not_gt fun hlt => ha.not_gt (after h.base h.mem h.run hs hlt h.rad.ge)
  · intro hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact h.rad.le
    exact le_of_not_gt fun ha => h.rad.le.not_gt (after h.base h.mem hs h.run hlt ha.le)

theorem lt (hs : runs g b u s) : rpos (home g b u s).1 < r ↔ s < t :=
  ⟨fun ha => ((h.le hs).mp ha.le).lt_of_ne (fun e => ha.ne (e ▸ h.rad)),
   fun hlt => lt_of_not_ge fun ha => h.rad.le.not_gt (after h.base h.mem hs h.run hlt ha)⟩

theorem eq (hs : runs g b u s) : rpos (home g b u s).1 = r ↔ s = t := by
  rw [le_antisymm_iff, h.le hs, ← not_lt (b := r), h.lt hs, not_lt, ← le_antisymm_iff]

theorem through (hu : rpos u.1 ≤ radius) (hr : r ≤ radius) : goes g b u t :=
  confined h.base belt_radius h.run hu (h.rad.trans_le hr)

theorem pass_eq : pass g b u r = t := by
  have ht := confined h.base belt_top h.run h.start (h.rad.trans_le h.mem.2)
  have hs := Classical.epsilon_spec (p := fun s =>
    Through (shrink b g) {x | rpos x ≤ 0.14} u.t u.phase s ∧
    rpos (home g b u s).1 = r) ⟨t, ht, h.rad⟩
  exact (h.eq hs.1.lives).mp hs.2

end Passed

/-- Eligible starting sky for flights (shrinking). -/
structure Start (n p : ℕ) (g : Fabric) (b : Bool) (u : Sky) : Prop
    extends Course.Basic n p g where
  inside : (sheet g b).gap u.1 < 0
  ne : u.2 ≠ 0

end Flight

namespace Course.Basic
variable {n p : ℕ} {g : Fabric} (H : Basic n p g) {b : Bool}
include H

theorem small_of_gap {z} (hz : (sheet g b).gap z ≤ 0) : rpos z < 0.11 :=
  (sub_nonpos.mp hz).trans_lt (H.small ..)

theorem facing (b : Bool) (s x) : 0 < (sheet g b).facing s x :=
  (H.ha b).setting.facing ..

theorem sliced {z} (hz : z ∈ disk) : Sliced (shrink b g z) :=
  (H.base b).sliced_i (le_trans hz radius_lt.le)

theorem past [BasinAPI] {u : Sky} (hd : u.1 ∈ disk) (hne : u.2 ≠ 0) {t} (ht : t ≤ u.t) :
    goes g b u t := by
  unfold goes
  rw [← shell_eq_disk]
  exact (H.ha b).through_past (e := u.phase) hd hne _ ht

end Course.Basic

namespace Flight.Start
variable {n p : ℕ} {g : Fabric} {b : Bool} {u : Sky} {r s t : ℝ}
variable (H : Start n p g b u)
include H

theorem small_launch : rpos u.1 < 0.11 := H.small_of_gap H.inside.le

theorem small_belt (hr : r ∈ belt) : rpos u.1 < r :=
  H.small_launch.trans (lt_of_lt_of_le (by norm_num) hr.1)

theorem hd : u.1 ∈ disk := (H.small_belt belt_radius).le
theorem hw : rpos u.1 ≤ 0.14 := (H.small_belt belt_top).le

theorem defect_ne : (sheet g b).defect u.t (normed u.phase) ≠ 0 := by
  intro h
  have e := (sheet g b).defect_fst u.t (normed u.phase)
  rw [h, normed_fst, show tx u.t u.phase.1 = _ from tx_sp u.1] at e
  exact H.inside.ne e.symm

variable [BasinAPI]

theorem goes_past (ht : t ≤ u.t) : goes g b u t := H.past H.hd H.ne ht

theorem run : runs g b u u.t := (H.goes_past le_rfl).lives

theorem crossed (hr : r ∈ collar) : Passed g b u r (pass g b u r) := by
  obtain ⟨T, hT, hth, hrad, -⟩ := (H.ha b).escape (e := u.phase) H.hd H.ne H.defect_ne
  have hl : rpos (home g b u u.t).1 ≤ r :=
    by rw [home_self]; exact (H.small_belt (collar_belt hr)).le
  have hu : r ≤ rpos (home g b u T).1 :=
    hr.2.trans_eq (by simpa [home, Sky.atTime, Sky.ofPhase] using hrad.symm)
  have hm {t} (ht : t ∈ Icc u.t T) := (hth.sub (mem_uIcc_of_le ht.1 ht.2)).lives
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hT
    (f := fun t => rpos (home g b u t).1)
    (fun _ ht => (continuousAt_rad_home (hm ht)).continuousWithinAt) ⟨hl, hu⟩
  have hp : Passed g b u r t := ⟨H.base b, H.hw, collar_belt hr, hm ht, e⟩
  rwa [hp.pass_eq]

theorem lt_pass (hr : r ∈ collar) : u.t < pass g b u r :=
  ((H.crossed hr).lt H.run).mp (by rw [home_self]; exact H.small_belt (collar_belt hr))

theorem pass_le (hr : r ∈ collar) : pass g b u r ≤ pass g b u radius :=
  ((H.crossed radius_mem).le (H.crossed hr).run).mp ((H.crossed hr).rad.trans_le hr.2)

theorem home_iff : goes g b u t ↔ t ≤ pass g b u radius := by
  have hend := H.crossed radius_mem
  refine ⟨fun h => (hend.le h.lives).mp h.finish, fun ht => ?_⟩
  rcases le_total t u.t with he | he
  · exact H.goes_past he
  exact (hend.through H.hd le_rfl).sub (mem_uIcc_of_le he ht)

theorem past_inside (ht : t ≤ u.t) : (sheet g b).gap (home g b u t).1 < 0 := by
  have hh := ((H.ha b).hit_spec (s := u.t) (e := u.phase)
    (by simpa [Sky.t, Sky.phase, tx_sp] using H.inside) H.ne)
  exact (hh.2.2.2.2 t (goes_shell (H.goes_past ht))).1 (ht.trans_lt hh.1)

end Flight.Start

/-! ## Strong convergence of pass -/

namespace Flight
open Ultra

/-- Enough for finite-window convergence, with C^(k+1) metric comparison. -/
structure Strong (k : ℕ) (f : Hy Fabric) (g : Fabric) : Prop where
  one : 1 ≤ k
  target : Ev (∀ b, Base (face b f))
  metric (b) : TendsCOn (k+1 : ℕ) uf (fun _ => shrink b f) (shrink b g) wide

namespace Strong

variable {g : Fabric} {b : Bool} {u : Sky} {r t : ℝ}
variable {f : Hy Fabric} {k : ℕ} (H : Strong k f g)
include H

theorem reg (b) {z} (hz : z ∈ wide) :
    ∀ᶠ y in uf ×ˢ 𝓝 z, Regular (shrink b (@f y.1)) y.2 := by
  have hk : (2 : ℕ∞ω) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.add_le_add_right H.one 1
  filter_upwards [(H.metric b z hz).eventually_contDiffAt hk (by decide),
    tendsto_fst.eventually H.target, tendsto_snd.eventually (wide_open.eventually_mem hz)]
      with y h ht hy
  exact ⟨h, (wide_open.eventually_mem hy).mono (fun _ h => (ht b).sliced_i (le_of_lt h))⟩

theorem follows (ht : goes g b u t) :
    TendsCAt k uf (fun _ (p : Sky × ℝ) => home f b p.1 p.2)
        (fun p => home g b p.1 p.2) (u, t) ∧
    ∀ᶠ y in uf ×ˢ 𝓝 (u, t), runs (@f y.1) b y.2.1 y.2.2 := by
  have hk : (1 : ℕ∞ω) ≤ k := by exact_mod_cast H.one
  have hv := H.metric b
  rw [Nat.cast_add, Nat.cast_one] at hv
  obtain ⟨hc, hl⟩ := ht.lives.tends hk (by simp)
    (fun _ hx => hv _ (disk_subset (ht.mem _ hx))) (fun _ hx => H.reg b (disk_subset (ht.mem _ hx)))
  have cd : ContDiffAt ℝ k (fun p : Sky × ℝ => (p.1.t, p.1.phase, p.2)) (u, t) := by
    exact ((Sky.cd_t.comp contDiff_fst).prodMk
      ((Sky.cd_phase.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
  constructor
  · exact (tendsCAt_snd.prodMk (cd.tendsCAt.andThen hc)).andThen
      Sky.cd_ofPhase.contDiffAt.tendsCAt
  · exact (tendsto_fst.prodMk (cd.continuousAt.tendsto.comp tendsto_snd)).eventually hl

theorem homeC (ht : goes g b u t) :
    TendsCAt k uf (fun _ (p : Sky × ℝ) => home f b p.1 p.2)
        (fun p => home g b p.1 p.2) (u, t) :=
  (H.follows ht).1

end Strong

theorem invertible_of_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →L[ℝ] E} (h : ∀ x, L x = 0 → x = 0) :
    L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  exact ⟨(LinearEquiv.ofBijective _
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩

theorem simple_inv {f : ℝ → ℝ} {t : ℝ} (h : deriv f t ≠ 0) :
    (fderiv ℝ f t).IsInvertible := by
  refine invertible_of_ker (fun x e => ?_)
  have : x • deriv f t = 0 := by rw [deriv, ← map_smul]; simpa using e
  exact (smul_eq_zero.mp this).resolve_right h

theorem Strong.passC [BasinAPI]
    {f : Hy Fabric} {g : Fabric} {b : Bool} {u : Sky}
    {r : ℝ} {k n p : ℕ} (H : Strong k f g) (hs : Start n p g b u) (hr : r ∈ collar) :
    TendsCAt k uf (fun _ (p : Sky × ℝ) => pass f b p.1 p.2)
      (fun p => pass g b p.1 p.2) (u, r) := by
  have hp := hs.crossed hr
  obtain ⟨hc, hl⟩ := H.follows (hp.through hs.hd hr.2)
  let R (g : Fabric) (x : (Sky × ℝ) × ℝ) :=
    rpos (home g b x.1.1 x.2).1 - x.1.2
  have cd := cd_rpos (k := k) ((collar_pos hr).trans_eq hp.rad.symm)
  have hm : TendsCAt k uf (fun _ => R f) (R g) ((u, r), pass g b u r) :=
    (((tendsCAt_fst (p := ((u, r), pass g b u r))).fst.prodMk tendsCAt_snd).andThen
      (hc.fst.andThen cd.tendsCAt)).sub tendsCAt_fst.snd
  have hz : (fderiv ℝ (fun t => R g ((u, r), t)) (pass g b u r)).IsInvertible :=
    simple_inv (by simpa only [R, deriv_sub_const] using hp.transverse.ne')
  obtain ⟨w, w₀, hw, he, hf, hg, -⟩ :=
    hm.exists_implicit (by exact_mod_cast H.one) (sub_eq_zero.mpr hp.rad) hz
  have hstart : ∀ᶠ x : Sky × ℝ in 𝓝 (u, r), rpos x.1.1 ≤ 0.14 ∧ x.2 ∈ belt := by
    have hm := continuous_rpos.comp continuous_fst.fst
      (X := Sky × ℝ)
    exact ((hm.tendsto (u, r)).eventually (ge_mem_nhds (hs.small_belt belt_top))).and
      ((continuous_snd.tendsto (u, r)) (belt_mem_nhds hr))
  refine hw.congr ?_ ?_
  · have ht := hw.tendsto
    rw [he] at ht
    have hl' := (tendsto_fst.prodMk
      (((continuous_fst.tendsto (u, r)).comp tendsto_snd).prodMk_nhds ht)).eventually hl
    filter_upwards [tendsto_fst.eventually H.target, tendsto_snd.eventually hstart,
      hl', hf] with y h hs hl he
    exact (Passed.pass_eq ⟨h b, hs.1, hs.2, hl, sub_eq_zero.mp he⟩).symm
  · have ht := hw.contDiffAt.continuousAt.tendsto
    rw [he] at ht
    filter_upwards [hstart, ((continuous_fst.tendsto _).prodMk_nhds ht).eventually
      hp.run.eventually, hg] with x hx hl he
    exact (Passed.pass_eq ⟨hp.base, hx.1, hx.2, hl, sub_eq_zero.mp he⟩).symm

theorem finite_le (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem shrinkC {g : Fabric} {f : Hy Fabric} {k : ℕ}
    (h : TendsCOn k uf (fun _ => f) g X) (b) (z) :
    TendsCAt k uf (fun _ => shrink b f) (shrink b g) z :=
  tendsCOn_back (finite_le k) (tendsCOn_face (finite_le k) h b) .i z trivial

theorem cd_shrink {g : Fabric} {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : IsCd k g) (b) : ContDiff ℝ k (shrink b g) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    contDiffAt_back hk (contDiffAt_face hk (place_ne _ z) (h.contDiffAt (into_ne b z)))

end Flight

namespace Course.Basic
variable {n p} {g} (H : Basic n p g)
include H

theorem cd5 (b) : ContDiff ℝ 5 (shrink b g) := cd_shrink (by decide) H.cd b

theorem reg {z} (b : Bool) (hz : z ∈ wide) : Regular (shrink b g) z :=
  ⟨((H.cd5 b).of_le (by decide)).contDiffAt,
   (wide_open.eventually_mem hz).mono (fun _ h => (H.base b).sliced_i (le_of_lt h))⟩

theorem strong {k : ℕ} (hk : 1 ≤ k) (hc : IsCd (k+1 : ℕ) g) :
    Strong k g g :=
  ⟨hk, Eventually.of_forall fun _ => H.base,
   fun b _ _ => (cd_shrink (finite_le _) hc b).contDiffAt.tendsCAt⟩

theorem static : Strong 4 g g := H.strong (by decide) H.cd

end Course.Basic

/-! ## Swap chart -/

namespace Flight
variable {z : V 4}

theorem swap_near (hz : rpos z ∈ collar) : swap.f =ᶠ[𝓝 z] across := by
  filter_upwards [(continuous_rpos.tendsto z) (belt_mem_nhds hz)] with x hx
  rw [across_collar ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩]
  simp only [swap, invR, div_div, sq]

theorem collar_ne (hz : rpos z ∈ collar) : sp z ≠ 0 := rad_pos_iff.mp (collar_pos hz)

theorem swap_into_near (b : Bool) (hz : rpos z ∈ collar) :
    ∀ᶠ x in 𝓝 z, into (!b) (swap.f x) = into b x := by
  filter_upwards [swap_near hz, continuous_sp.continuousAt.eventually_ne (collar_ne hz)]
    with x e hx
  rw [e]; exact into_other b hx

theorem swap_rpos (hz : rpos z ∈ collar) : rpos (swap.f z) = invR (rpos z) := by
  rw [(swap_near hz).self_of_nhds]
  have hh := collar_belt hz
  exact rad_across_collar ⟨le_trans (by norm_num) hh.1, hh.2.trans (by norm_num)⟩

theorem swap_mem (hz : rpos z ∈ collar) : rpos (swap.f z) ∈ collar :=
  swap_rpos hz ▸ invR_mem hz

theorem cd_swap (hz : rpos z ∈ collar) : ContDiffAt ℝ ∞ swap.f z :=
  (contDiffAt_across (collar_ne hz)).congr_of_eventuallyEq (swap_near hz)

theorem swap_twice (hz : rpos z ∈ collar) :
    ∀ᶠ x in 𝓝 z, swap.f (swap.f x) = x := by
  filter_upwards [swap_into_near false hz,
    (cd_swap hz).continuousAt.eventually (swap_into_near true (swap_mem hz))]
    with x h h'
  exact into_injective false (h'.trans h)

theorem swap_metric (g : Fabric) (b : Bool) (hz : rpos z ∈ collar) :
    shrink b g =ᶠ[𝓝 z] swap.metric (shrink (!b) g) := by
  filter_upwards [eventually_eventually_nhds.mpr (swap_near hz),
    continuous_sp.continuousAt.eventually_ne (collar_ne hz)] with x e hx
  change swap.f =ᶠ[𝓝 x] across at e
  have ew : Real.exp (2 * (x 0 - swap.f x 0)) = swap.w x ^ 2 := by
    simp [swap, two_mul, Real.exp_add, sq]
  unfold shrink Change.metric Change.frame Change.jac
  rw [gi_across b g hx, ← e.jacmat_eq, ← e.self_of_nhds, pull_smul, ew]

end Flight

theorem Course.Basic.swapAt {g : Fabric} {n p} (H : Basic n p g)
    (b : Bool) {z : V 4} (hz : rpos z ∈ collar) :
    swap.At (shrink b g) (shrink (!b) g) z := by
  refine ⟨H.reg b (disk_subset hz.2), H.reg _ (disk_subset (swap_mem hz).2),
    (cd_swap hz).of_le (by decide), ?_, Real.exp_pos _, by norm_num [swap],
    swap_metric g b hz, ?_⟩
  · exact (((contDiffAt_rI (collar_ne hz)).comp _ contDiff_sp.contDiffAt).exp).of_le (by decide)
  obtain ⟨v, hv⟩ := (H.sliced (b := b) hz.2).good.exists_time
  refine ⟨v, hv, ?_⟩
  unfold shrink at hv
  rw [← (H.base b).ori_i (collar_belt hz).2, ori_across b g (collar_ne hz),
    Cone.scale_time, Cone.pull_time, Cone.reverse_time, ← (swap_near hz).jacmat_eq,
    ← (swap_near hz).self_of_nhds, (H.base _).ori_i (collar_belt (swap_mem hz)).2,
    Cone.ofSlice_time] at hv
  simpa only [Change.jac, Pi.neg_apply, show swap.σ = -1 from rfl, neg_one_mul] using hv.2

namespace Flight

theorem swap_angular {z} (hz : rpos z ∈ collar) (s : ℝ) {v : V 3} (h : sp z ⬝ᵥ v = 0) :
    swap.jac z *ᵥ tx s v = tx s ((invR (rpos z) / rpos z) • v) := by
  obtain ⟨c, rfl, hc⟩ := Bichar.exists_curve z (tx s v)
  have hr := (collar_pos hz).ne'
  have hs : HasDerivAt (fun t => sp (c t)) v 0 := by
    rw [← sp_tx s v]; exact (spCLM 3).hasFDerivAt.comp_hasDerivAt _ hc
  have hd := (differentiableAt_rad (collar_ne hz)).hasFDerivAt.comp_hasDerivAt _ hs
  rw [fderiv_rad (collar_ne hz), dir, smul_dotProduct, h, smul_zero] at hd
  have ht : HasDerivAt (fun t => c t 0) s 0 :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hc
  rw [Change.jac, jacmat_mulVec]
  apply ((cd_swap hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hc |>.unique
  have log := ((hd.const_mul 8).log (mul_ne_zero (by norm_num) hr)).const_mul 100
  have q := ((hasDerivAt_const _ ((0.125:ℝ)^2)).div hd hr).div hd hr
  simpa only [mul_zero, zero_mul, zero_div, sub_zero, zero_smul, add_zero]
    using! (ht.sub log).tx (q.smul hs)

def onSky (C : Change) (m : Met) (u : Sky) : Sky :=
  (C.f u.1, C.push m u.1 u.2)

section
variable [ChangeAPI] {C : Change} {l m : Met} {u : Sky}

theorem map_negative (ha : C.At l m u.1) (hs : C.σ = -1) :
    (C.jac u.1)ᵀ *ᵥ (onSky C l u).cov m = -u.cov l := by
  have h := ha.wav_back (C.push l u.1 u.2)
  rw [ha.back_push, hs, neg_one_smul] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

theorem push_dot (ha : C.At l m u.1) (hs : C.σ = -1) (v : V 4) :
    (onSky C l u).cov m ⬝ᵥ C.jac u.1 *ᵥ v = -(u.cov l ⬝ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, map_negative ha hs, neg_dotProduct]

omit [ChangeAPI] in
theorem onSky_pack (C : Change) (l : Met) (u : Sky) :
    ((onSky C l u).t, (onSky C l u).phase) =
      (C.time u.1, C.phase l u.t u.phase) := by rw [Change.phase, Sky.tx_phase]; rfl

theorem onSky_ray {D : Set (V 4)} {t}
    (ht : u.ThroughTo l D t) (ha : ∀ z ∈ D, C.At l m z) :
    (onSky C l u).ThroughTo m (C.f '' D) (onSky C l (u.atTime l t)).t ∧
    (onSky C l u).atTime m (onSky C l (u.atTime l t)).t = onSky C l (u.atTime l t) := by
  have hm := ht.raw.map ha
  have he := ht.raw.ray_map ha
  rw [Sky.tx_phase] at hm he
  have pe (x) := (Prod.mk.inj (onSky_pack C l x)).2
  constructor
  · rw [Sky.ThroughTo, pe]
    exact hm
  refine Sky.ext_t rfl ?_
  rw [Sky.phase_atTime, pe, pe, Sky.phase_atTime]
  exact he

open Ultra in
theorem tendsOnSky {k : ℕ} (ha : C.At l m u.1) (hc : ContDiffAt ℝ (k+1 : ℕ) C.f u.1)
    (hu : u.2 ≠ 0) {f : Hy Met} (hf : TendsCAt k uf (fun _ => f) l u.1) :
    TendsCAt k uf (fun _ => onSky C f) (onSky C l) u := by
  have cd : ContDiffAt ℝ k (fun x : Sky × Mat 4 4 => onSky C (fun _ => x.2) x.1)
      (u, l u.1) := by
    rw [Nat.cast_add, Nat.cast_one] at hc
    let x := (u, l u.1)
    have a := contDiffAt_fst (p := x) (𝕜 := ℝ) (n := k)
    have hw : ContDiffAt ℝ k (fun x : Sky × Mat 4 4 => wav x.2 x.1.2) x :=
      (cd_wav ha.source.sliced hu).comp (f := fun x => (x.2, x.1.2)) x
        (contDiffAt_snd.prodMk a.snd)
    have hj := ((hc.jacmat le_rfl).matrix_inv ha.jac_unit.ne_zero).matrix_transpose.comp x a.fst
    exact ((hc.of_le le_self_add).comp x a.fst).prodMk
      ((spCLM 3).contDiff.contDiffAt.comp x
        ((contDiffAt_const (c := C.σ)).smul (hj.matrix_mulVec hw)))
  exact (tendsCAt_id.prodMk (tendsCAt_fst.andThen hf)).andThen cd.tendsCAt

end

end Flight

namespace Course.Basic
variable {n p : ℕ} {g : Fabric} (H : Basic n p g)
  {b : Bool} {u : Sky} [ChangeAPI]
include H

theorem law (hz : rpos u.1 ∈ collar) : AcrossLaw g b u := by
  have h := H.swapAt b hz
  refine ⟨h, map_negative h rfl, ?_, swap_angular hz, swap_rpos hz, ?_⟩
  · have e := push_dot h rfl (tx 1 0)
    rw [swap_angular hz _ (dotProduct_zero _), smul_zero] at e
    simpa only [dot_tx, dotProduct_zero, mul_one, add_zero] using! e
  · simp only [acrossSky, swap, sp_tx]
    exact dir_smul (div_pos (collar_pos (invR_mem hz)) (collar_pos hz)) _

theorem across_twice (hz : rpos u.1 ∈ collar) :
    acrossSky g (!b) (acrossSky g b u) = u := by
  have h := H.swapAt b hz
  have e := h.push_inverse ((cd_swap (swap_mem hz)).of_le (by decide)) (swap_twice hz)
  exact Prod.ext (swap_twice hz).self_of_nhds
    ((congrFun e _).trans (h.back_push u.2))

end Course.Basic

/-! ## Away branch -/

namespace Flight.Start
variable [BasinAPI] {n p : ℕ} {g : Fabric} {b : Bool} {u : Sky} {r t : ℝ}
variable (H : Start n p g b u)
include H

theorem at_collar (hr : r ∈ collar) :
    rpos (home g b u (pass g b u r)).1 ∈ collar :=
  (H.crossed hr).rad.symm ▸ hr

theorem seat_rad : rpos (seat g b u).1 = radius :=
  (swap_rpos (H.at_collar enter_mem)).trans (by rw [(H.crossed enter_mem).rad, invR_enter])

theorem ring (hr : r ∈ collar) :
    (home g b u (pass g b u enter)).ThroughTo (shrink b g) {z | rpos z ∈ collar}
      (pass g b u r) := by
  have hs := H.crossed enter_mem
  have ht := H.crossed hr
  have he := (ht.le hs.run).mp (hs.rad.trans_le hr.1)
  refine Sky.throughTo_iff.mpr ⟨hs.run.changeStart ht.run, ?_⟩
  rw [home_t]
  intro v hv
  have h := runs_between hs.run ht.run hv
  rw [uIcc_of_le he] at hv
  unfold home
  rw [hs.run.comp h]
  exact ⟨le_of_not_gt ((hs.lt h).not.mpr hv.1.not_gt), ((ht.le h).mpr hv.2).trans hr.2⟩

variable [ChangeAPI]

theorem seat_ne : (seat g b u).2 ≠ 0 :=
  (H.swapAt b (H.at_collar enter_mem)).push_ne (H.crossed enter_mem).run.finish.2

theorem away_goes (ht : t ≤ (seat g b u).t) : goes g (!b) (seat g b u) t :=
  H.past H.seat_rad.le H.seat_ne ht

theorem away_here (ht : runs g b u t) (hz : rpos (home g b u t).1 ∈ collar) :
    runs g (!b) (seat g b u) (acrossSky g b (home g b u t)).t ∧
    away g b u (acrossSky g b (home g b u t)).t = acrossSky g b (home g b u t) := by
  have h := H.ring hz
  rw [← (((H.crossed hz).eq ht).mp rfl)] at h
  obtain ⟨hm, he⟩ := onSky_ray h (fun _ hx => H.swapAt b hx)
  unfold home at hm he
  rw [(H.crossed enter_mem).run.comp ht] at hm he
  exact ⟨hm.livesTo, he⟩

theorem matching (hr : r ∈ collar) :
    away g b u (awayPass g b u r) =
      acrossSky g b (home g b u (pass g b u (invR r))) :=
  (H.away_here (H.crossed (invR_mem hr)).run (H.at_collar (invR_mem hr))).2

theorem away_crossed (hr : r ∈ collar) :
    Passed g (!b) (seat g b u) r (awayPass g b u r) := by
  have hz := H.at_collar (invR_mem hr)
  refine ⟨H.base _, H.seat_rad.trans_le radius_lt.le, collar_belt hr,
    (H.away_here (H.crossed (invR_mem hr)).run hz).1, ?_⟩
  change rpos (away ..).1 = _
  rw [H.matching hr]
  exact (swap_rpos hz).trans (by rw [(H.crossed (invR_mem hr)).rad, invR_invR])

theorem awayPass_le (hr : r ∈ collar) :
    awayPass g b u r ≤ (seat g b u).t :=
  ((H.away_crossed radius_mem).le (H.away_crossed hr).run).mp
    ((H.away_crossed hr).rad.trans_le hr.2)

theorem away_lt (ht : t ≤ (seat g b u).t) :
    rpos (away g b u t).1 < radius ↔ t < (seat g b u).t :=
  (H.away_crossed radius_mem).lt (H.away_goes ht).livesTo

end Flight.Start

namespace Flight.Strong
open Ultra
variable [BasinAPI] [ChangeAPI] {k n p : ℕ} {f : Hy Fabric} {g : Fabric} {b : Bool}
  {u : Sky} {r t : ℝ} (H : Strong k f g) (hs : Start n p g b u)
include H hs

theorem ringC (hr : r ∈ collar) :
    TendsCAt k uf
      (fun _ (x : Sky × ℝ) => acrossSky f b (home f b x.1 (pass f b x.1 x.2)))
      (fun x => acrossSky g b (home g b x.1 (pass g b x.1 x.2))) (u, r) := by
  have ht := hs.crossed hr
  have hz := hs.at_collar hr
  have hmetric := H.metric b _ (disk_subset hz.2)
  have hon := tendsOnSky (k := k) (hs.swapAt b hz) ((cd_swap hz).of_le (finite_le _))
    ht.run.finish.2 (hmetric.of_le (by exact_mod_cast k.le_succ))
  exact (tendsCAt_fst.prodMk (H.passC hs hr)).andThen
    ((H.homeC (ht.through hs.hd hr.2)).andThen hon)

theorem seatC : TendsCAt k uf (fun _ => seat f b) (seat g b) u :=
  ((tendsCAt_id (x := u)).prodMk
    (tendsCAt_const (tendsto_const_nhds (x := enter)))).andThen (H.ringC hs enter_mem)

theorem awayC (ht : t ≤ (seat g b u).t) :
    TendsCAt k uf (fun _ (x : Sky × ℝ) => away f b x.1 x.2)
      (fun x => away g b x.1 x.2) (u, t) :=
  (((tendsCAt_fst (p := (u, t))).andThen (H.seatC hs)).prodMk tendsCAt_snd).andThen
    (H.homeC (hs.away_goes ht))

theorem awayPassC (hr : r ∈ collar) :
    TendsCAt k uf (fun _ (x : Sky × ℝ) => awayPass f b x.1 x.2)
      (fun x => awayPass g b x.1 x.2) (u, r) := by
  have hi : ContDiffAt ℝ k (fun x : Sky × ℝ => (x.1, invR x.2)) (u, r) :=
    contDiffAt_fst.prodMk (contDiffAt_const.div contDiffAt_snd (collar_pos hr).ne')
  exact hi.tendsCAt.andThen ((H.ringC hs (invR_mem hr)).andThen
    Sky.cd_t.contDiffAt.tendsCAt)

end Flight.Strong

namespace Flight

/-- Past label read at time t. -/
def stamp (g : Fabric) (b : Bool) (u : Sky) :=
  (sheet g b).labelAt (shrink b g) u.t u.phase

theorem unit_ne {x : V 3} (h : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (zero_lt_one.trans_eq h.symm)

@[simp] theorem rad_stamp (g b u t) : rad (stamp g b u t) = 1 :=
  rad_step ..

end Flight

open PRS.Extensions

namespace Course.Basic
variable {n p : ℕ} {g : Fabric} (H : Basic n p g) {b : Bool} {u : Sky} {t : ℝ}
  [BasinAPI]
include H

theorem approaches (hd : u.1 ∈ disk) (hne : u.2 ≠ 0) :
    (sheet g b).Approaches (shrink b g) u.t u.phase :=
  (H.ha b).approaches _ hd hne

variable [RayAPI] [LabelAPI]

theorem cd_stamp (hd : u.1 ∈ disk) (hne : u.2 ≠ 0) (t : ℝ) :
    ContDiffAt ℝ 1 (fun x : Sky × ℝ => stamp g b x.1 x.2) (u, t) := by
  have h := H.approaches (b := b) hd hne
  have hl := (H.ha b).labeling
  have hp := Sky.phaseCLE.contDiff.contDiffAt.comp (𝕜 := ℝ) (n := 1) (u, t) contDiffAt_fst
  exact (hp.fst.prodMk ((hp.andThenCd (hl.label_cd h)).prodMk contDiffAt_snd)).andThenCd
    ((H.valid b).raw.cd_step u.t (hl.label_unit h) t)

theorem stamp_home (hd : u.1 ∈ disk) (ht : runs g b u t) :
    stamp g b (home g b u t) = stamp g b u := by
  have he := (H.ha b).labeling.label_ray (H.approaches hd ht.start.2) ht.raw
  funext s
  simp only [stamp, home, labelAt, Sky.t_atTime, Sky.phase_atTime, he]
  exact (H.valid b).raw.step_comp ..

end Course.Basic

namespace Flight.Start
variable {n p : ℕ} {g : Fabric} {b : Bool} {u : Sky} {t : ℝ}
  (H : Start n p g b u)
include H

theorem near : ∀ᶠ v in 𝓝 u, Start n p g b v := by
  filter_upwards [continuousAt_fst.eventually
      ((H.valid b).radGraph_reg.eventually_neg (mem_univ _) H.inside),
    continuousAt_snd.eventually_ne H.ne]
    with v hi hn
  exact ⟨H.toBasic, hi, hn⟩

variable [BasinAPI] [ChangeAPI]

theorem cd_seat : ContDiffAt ℝ 2 (seat g b) u :=
  (H.static.seatC H).contDiffAt.of_le (by decide)

theorem cd_away (ht : t ≤ (seat g b u).t) :
    ContDiffAt ℝ 2 (fun x : Sky × ℝ => away g b x.1 x.2) (u, t) :=
  (H.static.awayC H ht).contDiffAt.of_le (by decide)

variable [RayAPI] [LabelAPI]

theorem cd_awayLabel (t) :
    ContDiffAt ℝ 1 (fun x : Sky × ℝ => awayLabel g b x.1 x.2) (u, t) :=
  (((contDiffAt_fst (p := (u, t))).andThenCd (H.cd_seat.of_le (by decide))).prodMk
    contDiffAt_snd).andThenCd (H.cd_stamp (b := !b) H.seat_rad.le H.seat_ne t)

omit [ChangeAPI] in
theorem stamp_away (ht : runs g (!b) (seat g b u) t) :
    stamp g (!b) (away g b u t) = awayLabel g b u :=
  H.stamp_home H.seat_rad.le ht

theorem exists_ray : ExistsRay g b u where
  lt_enter := H.lt_pass enter_mem
  home_enter := (H.crossed enter_mem).through H.hd enter_lt.le
  home_rad := (H.crossed enter_mem).rad
  seat_rad := H.seat_rad
  seat_ne := H.seat_ne
  cd_seat := H.cd_seat
  away_through := H.away_goes
  cd_away := H.cd_away
  cd_label := H.cd_awayLabel

end Flight.Start

namespace Flight

theorem makeBasic [ChangeAPI] [RayAPI] [BasinAPI] [LabelAPI] : BasicAPI where
  existsRay H _ _ hi hn := Start.exists_ray ⟨H, hi, hn⟩
  acrossLaw H _ _ hz := H.law hz

end Flight

/-! ## Shift and scale -/

namespace Flight

/-- Fabric seen after recentering the shrinking time by k ticks. -/
def focus (k : ℤ) (g : Fabric) : Fabric := recenter (-k) g

variable {n p : ℕ} {f g : Fabric} {b : Bool} {T : ℝ}

/-- Preliminaries also needed as inputs in transfer. -/
structure Seed (p : ℕ) (g : Fabric) : Prop where
  pos : 0 < p
  echo : Echo p g
  cd : IsCd 5 g
  base (b : Bool) : Base (face b g)

theorem seed (H : Course.Basic n p g) : Seed p g :=
  ⟨H.pos, H.echo, H.cd, H.base⟩

theorem face_focus (b k g) : face b (focus k g) = recenter (-k) (face b g) := by
  funext x
  rw [recenter_apply, dy, face_smul_coord _ _ (by positivity)]
  rfl

theorem shrink_focus (b k g) :
    shrink b (focus k g) = Bichar.shift (shift k) (shrink b g) := by
  unfold shrink
  rw [face_focus]
  funext x
  have h := ori_recenter .i (face b g) x (-k)
  rw [shift_neg, show Ch.i.sgn = -1 from rfl, neg_mul_neg, one_mul] at h
  exact congrArg Cone.g h

theorem Seed.atTick (H : Seed p g) (k) : Seed p (focus k g) := by
  refine ⟨H.pos, ?_, H.cd.recenter _, fun b => by rw [face_focus]; exact (H.base b).recenter _⟩
  rw [focus, echo_iff_recenter, ← recenter_add, add_comm, recenter_add,
    (echo_iff_recenter ..).mp H.echo]

/-- Source is a recentering of baseline g. -/
structure Translate (n p : ℕ) (f g : Fabric) (T : ℝ) : Prop where
  seed : Seed p f
  basic : Course.Basic n p g
  metric (b : Bool) : shrink b f = Bichar.shift T (shrink b g)

theorem refocus (H : Course.Basic n p g) (k) :
    Translate n p (focus k g) g (shift k) :=
  ⟨(seed H).atTick k, H, fun _ => shrink_focus ..⟩

theorem echoShift (H : Course.Basic n p g) (k : ℤ) :
    Translate n p g g (shift (k*p)) := by
  have e : focus (k*p) g = g := by
    rw [focus, ← neg_mul]
    exact funext (H.echo.int_mul _)
  simpa only [e] using refocus H (k*p)

theorem swap_shift (z : V 4) (T : ℝ) : swap.f (z + tx T 0) = swap.f z + tx T 0 := by
  simp [swap, sp_add, ← tx_add, add_sub_right_comm]

theorem swap_jac_shift (z : V 4) (T : ℝ) : swap.jac (z + tx T 0) = swap.jac z := by
  unfold Change.jac jacmat pd
  rw [← fderiv_comp_add_right, show (fun x => swap.f (x + _)) = _ from
    funext (fun x => swap_shift x T), fderiv_add_const]

@[simp] theorem rpos_shift (z : V 4) (T : ℝ) : rpos (z + tx T 0) = rpos z := by
  simp [rpos, sp_add]

theorem skyShift_add (u : Sky) (s t : ℝ) :
    (u.shift s).shift t = u.shift (s+t) :=
  Sky.ext_t (by simp [add_assoc]) (by simp)

@[simp] theorem skyShift_zero (u : Sky) : u.shift 0 = u := Sky.ext_t (by simp) (by simp)

namespace Translate
variable (H : Translate n p f g T)
include H

theorem home_eq (b) (u : Sky) (s) :
    home g b (u.shift T) (s+T) = (home f b u s).shift T := by
  unfold home
  rw [H.metric, Sky.atTime_shift]

theorem across_eq (b) (u : Sky) :
    acrossSky g b (u.shift T) = (acrossSky f b u).shift T := by
  simp only [acrossSky, Sky.shift, swap_shift, Change.push, H.metric, swap_jac_shift]
  rfl

variable [BasinAPI]

theorem sheet_eq (b) : sheet f b = (sheet g b).shift T :=
  canonical_sheet (by rw [H.metric]; exact (H.basic.ha b).arena_shift T)

theorem good : Course.Basic n p f where
  pos := H.seed.pos
  echo := H.seed.echo
  cd := H.seed.cd
  base := H.seed.base
  arena b := by
    rw [H.metric, H.sheet_eq]
    exact ⟨_, H.basic.pace_lt b, (H.basic.ha b).arena_shift T⟩
  small b s x := by rw [H.sheet_eq]; exact H.basic.small ..

variable {u : Sky}

theorem gap (b z) : (sheet g b).gap (z + tx T 0) = (sheet f b).gap z := by
  rw [H.sheet_eq, shift_gap]

theorem start (hs : Start n p f b u) : Start n p g b (u.shift T) :=
  ⟨H.basic, (H.gap b u.1).trans_lt hs.inside, hs.ne⟩

theorem pass_eq (hs : Start n p f b u) {r} (hr : r ∈ collar) :
    pass g b (u.shift T) r = pass f b u r + T := by
  have hp := hs.crossed hr
  symm
  apply (((H.start hs).crossed hr).eq _).mp
  · rw [H.home_eq, Sky.shift, rpos_shift]; exact hp.rad
  rw [runs, Sky.livesTo_shift, ← H.metric]
  exact hp.run

theorem seat_eq (hs : Start n p f b u) :
    seat g b (u.shift T) = (seat f b u).shift T := by
  rw [seat, H.pass_eq hs enter_mem, H.home_eq, H.across_eq]
  rfl

theorem away_eq (hs : Start n p f b u) (s) :
    away g b (u.shift T) (s+T) = (away f b u s).shift T := by
  unfold away
  rw [H.seat_eq hs, H.metric, Sky.atTime_shift]

theorem awayPass_eq (hs : Start n p f b u) {r} (hr : r ∈ collar) :
    awayPass g b (u.shift T) r = awayPass f b u r + T := by
  unfold awayPass Change.time
  rw [H.pass_eq hs (invR_mem hr), H.home_eq, Sky.shift, swap_shift]
  rfl

theorem label_eq (b) (u : Sky) :
    (sheet g b).label (shrink b g) (u.t + T) u.phase =
      (sheet f b).label (shrink b f) u.t u.phase := by
  rw [H.sheet_eq, H.metric, label_shift]

theorem stamp_eq (b) (u : Sky) (t) :
    stamp g b (u.shift T) (t+T) = stamp f b u t := by
  simp [stamp, labelAt, H.sheet_eq, H.metric, label_shift, Sheet.step, pRay_shift, shift_phase]

theorem awayLabel_eq (hs : Start n p f b u) (t) :
    awayLabel g b (u.shift T) (t+T) = awayLabel f b u t := by
  unfold awayLabel
  rw [H.seat_eq hs]
  exact H.stamp_eq ..

end Translate

/-- Point sky tests of a track. -/
structure View (g : Fabric) (b : Bool) (z : V 4) (v : V 3) : Prop where
  lens : ∀ t ≤ (seat g b (z, v)).t, awayLens g b z v t
  rank : awayRank g b z v

theorem Track.view {x} (h : Track g b x) (s) {v} (hv : rad v = 1) :
    View g b (tx s x) v :=
  ⟨h.lens s v hv, h.rank s v hv⟩

theorem Translate.view [BasinAPI] (H : Translate n p f g T)
    {z v} (hs : Start n p f b (z, v)) (hv : View f b z v) :
    View g b (z + tx T 0) v := by
  have hn := (continuousAt_const.prodMk continuousAt_id).eventually hs.near
  constructor
  · intro t ht
    obtain ⟨t, rfl⟩ : ∃ s, t = s+T := ⟨t-T, (sub_add_cancel ..).symm⟩
    change t+T ≤ (seat g b (Sky.shift T (z, v))).t at ht
    rw [H.seat_eq hs, Sky.t_shift, add_le_add_iff_right] at ht
    have e : (fun w => sp (away g b (Sky.shift T (z, w)) (t+T)).1)
        =ᶠ[𝓝 v] (fun w => sp (away f b (z, w) t).1) :=
      hn.mono fun w hw => by
        simp only [id_eq] at hw
        dsimp only
        rw [H.away_eq hw, Sky.shift]
        simp [sp_add]
    unfold Sky.shift at e
    intro u hu
    rw [e.fderiv_eq]
    exact hv.lens t ht u hu
  · intro u hu
    have e : (fun w => awayLabel g b (z+tx T 0, w) ((z+tx T 0 : V 4) 0))
        =ᶠ[𝓝 v] (fun w => awayLabel f b (z, w) (z 0)) :=
      hn.mono fun w hw => H.awayLabel_eq hw (z 0)
    rw [e.fderiv_eq]
    exact hv.rank u hu

section Dilation
variable {r : ℝ} (hr : 0 < r) (g : Fabric) (b : Bool)
include hr

theorem home_dilate (u : Sky) (t) :
    home g b (u.dilate r) t = (home g b u t).dilate r :=
  Sky.atTime_dilate hr

theorem across_dilate (u : Sky) :
    acrossSky g b (u.dilate r) = (acrossSky g b u).dilate r := by
  simp [acrossSky, Sky.dilate, Change.push, wav_smul _ _ hr.le, Matrix.mulVec_smul,
    smul_comm _ r, sp_smul]

theorem pass_dilate (u : Sky) (s) :
    pass g b (u.dilate r) s = pass g b u s := by
  simp only [pass, Sky.t_dilate, Sky.phase_dilate, through_rescale hr, home_dilate hr]
  rfl

theorem seat_dilate (u : Sky) :
    seat g b (u.dilate r) = (seat g b u).dilate r := by
  simp [seat, pass_dilate hr, home_dilate hr, across_dilate hr]

theorem away_dilate (u : Sky) (t) :
    away g b (u.dilate r) t = (away g b u t).dilate r := by
  simp [away, seat_dilate hr, Sky.atTime_dilate hr]

theorem awayPass_dilate (u : Sky) (s) :
    awayPass g b (u.dilate r) s = awayPass g b u s := by
  simp only [awayPass, pass_dilate hr, home_dilate hr]
  rfl

theorem awayLabel_dilate [LabelAPI] (u : Sky) :
    awayLabel g b (u.dilate r) = awayLabel g b u := by
  funext t
  simp [awayLabel, seat_dilate hr, labelAt, label_rescale _ _ _ _ hr]

end Dilation
end Flight
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Flight.makeBasic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
