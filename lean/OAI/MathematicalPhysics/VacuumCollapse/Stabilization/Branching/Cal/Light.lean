module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Porch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Two-sided sights

A sight is required clean through I on the *fake* metric. Hence also clean
through the stage: outside the chamber there is no dirt. This is an easy
way to handle exit/trapping issues for the actual metric at once. All
segments of such a fake ray, through its future exit and arbitrarily far to
the past, thus transfer, and there is no room for extra actual reaches.

We derive vision properties, including the gentle sky tests transferred
along the clean past.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter
open scoped Topology

namespace RayOn

lemma ne {g : Met} {U : Set (V 4)} {z : V 4} {p : V 3} {y : V 4} (h : RayOn g U z p y) :
    p ≠ 0 :=
  h.through.lives.start.2

lemma incidence_dir {g : Met} {R : ℝ} {z : V 4} {p : V 3} {y : V 4}
    (h : RayOn g (shell 0 R) z p y) {d : ℝ} (hd : 0 ≤ d * (y 0 - z 0)) :
    Incidence g R d z (dir p) y :=
  incidence_iff.mpr ⟨rad_dir h.ne, hd, dir_iff.mpr h⟩

lemma congr {g g' : Met} {U : Set (V 4)} {z : V 4} {p : V 3} {t : ℝ}
    (he : ∀ x, RayOn g U z p x → g' =ᶠ[𝓝 x] g)
    (ht : Through g U (z 0) (sp z, p) t) :
    Through g' U (z 0) (sp z, p) t ∧
    ray g' (z 0) (sp z, p) t = ray g (z 0) (sp z, p) t ∧
    (Lens g' (z 0) (sp z, p) t ↔ Lens g (z 0) (sp z, p) t) := by
  let V := {x | g' =ᶠ[𝓝 x] g}
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have ht' : Through g (U ∩ V) (z 0) (sp z, p) t :=
    ⟨ht.lives, fun _ hu => ⟨ht.mem _ hu, he _ (of_through (ht.sub hu))⟩⟩
  obtain ⟨h1, h2⟩ := ht'.congr fun _ hx => hx.2
  refine ⟨h1.mono inter_subset_left, h2, ?_⟩
  have hn := ((ht'.mono inter_subset_right).eventually hv)
  have hn' : (fun e => ray g' (z 0) e t) =ᶠ[𝓝 (sp z, p)] fun e => ray g (z 0) e t := by
    have he : ContinuousAt (fun e => (z 0, e, t)) (sp z, p) := by fun_prop
    exact (he.eventually hn).mono fun _ ht => (ht.congr (fun _ hx => hx)).2
  unfold Lens phaseD
  rw [hn'.fderiv_eq]

end RayOn

variable {φ : Farm} {r : ℝ} {s : Shell} {z y x : V 4} {p q : V 3} {t : ℝ}

private lemma signed (u : ℝ) : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 ≤ d * u := by
  rcases le_total 0 u with hu|hu
  · exact ⟨1, .inl rfl, by simpa⟩
  · exact ⟨-1, .inr rfl, by simpa⟩

namespace Sight

lemma clean_fake (hp : Sight φ s z p) (hy : FakeI s z p y) : y ∉ s.dirty := by
  obtain ⟨d, hd, hu⟩ := signed (y 0 - z 0)
  exact hp.clean (by rcases hd with rfl|rfl <;> simp) (hy.incidence_dir hu)

lemma allowed_of (hz : rad (sp z) ≤ φ.rho) (hn : p ≠ 0)
    (hp : 0 ≤ φ.ok (sp z) (-dir p)) :
    Sector.Allowed φ.rho φ.ok (ofI z 0) (sp (ofI z), p) :=
  ⟨by simpa [-sp_ofI, Sector.tube, ofI_mem], hn, by simpa [-sp_ofI]⟩

lemma allowed (hp : Sight φ s z p) :
    Sector.Allowed φ.rho φ.ok (ofI z 0) (sp (ofI z), p) :=
  allowed_of hp.tube hp.ne hp.score.le

end Sight

namespace Header

variable [SiteCore] (hs : Header φ r s)
include hs

lemma small : φ.rho ≤ Sector.R :=
  hs.farm.rho_lt.le.trans (by norm_num [Sector.R])

lemma actual (hz : rad (sp z) ≤ φ.rho) : Chamber s.g r z :=
  ⟨hs.base, hs.porch.live, hs.porch_gate.large,
    hz.trans (hs.farm.rho_lt.le.trans (by norm_num))⟩

lemma fake (hz : rad (sp z) ≤ φ.rho) : Chamber s.f r z :=
  ⟨hs.base_f, hs.porch.live_f, hs.porch_gate.large, (hs.actual hz).z_small⟩

lemma clean_fake_x [ChangeAPI] (hp : Sight φ s z p) (hx : FakeX r s z p x) :
    toI x ∉ s.dirty :=
  fun hd => hp.clean_fake ((hs.fake hp.tube).chamber hx
    (le_trans (le_of_lt (hs.clean hd)) hs.small)) hd

private lemma xferX [ChangeAPI] (hp : Sight φ s z p)
    (ht : Through (met s.f) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t) :
    Through (met s.g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t ∧
    ray (met s.g) (ofI z 0) (sp (ofI z), p) t = ray (met s.f) (ofI z 0) (sp (ofI z), p) t ∧
    (Lens (met s.g) (ofI z 0) (sp (ofI z), p) t ↔
      Lens (met s.f) (ofI z 0) (sp (ofI z), p) t) :=
  RayOn.congr (fun _ hx =>
    ((Shell.notMem_dirty_physical (hs.porch_domI hx.mem) (hs.porch_rad hx.mem)).mp
      (hs.clean_fake_x hp hx)).fun_comp
      EAlg.mat) ht

variable [HeaderFace]

lemma rail (hz : rad (sp z) ≤ φ.rho) : s.sheet.Rail s.fi Sector.R (sp z) :=
  hs.front.sectors.rail _ hz

lemma unique_fake_i [ArenaAPI] (hz : rad (sp z) ≤ φ.rho)
    (hp : FakeI s z p y) (hq : FakeI s z q y) (hne : y ≠ z) :
    dir q = dir p := by
  obtain ⟨d, hd, hu⟩ := signed (y 0 - z 0)
  rw [← hs.arena_f.aim_eq hd (hs.rail hz) (hp.incidence_dir hu) hne,
    ← hs.arena_f.aim_eq hd (hs.rail hz) (hq.incidence_dir hu) hne]

lemma fake_lens_i [LensAPI] (hz : rad (sp z) ≤ φ.rho) (hy : FakeI s z p y)
    (ht : y 0 ≠ z 0) :
    Lens s.fi (z 0) (sp z, p) (y 0) :=
  (hy.through.lives.lens_rescale (inv_pos.mpr (rad_pos_iff.mpr hy.ne))).mp
    ((hs.rail hz).vertex.lens _ (rad_dir hy.ne) _ ht (RayOn.dir_iff.mpr hy).through)

lemma fake_past_i [BasinAPI] (hz : rad (sp z) ≤ φ.rho) (hp : p ≠ 0) (ht : t ≤ z 0) :
    Through s.fi (shell 0 Sector.R) (z 0) (sp z, p) t :=
  hs.arena_f.through_past (hz.trans hs.small) hp _ ht

/-! ### Fake and actual reach -/

variable [ChangeAPI] (hp : Sight φ s z p)
include hp

private lemma hit_edge :
    ∃ u, ofI z 0 < u ∧ Through (met s.f) (Sector.stage r) (ofI z 0) (sp (ofI z), p) u ∧
      Through (met s.g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) u ∧
      lat (tx u (ray (met s.g) (ofI z 0) (sp (ofI z), p) u).1) = cut r := by
  obtain ⟨u, hu, ht, he⟩ := hs.cone.exit hp.allowed
  obtain ⟨hta, hr, _⟩ := hs.xferX hp ht
  exact ⟨u, hu, ht, hta, by rwa [hr]⟩

lemma sight_exit : Sector.Exit s.g r (ofI z 0) (sp (ofI z), p) := by
  obtain ⟨u, hu, -, h⟩ := hs.hit_edge hp
  exact ⟨u, hu, h⟩

variable [BasinAPI]

lemma sight_through_x (ht : Through (met s.g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t) :
    Through (met s.f) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t := by
  rcases le_total t (ofI z 0) with hh|hh
  · exact (hs.fake hp.tube).past (fun _ => hs.fake_past_i hp.tube hp.ne) hh
  obtain ⟨u, _, hf, ha, hu⟩ := hs.hit_edge hp
  have htu := hs.porch_gate.last (ha.mono Sector.stage_subset) hu.ge ht
  exact hf.sub (Icc_subset_uIcc ⟨hh, htu⟩)

lemma sight_fake_x : ReachX r s z p x ↔ FakeX r s z p x := by
  constructor
  · rintro ⟨ht, hy⟩
    have hf := hs.sight_through_x hp ht
    exact ⟨hf, by rwa [← (hs.xferX hp hf).2.1]⟩
  · rintro ⟨ht, hy⟩
    obtain ⟨ha, he, _⟩ := hs.xferX hp ht
    exact ⟨ha, by rwa [he]⟩

lemma sight_fake_i : ReachI s z p y ↔ FakeI s z p y := by
  unfold ReachI FakeI Shell.i Shell.fi
  rw [(hs.actual hp.tube).iff, (hs.fake hp.tube).iff]
  exact and_congr_left' (hs.sight_fake_x hp)

/-! ### Labels on the actual ray -/

omit [SiteCore] [HeaderFace] [ChangeAPI] [BasinAPI] hs in
private lemma agrees (hy : FakeI s z p y) : s.i =ᶠ[𝓝 y] s.fi :=
  (Shell.notMem_dirty (hy.mem.2.trans (by norm_num [Sector.R]))).mp (hp.clean_fake hy)

omit [ChangeAPI] [BasinAPI] hp in
private lemma agreeLabel [LabelAPI] {u : ℝ} {e : Phase}
    (ha : s.sheet.Approaches s.fi u e)
    (hc : ∀ t ≤ u, s.i =ᶠ[𝓝 (tx t (ray s.fi u e t).1)] s.fi) (hr : s.sheet.SkyRank s.fi u e) :
    s.sheet.Approaches s.i u e ∧ s.sheet.label s.i u e = s.sheet.label s.fi u e ∧
      s.sheet.SkyRank s.i u e := by
  obtain ⟨ha, hl, hd⟩ := hs.arena_f.labeling.agree (hs.setting.labeling hs.gentle)
    (fun _ _ => (Shell.notMem_dirty
      ((hs.front.band.porch_pt hs.setting.valid _ _).2.trans (by norm_num [Sector.R]))).mp
       (hs.front.band.porch_clear hs.setting.valid hs.porch _ _))
    ha hc
  exact ⟨ha, hl, by rwa [SkyRank, hd]⟩

omit [ChangeAPI] in
private lemma labels [LabelAPI] :
    s.sheet.Approaches s.i (z 0) (sp z, p) ∧
    s.sheet.label s.i (z 0) (sp z, p) = s.sheet.label s.fi (z 0) (sp z, dir p) ∧
    s.sheet.SkyRank s.i (z 0) (sp z, p) := by
  have ha := hs.arena_f.approaches (z 0) (e := (sp z, p)) (hp.tube.trans hs.small) hp.ne
  have h := inv_pos.mpr (rad_pos_iff.mpr hp.ne)
  change _ ∧ _ = s.sheet.label s.fi _ (rescale (rad p)⁻¹ (sp z, p)) ∧ _
  rw [label_rescale _ _ _ _ h]
  refine hs.agreeLabel ha (fun _ ht =>
    agrees hp (.of_through (hs.fake_past_i hp.tube hp.ne ht))) ?_
  exact (hs.arena_f.labeling.rank_rescale ha h).mp
    ((hs.rail hp.tube).vertex.rank _ (rad_dir hp.ne))

omit [ChangeAPI] in
private lemma label_hit [LabelAPI] (hy : FakeI s z p y) (hg : s.sheet.gap y = 0) :
    s.sheet.SkyRank s.i (y 0) (pRay s.fi (z 0) (sp z, p) (y 0)) := by
  have ha := hs.arena_f.approaches (z 0) (e := (sp z, p)) (hp.tube.trans hs.small) hp.ne
  refine (hs.agreeLabel (ha.approaches_pRay hy.through.lives) ?_ ?_).2.2
  · intro t ht
    obtain ⟨c, hc, he⟩ := exists_rescale (ray s.fi (z 0) (sp z, p) (y 0))
    have ht' : Through s.fi (shell 0 Sector.R) (z 0) (sp z, p) t :=
      (le_total t (z 0)).elim (fun h => hs.fake_past_i hp.tube hp.ne h)
        (fun h => hy.through.sub (Icc_subset_uIcc ⟨h, ht⟩))
    rw [pRay, he, ray_rescale hc, rescale_fst, hy.through.lives.comp ht'.lives]
    exact agrees hp (.of_through ht')
  · rw [← pRay_normed]
    have h := RayOn.dir_iff.mpr hy
    exact (hs.rail hp.tube).vertex.crossing _ (rad_dir hp.ne) _ h.through
      (by rwa [h.pos, tx_sp])

/-! ### Crossing -/

omit [ChangeAPI] in
private lemma crossed :
    ∃ y, FakeI s z p y ∧ s.sheet.gap y = 0 ∧ z 0 < y 0 ∧
      ∀ x, FakeI s z p x → s.sheet.gap x = 0 → x = y := by
  have he : s.sheet.gap (tx (z 0) (sp z)) < 0 := by
    rw [tx_sp]
    exact (hs.rail hp.tube).vertex.gap
  obtain ⟨hu, ht, hf, -, hb⟩ := hs.arena_f.hit_spec (e := (sp z, p)) he hp.ne
  have h := RayOn.of_through ht
  refine ⟨_, h, hf, by rwa [tx_zero], fun x hx hg => hx.unique h ?_⟩
  obtain ⟨ha, hb⟩ := hb (x 0) hx.through
  have hf : s.sheet.gap (tx (x 0) (ray s.fi (z 0) (sp z, p) (x 0)).1) = 0 := by
    rwa [hx.pos, tx_sp]
  rw [tx_zero]
  exact le_antisymm (le_of_not_gt fun hh => (hb hh).ne' hf)
    (le_of_not_gt fun hh => (ha hh).ne hf)

lemma sight_vision_i [ArenaAPI] [LabelAPI] [LensAPI] :
    VisionI φ s z p := by
  obtain ⟨ha, hl, hr⟩ := hs.labels hp
  obtain ⟨w, hw, hg, ht, hu⟩ := hs.crossed hp
  have hf (y : V 4) (hy : FakeI s z p y) (he : s.sheet.gap y = 0) : z 0 < y 0 := by
    rwa [hu _ hy he]
  have hc (y : V 4) (hy : FakeI s z p y) : s.i =ᶠ[𝓝 y] s.fi :=
    agrees hp hy
  refine {
    vertex := (hs.rail hp.tube).vertex
    start := (hs.sight_fake_i hp).mpr hw.start
    past := fun h => (RayOn.congr hc (hs.fake_past_i hp.tube hp.ne h)).1
    clean := fun hy => hp.clean_fake ((hs.sight_fake_i hp).mp hy)
    fake := hs.sight_fake_i hp
    agree := fun hy => (RayOn.congr hc ((hs.sight_fake_i hp).mp hy).through).2.1
    lens := ?_
    unique := fun hy hn _ hq hy' => hs.unique_fake_i hp.tube
      ((hs.sight_fake_i hp).mp hy) ((hs.sight_fake_i hq).mp hy') hn
    approaches := ha
    label := hl
    rank := hr
    nonpolar := fun hi => by rw [hl]; exact hi
    hit := ⟨w, ⟨(hs.sight_fake_i hp).mpr hw, hg⟩,
      fun _ hx => hu _ ((hs.sight_fake_i hp).mp hx.1) hx.2⟩
    hit_future := fun hy => hf _ ((hs.sight_fake_i hp).mp hy)
    hit_rank := ?_
    misses := ?_
  }
  · intro t ht hn
    have hy := (hs.sight_fake_i hp).mp (.of_through ht)
    have hl := (RayOn.congr hc hy.through).2.2.mpr (hs.fake_lens_i hp.tube hy
      (by rwa [tx_zero]))
    rwa [tx_zero] at hl
  · intro y hy he
    have hy := (hs.sight_fake_i hp).mp hy
    rw [pRay, (RayOn.congr hc hy.through).2.1]
    exact hs.label_hit hp hy he
  · intro y hy ho he
    have hy := (hs.sight_fake_i hp).mp hy
    have hg : s.sheet.gap y = 0 := by
      rw [← tx_sp y, he]
      exact hs.setting.valid.gap_pt _ _
    apply (ho (hy.incidence_dir (by simpa using (hf y hy hg).le)) hg).1
    rw [he, Shell.red, hs.setting.valid.angle_phase]
    exact angle_eq (hs.ns.sourcePole.orbit.rad _)

/-! ### Physical vision -/

variable (bound : ∀ x, ReachX r s z p x → ofI z 0 ≤ x 0 →
  |toI x 0 - z 0| < sightCost φ r s / 2)

section
omit [BasinAPI]

omit [ChangeAPI] in
private lemma sight_avoids (hx : FakeX r s z p x) : x ∉ Sector.zone φ.locus := by
  rcases le_total (ofI z 0) (x 0) with ht|ht
  · simpa only [hx.pos, tx_sp] using hs.cone.avoids hp.allowed ht hx.through
  · exact fun hh => not_le.mpr (by norm_num : (0.112:ℝ) < 0.169)
      ((hs.farm.sector.band _ hh.2).1.trans ((hs.fake hp.tube).past_small hx ht))

private lemma sight_unique_x [ArenaAPI]
    (hx : FakeX r s z p x) (hn : x ≠ ofI z)
    (hq : Sight φ s z q) (hx' : FakeX r s z q x) :
    dir q = dir p := by
  rcases lt_or_ge (ofI z 0) (x 0) with ht|ht
  · exact hs.cone.inj hq.allowed hp.allowed rfl ht hx'.through hx.through
      (hx'.pos.trans hx.pos.symm)
  · exact hs.unique_fake_i hp.tube ((hs.fake hp.tube).chamber_past hx ht)
      ((hs.fake hp.tube).chamber_past hx' ht)
      (fun he => hn (by rw [← he, ofI_toI (hs.porch_domI hx.mem)]))

private lemma sight_lens_x [LensAPI] (hx : FakeX r s z p x) (ht : x 0 ≠ ofI z 0) :
    Lens (met s.f) (ofI z 0) (sp (ofI z), p) (x 0) := by
  rcases lt_or_ge (ofI z 0) (x 0) with hu|hu
  · exact hs.cone.lens hp.allowed hu hx.through
  have he := ofI_toI (hs.porch_domI hx.mem)
  have hy := (hs.fake hp.tube).chamber_past hx hu
  have hn : toI x 0 ≠ z 0 := fun hh => ht (by rw [← hy.unique hy.start hh, he])
  exact he ▸ ((hs.fake hp.tube).lens hy).mpr (hs.fake_lens_i hp.tube hy hn)

omit [HeaderFace]

private lemma sight_clear (hc : ClearX r s z p) : ClearI s z p := by
  intro k y hy hy'
  apply hc ((hs.actual hp.tube).physical hy)
  have he : ofI (y + tx (k*s.P) 0) = _ := place_shift .i y (k*s.P)
  rw [Ch.sgn, neg_one_mul] at he
  rw [← he]
  exact (hs.actual hp.tube).physical hy'

omit hs hp [SiteCore] [ChangeAPI] in
lemma coord_scale {x : V 4} (hx : x ∈ domI) (a : ℝ) :
    toI (Real.exp (-a) • x) = toI x + tx a 0 := by
  have he : ofI (toI x + tx a 0) = Real.exp (-a) • x := by
    simpa [ofI_toI hx] using place_shift .i (toI x) a
  rw [← he, toI_ofI]

include bound

private lemma sight_clear_of (hc : ClearI s z p)
    (hP : sightCost φ r s ≤ s.P) : ClearX r s z p := by
  have h := hs.actual hp.tube
  intro k x hx hx'
  have he := coord_scale (hs.porch_domI hx.mem) (k*s.P)
  by_cases hr : rad (sp (toI x)) ≤ Sector.R
  · apply hc (h.chamber hx hr)
    rw [← he]
    exact h.chamber hx' (by simpa [he, sp_add])
  have aux {x : V 4} (hx : ReachX r s z p x) (hr : ¬ rad (sp (toI x)) ≤ Sector.R) :=
    abs_lt.mp (bound x hx (le_of_not_ge fun ht => hr (h.chamber_past hx ht).mem.2))
  have ha := aux hx hr
  have hb := aux hx' (by simpa [he, sp_add] using hr)
  rw [he, Pi.add_apply, tx_zero] at hb
  have hk : |(k:ℝ)| < 1 := (mul_lt_mul_iff_left₀ hs.P_pos).mp (by
    rw [← abs_of_pos hs.P_pos, ← abs_mul, one_mul, abs_of_pos hs.P_pos, abs_lt]
    constructor <;> linarith only [ha, hb, hP])
  have : |k| < 1 := by exact_mod_cast hk
  rw [abs_lt] at this
  omega

end

include bound

lemma sight_vision_x [ArenaAPI] [LensAPI] :
    VisionX φ r s z p := by
  have hh := hs.actual hp.tube
  have past {t} (ht : t ≤ ofI z 0) :=
    (hs.xferX hp ((hs.fake hp.tube).past (fun _ => hs.fake_past_i hp.tube hp.ne) ht)).1
  refine {
    start := ⟨past le_rfl, by rw [ray_self]⟩
    past := past
    exit := hs.sight_exit hp
    avoids := fun hx => hs.sight_avoids hp ((hs.sight_fake_x hp).mp hx)
    clean := fun hx => hs.clean_fake_x hp ((hs.sight_fake_x hp).mp hx)
    fake := hs.sight_fake_x hp
    agree := fun hx => (hs.xferX hp ((hs.sight_fake_x hp).mp hx).through).2.1
    lens := ?_
    unique := fun hx hn _ hq hx' => hs.sight_unique_x hp ((hs.sight_fake_x hp).mp hx)
      hn hq ((hs.sight_fake_x hq).mp hx')
    chamber := hh.iff
    time := hh.time
    past_chamber := hh.chamber_past
    cost := bound _
    clear := hs.sight_clear hp
    clear_of := hs.sight_clear_of hp bound
  }
  intro t ht hn
  have hf := hs.sight_through_x hp ht
  apply (hs.xferX hp hf).2.2.mpr
  simpa only [tx_zero] using hs.sight_lens_x hp (.of_through hf) (by rwa [tx_zero])

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
