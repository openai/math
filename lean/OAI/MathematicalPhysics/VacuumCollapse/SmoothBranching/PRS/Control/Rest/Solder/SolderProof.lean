module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Solder.Solder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismVision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Plain.Plain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticPlotFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersClean

/-!
# Transferring exterior histories

Main induction. Our invariant protects active packets **exactly**,
and away from the protected set synchronizes the residual without
oscillations. Synchronization covers even the new (passive) packets,
so gives both exterior accuracy and the data needed there to connect a
phase to the interior problem. In the latter problem we will prescribe
the non-oscillatory metric degrees of freedom also in the interior;
only the phase is left for matching (on passive packets).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Solder

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl Ultra Optic
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

/-!
## Mirror image of active lanes

A copying hypothesis at the ray-geometry level (`Inherits`)
gives exact agreement, in either chamber, of all windows of interest
on the inherited sibling. The passive packets sit outside all these
windows of the old world, in its exterior.

For the correction problem we'll keep raw and mean fields unchanged
on a guard set `G`, and additionally keep the new metric-mean adjustment
away from the brim, by masking onto passive tiles.
-/

section Sets
variable (s t : Site)

/-- Protect this region exactly. -/
def G : Set (V 4) :=
  t.aperture ∪ {x | ∃ i, t.has i ∧ x ∈ pod s i}

/-- On this region we need to solve without tapes. -/
def U : Set (V 4) :=
  {x | ∃ i, s.has i ∧ ¬ t.has i ∧ x ∈ pod s i}

/-- Off the passive tiles. In particular includes the brim. -/
def B : Set (V 4) :=
  {x | x ≠ 0 ∧ ∀ i, s.has i → x ∈ s.tile i → t.has i}

end Sets

/-- Package of ordinary geometry inputs. -/
structure Grid (s t : Site) (side : Bool) : Prop where
  new : s.way.Good
  old : t.way.Good
  ns : s.Sighted
  os : t.Sighted
  split : s.split
  solo : t.Solo side
  height : s.height side = t.height side
  ticks : t.ticks ∣ s.ticks
  copies : s.Copies t
  patch {i} : t.has i → s.way.Patch t.way i (8 * s.H i)
  exterior : s.exterior ⊆ t.exterior

structure Scene (w a : Theater) (side : Bool) : Prop where
  hw : w.Online
  ha : a.Online
  inh : w.Inherits a side
  grid : Ev (Grid w.site a.site side)

theorem scene [Way.API] [SightAPI] {w a : Theater} {side : Bool}
    (hw : w.Online) (ha : a.Online) (h : w.Inherits a side) : Scene w a side := by
  refine ⟨hw, ha, h, ?_⟩
  filter_upwards [hw.climate.rig.good, ha.climate.rig.good, hw.sighted, ha.sighted,
    h.split, h.solo, h.height, h.ticks, h.inheritRows, h.patches hw ha, h.exterior hw ha]
    with _ new old ns os hs solo ht ticks cp hp he
  exact ⟨new, old, ns, os, hs, solo, ht, ticks, cp, fun hi => (hp _ hi).1, he⟩

lemma pod_width : 15 * Way.L ≤ Way.maxT := by
  norm_num [Way.L, Way.maxT]

namespace Grid

variable {s t : Site} {side : Bool} (h : Grid s t side) {i : UnitID}
include h

lemma has (hi : t.has i) : s.has i := (h.patch hi).has

lemma of_sib (hi : s.has i) (he : i.sib = side) : t.has i := by
  rwa [Site.has, he, h.height, ← he] at hi

lemma H (hi : t.has i) : s.H i = t.H i := by
  unfold Site.H
  rw [h.copies.wait i hi]

lemma pod_open (hi : s.has i) : IsOpen (pod s i) := h.ns.open_diamond hi pod_width

lemma pod_tile (hi : s.has i) : pod s i ⊆ s.tile i := Site.diamond_tile h.new hi pod_width

/-! ## Windows -/

/-- Whether there's a lane here belonging to this sibling. -/
def Owned (s : Site) (side : Bool) (x : V 4) : Prop :=
  ∃ c y i l, s.way.On c i l y ∧ putAt c y = x ∧ i.sib = side

lemma window (d : ℝ) (f : ℝ → ℝ) (hf : ∀ z, 2 ≤ z → f z ∈ Icc z (8 * z))
    {x : V 4} :
    x ∈ t.window d (f ∘ t.H) ↔ x ∈ s.window d (f ∘ s.H) ∧ Owned s side x := by
  constructor
  · rintro ⟨he, c, y, i, l, ho, rfl, hs, ht : _ < f (t.H i)⟩
    rw [← h.H ho.has] at ht
    have hp := h.patch ho.has
    have ha := ht.le.trans (hf _ (h.ns.age_high hp.has)).2
    have hn := (hp.on ha).mpr ho
    have hy := h.old.on_field ho
    rw [h.os.exterior_iff hy, ← hp.exterior hn ha, ← h.ns.exterior_iff hy] at he
    rw [← hp.size] at hs
    exact ⟨⟨he, c, y, i, l, hn, rfl, hs, ht⟩, c, y, i, l, hn, rfl, h.solo.sib ho.has⟩
  · rintro ⟨hx, c, y, i, l, hn, rfl, hb⟩
    have hi := h.of_sib hn.has hb
    obtain ⟨he, j, m, hn', hs, ht⟩ :=
      (h.ns.window_iff (fun _ hj => (hf _ (h.ns.age_high hj)).1) (h.new.on_field hn)).mp hx
    obtain ⟨rfl, rfl⟩ := h.new.unique hn hn'
    have ha := ht.le.trans (hf _ (h.ns.age_high hn.has)).2
    have hp := h.patch hi
    rw [hp.size] at hs
    refine ⟨h.exterior he, c, y, i, l, (hp.on ha).mp hn, rfl, hs, ?_⟩
    show _ < f (t.H i)
    rwa [← h.H hi]

lemma owned {x : V 4} :
    x ∈ t.aperture ↔ x ∈ s.aperture ∧ Owned s side x :=
  h.window 10 (fun z => 2 * z + 2) (fun _ hz => by constructor <;> linarith only [hz])

lemma aperture : t.aperture ⊆ s.aperture := fun _ hx => (h.owned.mp hx).1

lemma young : s.young ∩ t.aperture ⊆ t.young := fun _ hx =>
  (h.window 10 (fun z => z) (fun _ hz => ⟨le_rfl, by linarith only [hz]⟩)).mpr
    ⟨hx.1, (h.owned.mp hx.2).2⟩

lemma surround_iff {x : V 4} :
    x ∈ t.surround ↔ x ∈ s.surround ∧ Owned s side x :=
  h.window 12 (fun z => 3 * z) (fun _ hz => by constructor <;> linarith only [hz])

lemma surround : t.surround ⊆ s.surround :=
  fun _ hx => (h.surround_iff.mp hx).1

lemma beam (d : ℝ) : t.beam d ⊆ s.beam d := fun _ hx =>
  ((h.window d (fun z => 1.5 * z) (fun _ hz => by constructor <;> linarith only [hz])).mp hx).1

variable {x y : V 4} {c : Bool} {l : Stab.Laser.Ray.Label}

lemma on_aperture (hx : putAt c y ∈ t.aperture) (hn : s.way.On c i l y) :
    t.way.On c i l y ∧ i.age (y 0) ≤ 8 * s.H i := by
  obtain ⟨-, j, m, ho, -, ht⟩ := (h.os.aperture_iff (h.new.on_field hn)).mp hx
  rw [← h.H ho.has] at ht
  have hp := h.patch ho.has
  have ha : j.age (y 0) ≤ 8 * s.H j := by linarith only [ht, h.ns.age_high hp.has]
  obtain ⟨rfl, rfl⟩ := h.new.unique hn ((hp.on ha).mpr ho)
  exact ⟨ho, ha⟩

lemma carrier : EqOn s.carrier t.carrier t.aperture := by
  intro x hx
  obtain ⟨hx', c, y, i, l, hn, rfl, -⟩ := h.owned.mp hx
  have hy := h.new.on_field hn
  obtain ⟨ho, ha⟩ := h.on_aperture hx hn
  exact (h.ns.carrier_eq hy (h.ns.aperture_surround hx')).eq_of_nhds.trans <|
    ((h.patch ho.has).phase hn ha).trans
      (h.os.carrier_eq hy (h.os.aperture_surround hx)).eq_of_nhds.symm

/-! ## Protection and clearance -/

lemma G_open : IsOpen (G s t) := h.os.open_aperture.union (by
  rw [ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_iff_mem_nhds.mpr fun _ hx =>
    mem_of_superset ((h.pod_open (h.has hx.1)).mem_nhds hx.2) fun _ hy => ⟨hx.1, hy⟩)

lemma raw (hx : x ∈ G s t) : s.g x = t.g x ∧ s.T x = t.T x := by
  obtain ⟨i, hi, hx⟩ : ∃ i, t.has i ∧ x ∈ s.way.range i (8 * s.H i) := by
    rcases hx with hx | ⟨i, hi, hx⟩
    · obtain ⟨-, c, y, i, l, hn, rfl, -⟩ := h.owned.mp hx
      obtain ⟨ho, ha⟩ := h.on_aperture hx hn
      exact ⟨i, ho.has, hn.in_range ha⟩
    · exact ⟨i, hi, .inl (h.pod_tile (h.has hi) hx)⟩
  exact ⟨((h.patch hi).germ x hx).eq_of_nhds, (h.copies.germ i hi x hx).eq_of_nhds⟩

lemma cover : X ⊆ t.exterior ∪ G s t := by
  intro x hx
  rcases h.os.cover hx with he | ⟨i, hi, hd⟩
  · exact .inl he
  refine .inr (.inr ⟨i, hi, s.diamond_mono i (T := 8 * Way.L) (by norm_num [Way.L]) ?_⟩)
  rwa [Site.diamond, (h.patch hi).diamond Way.eight_le]

lemma B_open : IsOpen (B s t) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [isOpen_X.mem_nhds hx.1, Site.near_tiles h.new hx.1] with y hy hm
  exact ⟨hy, fun i hi ht => hx.2 i hi (hm i hi ht)⟩

lemma brim : Ask.run.cue.brim ⊆ B s t := by
  rintro x ⟨y, hy : rad (sp y) = 0.125, rfl⟩
  refine ⟨putAt_ne _ _, fun i hi ht => ?_⟩
  have hs := h.new.centered i hi y (Site.tile_put h.new hi ht (by rw [hy]; norm_num)).2
  rw [hy] at hs
  norm_num at hs

lemma tile_own {j : UnitID} (hi : s.has i) (hx : putAt c y ∈ s.tile i)
    (hn : s.way.On c j l y) : i = j := by
  have hy : rad (sp y) < 0.138 := h.new.on_field hn
  obtain ⟨hc, hy⟩ := Site.tile_put h.new hi hx (hy.le.trans (by norm_num))
  exact h.new.tile_own hi hc hy hn

lemma surround_B : t.surround ⊆ B s t := by
  intro x hx
  obtain ⟨-, c, y, j, l, hn, rfl, hs⟩ := h.surround_iff.mp hx
  refine ⟨putAt_ne _ _, fun i hi ht => ?_⟩
  rw [h.tile_own hi ht hn]
  exact h.of_sib hn.has hs

lemma G_B : G s t ⊆ B s t := by
  rintro x (hx | ⟨j, hj, hx⟩)
  · exact h.surround_B (h.os.aperture_surround hx)
  refine ⟨s.diamond_X j _ hx, fun i hi ht => ?_⟩
  rwa [Site.tile_disjoint h.new hi (h.has hj) ht (h.pod_tile (h.has hj) hx)]

lemma U_open : IsOpen (U s t) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨i, hi, hp, hx⟩
  exact mem_of_superset ((h.pod_open hi).mem_nhds hx) fun _ hy => ⟨i, hi, hp, hy⟩

lemma U_tile : U s t ⊆ s.tiles := by
  rintro x ⟨i, hi, -, hx⟩
  exact ⟨i, hi, h.pod_tile hi hx⟩

lemma U_safe : U s t ⊆ t.exterior \ t.surround := by
  rintro x ⟨i, hi, hp, hx⟩
  have hb : x ∉ B s t := fun hb => hp (hb.2 i hi (h.pod_tile hi hx))
  exact ⟨(h.cover (s.diamond_X i _ hx)).resolve_right (fun hg => hb (h.G_B hg)),
    fun hs => hb (h.surround_B hs)⟩

theorem layout : Layout s t side where
  ext := h.exterior
  passive hi hp _ hx :=
    let he := h.U_safe ⟨_, hi, hp, hx⟩
    ⟨he.1, fun hx' => he.2 (h.os.aperture_surround hx')⟩
  aperture := h.aperture
  carrier := h.carrier
  owned := h.owned
  active {i} hi := by
    rintro x ⟨hx, ha⟩
    refine h.owned.mpr ⟨ha, ?_⟩
    obtain ⟨-, c, y, j, l, hn, rfl, -⟩ := ha
    cases h.tile_own (h.has hi) (h.pod_tile (h.has hi) hx) hn
    exact ⟨c, y, i, l, hn, rfl, h.solo.sib hi⟩

end Grid

lemma Grid.reserve {s : Settle} {t : Site} {side : Bool} (h : Grid s.site t side) {p : Prop} :
    s.reserve p ⊆ s.site.tiles ∩ (G s.site t ∪ U s.site t) := by
  rw [Settle.reserve, ite_eq_left (Or.inr h.split)]
  rintro x ⟨i, hi, hx⟩
  refine ⟨⟨i, hi, h.pod_tile hi hx⟩, ?_⟩
  by_cases hp : t.has i
  · exact .inl (.inr ⟨i, hp, hx⟩)
  · exact .inr ⟨i, hi, hp, hx⟩

lemma Grid.U_reserve {s : Settle} {t : Site} {side : Bool} (h : Grid s.site t side) {p : Prop} :
    U s.site t ⊆ s.reserve p := by
  rw [Settle.reserve, ite_eq_left (Or.inr h.split)]
  rintro x ⟨i, hi, -, hx⟩
  exact ⟨i, hi, hx⟩

/-! ## Masking off to passive tiles -/

def bump (z : V 4) : ℝ := Real.smoothTransition (2 - 4 * rad z ^ 2)

lemma bump_cd : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_sq_rad))

lemma bump_zero {z : V 4} (hz : 1 ≤ ‖z‖) : bump z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    linarith only [one_le_pow₀ (hz.trans (norm_le_rad z)) (n := 2)])

lemma bump_one {z : V 4} (hz : ‖z‖ ≤ 0.25) : bump z = 1 := by
  have h : rad z ≤ 0.5 := by
    apply (rad_le z).trans
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hz]
  exact Real.smoothTransition.one_of_one_le (by
    linarith only [pow_le_pow_left₀ (rad_nonneg z) h 2])

def Pass (s t : Site) (x : V 4) (i : UnitID) : Prop :=
  s.has i ∧ ¬ t.has i ∧ x ∈ s.tile i

open Classical in
/-- Smooth cutoff to passive tiles. Reads affine zoom coordinates. -/
def mask (s t : Site) (x : V 4) : ℝ :=
  if h : ∃ i, Pass s t x i then
    bump (s.way.zoom h.choose (getAt h.choose.origin x))
  else 0

variable {s t : Site} {side : Bool}

lemma mask_off {x : V 4} (he : ¬ ∃ i, Pass s t x i) : mask s t x = 0 :=
  dite_eq_right he

lemma mask_zero : EqOn (mask s t) 0 (B s t) := fun _ hx => mask_off (by
  rintro ⟨i, hi, hp, ht⟩
  exact hp (hx.2 i hi ht))

namespace Grid
variable (h : Grid s t side) {i : UnitID} {y : V 4}
include h

lemma mask_on (hi : s.has i) (hp : ¬ t.has i) (hy : y ∈ s.way.tile i) :
    mask s t (putAt i.origin y) = bump (s.way.zoom i y) := by
  have hx : putAt i.origin y ∈ s.tile i := ⟨y, hy, rfl⟩
  have he : ∃ j, Pass s t (putAt i.origin y) j := ⟨i, hi, hp, hx⟩
  have e := Site.tile_disjoint h.new he.choose_spec.1 hi he.choose_spec.2.2 hx
  rw [mask, dite_eq_left he, e, getAt_putAt]

lemma mask_one : EqOn (mask s t) 1 (U s t) := by
  rintro x ⟨i, hi, hp, y, hy, rfl⟩
  rw [h.mask_on hi hp (h.new.diamond_tile hi pod_width hy)]
  obtain ⟨z, hz, rfl⟩ := hy
  have hn := Way.dia_small (Stab.Laser.Ray.dia_mono pod_width hz)
  refine bump_one ((h.new.chart_bound hi (hn.le.trans ?_)).trans ?_)
  · norm_num [Way.maxT, Way.L]
  · exact (mul_le_mul_of_nonneg_left hn.le (by norm_num)).trans (by norm_num [Way.maxT, Way.L])

lemma dy_passive (k : ℤ) {x : V 4} (hx : ∃ i, Pass s t x i) :
    mask s t (dy (k * s.ticks) x) = mask s t x := by
  obtain ⟨i, hi, hp, y, hy, rfl⟩ := hx
  have hz := (h.new.repeat_echo k).zoom hi y
  let d : ℤ := k * s.way.ticks
  have ht : y + tx (shift d) 0 ∈ s.way.tile (i.shift d) := by
    show ‖s.way.zoom _ _‖ ≤ 1
    rwa [hz]
  rw [h.mask_on hi hp hy, ← putAt_dy]
  exact (h.mask_on (i := i.shift d) hi hp ht).trans (congrArg bump hz)

lemma mask_echo : Echo s.ticks (mask s t) := by
  intro x
  by_cases hx : ∃ i, Pass s t x i
  · simpa only [one_mul] using h.dy_passive 1 hx
  by_cases hx' : ∃ i, Pass s t (dy s.ticks x) i
  · simpa only [neg_one_mul, dy_neg_dy] using (h.dy_passive (-1) hx').symm
  rw [mask_off hx, mask_off hx']

lemma mask_germ (hi : s.has i) (hp : ¬ t.has i) (hy : y ∈ s.way.tile i) :
    mask s t ∘ putAt i.origin =ᶠ[𝓝 y] bump ∘ s.way.zoom i := by
  have he := Site.near_tiles h.new (putAt_ne i.origin y)
  filter_upwards [(contDiff_putAt _).continuous.continuousAt.eventually he] with z hz
  simp only [Function.comp_apply]
  by_cases ht : z ∈ s.way.tile i
  · exact h.mask_on hi hp ht
  rw [bump_zero (not_le.mp ht).le]
  apply mask_off
  rintro ⟨j, hj, -, hjt⟩
  cases Site.tile_disjoint h.new hi hj ⟨y, hy, rfl⟩ (hz j hj hjt)
  obtain ⟨z', ht', he⟩ := hjt
  exact ht (putAt_injective _ he ▸ ht')

end Grid

namespace Scene
variable [FieldAPI] {w a : Theater} (h : Scene w a side)
include h

lemma mask_tile {i : Hy UnitID} (hi : Ev (w.site.has i)) (hp : Ev (¬ a.site.has i))
    {y : Hy (V 4)} (hy : Ev (y ∈ w.site.way.tile i)) :
    CJ w.scale.sub 1 (mask w.site a.site) (putAt i.origin y) := by
  have hr : Ev (rad (sp y) ≤ 0.14) := by
    filter_upwards [h.grid, hi, hy] with _ g hi hy
    exact (g.new.centered _ hi _ hy).le.trans (by norm_num)
  have f := h.hw.climate.rig.fare hi
  have hz : ‖w.site.way.zoom i y‖ ≲[Budget.level 1] 1 := .of_abs_le (by
    filter_upwards [hy] with _ hy
    rwa [abs_norm, abs_one])
  have hloc : ‖y - w.site.way.event i‖ ≲[Budget.level 1] 1 := by
    refine Budget.Bound.trans (.of_abs_le ?_) (f.blow hz).val
    filter_upwards [h.grid, hi] with _ g hi
    rw [g.new.blow_zoom hi]
  have hc := (f.zoom hloc).mono_budget w.level_le_sub
  apply (cj_put hr).mpr
  have hm : SmoothJetAt w.scale.sub 1 bump (w.site.way.zoom i y) :=
    JAt.of_compact (isCompact_closedBall 0 1) (fun _ _ => bump_cd.contDiffAt) (by
      filter_upwards [hy] with _ hy
      rwa [Metric.mem_closedBall, dist_zero_right])
  refine (hc.comp_left hm).congr ?_
  filter_upwards [h.grid, hi, hp, hy] with _ g hi hp hy using g.mask_germ hi hp hy

lemma mask_cj {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    CJ w.scale.sub 1 (mask w.site a.site) x := by
  by_cases he : Ev (∃ i, Pass w.site a.site x i)
  · obtain ⟨i, he⟩ := ev_exists.mp he
    obtain ⟨hi, hp⟩ := ev_and.mp he
    obtain ⟨hp, hy⟩ := ev_and.mp hp
    obtain ⟨y, hy⟩ := ev_exists.mp hy
    obtain ⟨hy, he⟩ := ev_and.mp hy
    refine ((h.mask_tile hi hp hy).congr_point (he.mono fun e => congrArg dir e)).congr ?_
    filter_upwards [he] with _ e
    rw [e]
  · apply CJ.change (f := 0) JAt.zero
    filter_upwards [hx, ev_not.mpr he, h.grid] with _ hx he g
    have hb : x ∈ B w.site a.site :=
      ⟨hx, fun i hi ht => by_contra fun hp => he ⟨i, hi, hp, ht⟩⟩
    exact (g.B_open.eventually_mem hb).mono fun _ hy => mask_zero hy

lemma masked {f : Hy Fabric} (hf : Fleck w f) :
    Fleck w (fun x => mask w.site a.site x • f x) := by
  constructor
  · filter_upwards [h.grid, hf.1] with _ g hf
    exact ⟨fun _ => by dsimp only; rw [g.mask_echo, hf.1], by rw [hf.2, smul_zero]⟩
  · intro x hx n
    simpa only [one_mul, CJ] using (h.mask_cj hx).smul (hf.2 x hx n)

end Scene

open Render (gravLin rj1 rj2)
open House (lin cut)

lemma p_congr {E : Type} [Zero E] {f g : V 4 → E} {x : V 4} (e : f x = g x) :
    puncture f x = puncture g x := by
  unfold puncture indicator
  split <;> first | exact e | rfl

lemma baseLin_congr (m : Bank.Mint) {f g : Fabric} {x : V 4}
    (e : f =ᶠ[𝓝 x] g) : m.baseLin f 0 0 x = m.baseLin g 0 0 x := by
  have el : lin m.d m.g f =ᶠ[𝓝 x] lin m.d m.g g := by
    filter_upwards [e.eventuallyEq_nhds] with _ he
    apply p_congr
    simp only [rj1, WJ.j1_congr he]
  have ec : cut m.d m.g (lin m.d m.g f) x = cut m.d m.g (lin m.d m.g g) x := by
    apply p_congr
    simp only [rj1, WJ.j1_congr el]
  have eg : gravLin m.g f x = gravLin m.g g x := by
    unfold Render.gravLin
    apply p_congr
    simp only [rj2, WJ.j2_congr e]
  apply p_congr
  simp only [add_zero, Pi.add_apply, ec, eg]

/-- Restrict the Rim tile solver to the passive region. -/
theorem Scene.map [FieldAPI] [Rim.RestoreAPI] {w a : Theater} (h : Scene w a side) :
    Plain.Map w a (G w.site a.site) (U w.site a.site) (B w.site a.site) where
  cover := h.grid.mono fun g =>
    ⟨g.G_open, g.cover, fun _ hx => (g.raw hx).1, fun _ hx => (g.raw hx).2⟩
  tile f hf _ := by
    obtain ⟨g, hg, he⟩ := Rim.RestoreAPI.tile h.hw f hf
    refine ⟨_, h.masked hg, ?_⟩
    filter_upwards [he, h.grid] with _ he k
    have hz : EqOn (fun x => mask w.site a.site x • g x) 0 (B w.site a.site) := by
      intro x hx
      simp only [mask_zero hx, Pi.zero_apply, zero_smul]
    refine ⟨hz.mono k.G_B, hz, fun x hx => ?_⟩
    rw [← he (k.U_tile hx), Site.Lin, neg_zero]
    apply baseLin_congr
    filter_upwards [k.U_open.eventually_mem hx] with _ hy
    simp only [k.mask_one hy, Pi.one_apply, one_smul]

/-! ## The old shift on the new exterior -/

lemma Grid.twist {E : Type} [AddCommGroup E] [Module ℝ E] (h : Grid s t side)
    {Ω Ω' : Set (V 4)} (he : Ω ⊆ Ω') (hd : MapsTo (dy t.ticks) Ω' Ω')
    {f : Duo (V 4 → E)} (hf : Twist t 1 Ω' f) :
    Twist s 1 Ω f := by
  intro x hx b
  have aux (k : ℕ) (y : V 4) (hy : y ∈ Ω') :
      f b (dy (t.ticks * k : ℕ) y) = f b y := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.cast_add, dy_add, ih _ (hd hy), hf y hy, Spin.unit]
  obtain ⟨k, hk⟩ := h.ticks
  rw [Spin.unit, hk, aux k x (he hx)]

lemma wt (s : Site) (x : V 4) : s.weight 1 x = 1 :=
  s.weight_unit (norm_one) x

namespace Scene

variable {w a : Theater} (h : Scene w a side) {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

include h

lemma sound {f : Hy (Duo (V 4 → E))} {Ω Ω' : Hy (Set (V 4))}
    (hf : Sound a .run Ω' f)
    (he : Ev (Ω ⊆ Ω' ∧ MapsTo (dy a.site.ticks) Ω' Ω')) :
    Sound w .run Ω f where
  twist := by
    filter_upwards [h.grid, he, hf.twist] with _ g he ht using g.twist he.1 he.2 ht
  support := .of_forall fun _ _ hn => (hn trivial).elim
  jets b x hx := by
    rw [h.inh.sub]
    simpa only [Ask.z, wt] using hf.jets b x (by
      filter_upwards [he, hx] with _ he hx using he.1 hx)

lemma slow {f : Hy (Duo (V 4 → E))} (hf : Slow a .run f) :
    Slow w .run f :=
  h.sound hf (h.grid.mono fun g => ⟨g.exterior, fun _ => g.os.dy_tick.mpr⟩)

lemma tape {f : Hy (Duo (V 4 → E))} (hf : Tape a .run f) :
    Tape w .run f where
  toSound := h.sound hf.toSound (.of_forall ⟨Subset.rfl, fun _ => (dy_eq_zero _).not.mpr⟩)
  puncture := hf.puncture
  quiet := by
    filter_upwards [hf.quiet, h.inh.reserve h.hw h.ha] with _ hf he
    rw [show (Ask.run.pin = true) = False from propext (by decide)] at hf
    exact fun x hx => hf x (he _ hx)

lemma wave {f : Hy (Duo (V 4 × ℝ → E))} (hf : Wave a .run n f) :
    Wave w .run n f where
  twist := by
    filter_upwards [h.grid, hf.twist] with _ g ht
    exact fun θ => g.twist g.exterior (fun _ => g.os.dy_tick.mpr) (ht θ)
  support := .of_forall fun _ _ hn => (hn trivial).elim
  jets b x θ hx := by
    rw [h.inh.sub]
    simpa only [Ask.z, wt] using hf.jets b x θ (by
      filter_upwards [h.grid, hx] with _ g hx using g.exterior hx)
  lane d hd := by
    filter_upwards [h.grid, hf.lane d hd] with _ g hl x hx hn
    exact hl x (g.exterior hx) (fun h => hn (g.beam d h))
  decay b c i y θ hy := by
    by_cases ha : Ev (putAt c y ∈ a.site.aperture)
    · rw [h.inh.sub]
      simpa only [Ask.z, wt] using hf.decay b c i y θ (by
        filter_upwards [h.grid, hy, ha] with _ g hy ha
        obtain ⟨he, l, hn⟩ := hy
        exact ⟨g.exterior he, l, (g.on_aperture ha hn).1⟩)
    · apply CJfast.change (u := 0) JAt.zero
      filter_upwards [ev_not.mpr ha, hf.lane 1 one_pos, hy, h.grid] with _ ha hl hy g
      have he := hl _ (g.exterior hy.1) (fun h => ha (g.os.beam_aperture (by norm_num) h))
      exact (continuousAt_fst.eventually he).mono fun p hp => hp b p.2
  music := by
    obtain ⟨m, hm⟩ := hf.music
    refine ⟨m, ?_⟩
    filter_upwards [h.grid, hm] with _ g hm using fun x hx => hm x (g.exterior hx)

lemma row {u : Hy (Duo Film)} (hu : Row a .run n u) : Row w .run n u where
  g := h.slow hu.g
  p := ⟨h.slow hu.p.toSound, by
    filter_upwards [h.grid, hu.p.lane] with _ g hl x hx hn
    exact hl x (g.exterior hx) (fun h => hn (g.surround h))⟩
  β := h.tape hu.β
  j := h.tape hu.j
  q i := by rw [h.inh.sub]; exact hu.q i
  fixed := hu.fixed
  faint := fun hp => (Bool.false_ne_true hp).elim
  unpinned := hu.unpinned
  v := h.wave hu.v
  odd := hu.odd
  two := hu.two

open Stab.Laser Stab.Laser.GlobalK

/-- Still legal with more lanes, different period, smaller exterior. -/
theorem shift {u : Hist (Duo Film)} (hu : Shift a .run n @u) :
    Shift w .run n u := by
  induction hu with
  | zero => exact .zero
  | mono hm hp hr => exact .mono hm hp (h.row hr)
  | add _ _ hx hy => exact hx.add hy
  | congr _ e hx => exact hx.congr e

end Scene

/-! ## Shifts from plain corrections -/

open Stab.Laser Stab.Laser.GlobalK Optic.Plain

/-- A triple of simultaneous corrections. -/
structure Dots (w a : Theater) (n : ℕ)
    (g : Hy (ℝ → Fabric)) (β : Hy (ℝ → Cmd)) (j : Hy (ℝ → Fabric)) : Prop where
  dg : Dot w n g
  dβ : Dot w n β
  dj : Dot w n j
  gG : Quiet (G w.site a.site) g
  βG : Quiet (G w.site a.site) β
  jG : Quiet (G w.site a.site) j
  gB : Quiet (B w.site a.site) g
  β_tiles : Quiet w.site.tiles β
  jU : Quiet (U w.site a.site) j

namespace Dots

variable {w a : Theater} {n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma sound {f : Hy (V 4 → E)} (hf : Fleck w f)
    {Ω : Hy (Set (V 4))} (he : Ev (Ω ⊆ X)) :
    Sound w .run Ω (fun _ => f) where
  twist := by
    filter_upwards [hf.1] with _ hf
    exact fun x _ b => (hf.1 x).trans (Spin.unit (fun _ => f x) b).symm
  support := .of_forall fun _ _ hn => (hn trivial).elim
  jets _ x hx := by
    simpa only [Ask.z, wt, pow_zero] using hf.2 x (by
      filter_upwards [he, hx] with _ he hx using he hx) 0

lemma wide {f : Hy (V 4 → E)} (hf : Fleck w f) :
    Wide w .run (fun _ => f) :=
  ⟨sound hf (.of_forall fun h => h), hf.1.mono fun h _ => h.2⟩

end

variable {g j : Hy (ℝ → Fabric)} {β : Hy (ℝ → Cmd)}

lemma row (d : Dots w a n g β j) (h : Scene w a side) (ℓ : ℝ) :
    Row w .run n (fun _ => Film.mk (g ℓ) 0 0 (β ℓ) (j ℓ) 0) where
  g := sound (d.dg.fleck ℓ) (h.grid.mono fun k => k.ns.exterior_X)
  p := Phase.zero
  β := ⟨wide (d.dβ.fleck ℓ), by
    filter_upwards [d.β_tiles, h.grid] with _ hb k x hx _
    exact hb x (k.reserve hx).1 ℓ⟩
  j := ⟨wide (d.dj.fleck ℓ), by
    filter_upwards [d.jG, d.jU, h.grid] with _ hg hu k x hx _
    exact (k.reserve hx).2.elim (fun hx => hg x hx ℓ) (fun hx => hu x hx ℓ)⟩
  q _ := Budget.Bound.zero
  fixed hp := (Bool.false_ne_true hp).elim
  faint hp := (Bool.false_ne_true hp).elim
  unpinned _ := .of_forall fun _ => rfl
  v := Wave.zero
  odd ho := by
    filter_upwards [d.dg.odd ho, d.dβ.odd ho, d.dj.odd ho] with _ hg hb hj _
    rw [hg, hb, hj]
    rfl
  two _ := .of_forall fun _ => rfl

lemma poly (d : Dots w a n g β j) :
    ∃ k : ℕ, Ev (P1 k fun ℓ => Film.mk (g ℓ) 0 0 (β ℓ) (j ℓ) 0) := by
  obtain ⟨r, hr⟩ := d.dg.poly
  obtain ⟨p, hp⟩ := d.dβ.poly
  obtain ⟨q, hq⟩ := d.dj.poly
  refine ⟨max r (max p q), ?_⟩
  filter_upwards [hr, hp, hq] with _ hr hp hq
  unfold Film.mk
  exact ((hr.mono (by omega)).prodMk (.prodMk .zero .zero)).prodMk
    ((hp.mono (by omega)).prodMk ((hq.mono (by omega)).prodMk .zero))

lemma sweep_twice {k : ℕ} {u : ℝ → Film} (hu : P1 k u) :
    sweep n (fun (i : Fin (k + 1)) _ => u i.val) =
      twice (fun b => b ^ n • u (Real.log b)) := by
  funext b _
  simp only [sweep, logmix, pmix, raise, Finset.sum_apply, Pi.smul_apply, twice]
  rw [hu.interp (Real.log b), ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma shift (d : Dots w a n g β j) (h : Scene w a side) :
    Shift w .run n (twice (Plain.row n g β j)) := by
  obtain ⟨k, hk⟩ := d.poly
  let v : Hy (ℝ → Film) := fun ℓ => Film.mk (g ℓ) 0 0 (β ℓ) (j ℓ) 0
  refine (Shift.sweep (v := fun (i : Fin (k + 1)) _ => v i.val) (fun i => d.row h i.val)).congr ?_
  filter_upwards [hk] with _ hp using sweep_twice (n := n) (u := v) hp

end Dots

end

open Stab.Laser Stab.Laser.GlobalK WJ EAlg Games Optic.Plain

local notation "V4" => V 4

/-! ## Ordinary residual comparison -/

abbrev src (s : Site) (k : ℕ) (y : ℝ → Film) :=
  (Head.run s).source k 0 (twice y)

/-- All three order k conditions, allowing a smaller region
for the eikonal equation. -/
structure Hits (s : Site) (Ω : Set V4) (k : ℕ) (y : ℝ → Film) : Prop where
  mean (ℓ i) : (src s k y ℓ i).1 = 0
  phase (ℓ i) (z : V4) : z ∈ Ω → (src s k y ℓ i).2.1 z = 0
  wave (ℓ i) (z : V4) : z ∈ s.young → ∀ θ, (src s k y ℓ i).2.2 (z, θ) = 0

/-- Exactly matching all plain data on the guard, oscillations
everywhere, phase on the old aperture. -/
structure Echoes (s t : Site) (y x : ℝ → Film) : Prop where
  same : ∀ z ∈ G s t, ∀ b, (y b).g z = (x b).g z ∧
    (y b).β z = (x b).β z ∧ (y b).j z = (x b).j z
  wave (b) : (y b).v = (x b).v
  phase (b) : EqOn (y b).p (x b).p t.aperture

def Hush (y : ℝ → Film) (z : V4) : Prop :=
  ∀ᶠ z in 𝓝 z, ∀ b θ, (y b).v (z, θ) = 0

/-- The pointwise part of our invariant. -/
structure Match (s t : Site) (n : ℕ) (y x : ℝ → Film) : Prop extends Echoes s t y x where
  sync : ∀ z ∈ t.exterior, Weak n (fun b => R s (y b) z - R t (x b) z)
  hush : ∀ z ∈ t.exterior, z ∉ t.aperture → Hush x z

variable {n k : ℕ} {side : Bool}

section
variable {s t : Site} {x y : ℝ → Film} {z : V4}

lemma Echoes.args [Bank.API] (e : Echoes s t y x) (h : Grid s t side)
    {c : Bool} (hz : putAt c z ∈ t.aperture) (b θ : ℝ) :
    (y b).args s c b (z, θ) = (x b).args t c b (z, θ) := by
  have hp := h.os.open_aperture.eventually_mem hz
  have he := hp.mono fun _ hz => e.same _ (.inl hz) b
  have hr := hp.mono fun _ hz => h.raw (.inl hz)
  have hc := (contDiff_putAt c).continuous.continuousAt (x := z)
  simp only [Film.args, Bank.Mint.args, e.wave]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ (j2_congr ?_))) (Prod.ext (jCov_congr ?_) rfl)
  · exact congrArg₂ (· + ·)
      (Bank.par_local (hr.mono fun _ hr => hr.1) (hr.mono fun _ hr => hr.2))
      (Bank.dp_congr (he.mono fun _ he => he.2.1)
        (congrArg Neg.neg he.self_of_nhds.2.2))
  · exact hc.eventually (he.mono fun _ he => he.1)
  · exact hc.eventually (hp.mono fun _ hz => congrArg₂ (· + ·) (h.carrier hz) (e.phase b hz))

set_option backward.isDefEq.respectTransparency.types false in
lemma Echoes.transfer [Bank.API] (e : Echoes s t y x) (h : Grid s t side)
    (hz : z ∈ t.aperture) (k : ℕ) (ℓ : ℝ) (i : Bool) :
    (src s k y ℓ i).1 z = (src t k x ℓ i).1 z ∧
    (src s k y ℓ i).2.1 z = (src t k x ℓ i).2.1 z ∧
    ∀ θ, (src s k y ℓ i).2.2 (z, θ) = (src t k x ℓ i).2.2 (z, θ) := by
  have he : putAt (chart z) (getAt (chart z) z) ∈ t.aperture := by
    rwa [chart_put (h.os.exterior_X hz.1)]
  simp only [src, Head.source, separate, Head.run, ite_eq_left hz.1, ite_eq_left (h.aperture hz).1,
    Head.waveCf, Head.phaseCf, project, Head.wave, Head.phase, Bool.false_eq_true, ↓reduceIte,
    twice, e.args h he, implies_true, and_self]

lemma Hush.waveCf (hq : Hush y z) (hz : z ≠ 0)
    (k : ℕ) (ℓ : ℝ) (i : Bool) (θ : ℝ) :
    (Head.run s).waveCf k 0 (twice y) ℓ i (z, θ) =
      cf k (fun b => R s (y b) z) ℓ := by
  have zero (b : ℝ) :
      jFast (fun p => (y b).v (putAt (chart z) p.1, p.2)) (getAt (chart z) z, θ) = 0 := by
    refine (jFast_congr ?_).trans (jFast_zero _)
    have he := (contDiff_putAt (chart z)).continuous.continuousAt (x := getAt (chart z) z)
    rw [ContinuousAt, chart_put hz] at he
    exact (continuousAt_fst.eventually (he.eventually hq)).mono fun p hp => hp b p.2
  simp only [Head.waveCf, project, Head.wave, Head.run, Bool.false_eq_true, ↓reduceIte, twice,
    Film.args, Bank.Mint.args, zero, QForm.Del_no_amp]
  rfl

lemma Hush.source (hq : Hush y z) (hz : z ≠ 0) (he : z ∈ s.exterior)
    (k : ℕ) (ℓ : ℝ) (i : Bool) :
    (src s k y ℓ i).1 z = cf k (fun b => R s (y b) z) ℓ ∧
    ∀ θ, (src s k y ℓ i).2.2 (z, θ) = 0 := by
  have he' : z ∈ (Head.run s).site.exterior := he
  simp only [src, Head.source, separate, ite_eq_left he', hq.waveCf hz,
    average_const, sub_self, implies_true, and_self]

namespace Match

variable (e : Match s t n y x)
include e

lemma hush' (hz : z ∈ t.exterior) (ha : z ∉ t.aperture) : Hush y z :=
  (e.hush z hz ha).mono fun _ h b θ => by rw [e.wave]; exact h b θ

variable (h : Grid s t side) (hk : k < n) (hx : Hits t t.aperture k x)
include h hk hx

lemma off (hz : z ∈ t.exterior) (ha : z ∉ t.aperture) :
    cf k (fun b => R s (y b) z) = 0 := by
  rw [cf_eq_of_weak_sub ((e.sync z hz).mono hk)]
  funext ℓ
  rw [← ((e.hush z hz ha).source (h.os.exterior_X hz) hz k ℓ false).1, hx.mean]
  rfl

/-- All exterior conditions transfer -- except for the eikonal
equation on the new apertures, left for the interior coupling. -/
theorem hits [Bank.API] : Hits s t.aperture k y where
  mean ℓ i := by
    funext z
    by_cases ha : z ∈ t.aperture
    · rw [(e.transfer h ha k ℓ i).1, hx.mean]
    by_cases he : z ∈ s.exterior
    · have hz := h.exterior he
      rw [((e.hush' hz ha).source (h.os.exterior_X hz) he k ℓ i).1, e.off h hk hx hz ha]
      rfl
    · exact ite_eq_right he
  phase ℓ i z ha := (e.transfer h ha k ℓ i).2.1.trans (hx.phase ℓ i z ha)
  wave ℓ i z hy θ := by
    by_cases ha : z ∈ t.aperture
    · rw [(e.transfer h ha k ℓ i).2.2, hx.wave ℓ i z (h.young ⟨hy, ha⟩)]
    · have hz := h.exterior hy.1
      exact ((e.hush' hz ha).source (h.os.exterior_X hz) hy.1 k ℓ i).2 θ

end Match

/-- Where tapes are absent, plain residual is the raw wave expression
needed for the passive packet. -/
lemma bare [Bank.API] {y : Film} (hz : z ≠ 0)
    (ht : ∀ᶠ z in 𝓝 z, y.β z = 0 ∧ y.j z = 0) :
    Bank.form.resid (project s.mint.par z, project (fun c => j2 (y.g ∘ putAt c)) z) =
      R s y z := by
  have hd : Bank.dp (chart z) y.β (-y.j) (getAt (chart z) z) = 0 := by
    refine (Bank.dp_congr ?_ ?_).trans (Bank.dp_zero _ _)
    · rw [chart_put hz]; exact ht.mono fun _ h => h.1
    · rw [chart_put hz, Pi.neg_apply, ht.self_of_nhds.2, neg_zero]; rfl
  simp only [R, project, Bank.Mint.param, hd, add_zero]

end

/-! ## Hyper histories -/

abbrev Profile (w : Theater) (side : Bool) (y : Hist Film) :=
  Form w .run (w.site.lantern (Gain.tip side)) 0 (twice y)

abbrev Sharp (w : Theater) (n : ℕ) (y : Hist Film) :=
  Accuracy w .run n n 0 (twice y)

/-- The invariant. -/
structure Accord (w a : Theater) (side : Bool) (n : ℕ) (y x : Hist Film) : Prop where
  py : Profile w side y
  px : Profile a side x
  echoes : Ev (Echoes w.site a.site y x)
  tiny : Diff w y x
  sync : Sync w a n y x

variable {w a : Theater} {x x' y y' : Hist Film}

lemma Sharp.hits (hx : Sharp a n x) :
    Ev (∀ k < n, Hits a.site a.site.aperture k x) := by
  apply (eventually_all_finite (finite_Iio n)).mpr
  intro k hk
  filter_upwards [hx.mean k hk, hx.phase k hk, hx.wave k hk] with _ m p v using ⟨m, p, v⟩

namespace Accord

lemma same (e : Accord w a side n y x) : Same (G w.site a.site) y x :=
  e.echoes.mono fun h => h.same

lemma matches_at (e : Accord w a side n y x) (h : Scene w a side) :
    Ev (Match w.site a.site n y x) := by
  filter_upwards [e.echoes, e.sync, e.px.u_shift.off_beam one_pos, h.grid]
    with _ ee sy hu k
  refine ⟨ee, sy, fun z hz ha => ?_⟩
  have hm := k.os.beam_aperture (show (1 : ℝ) ≤ 10 by norm_num)
  exact (hu z hz (fun h => ha (hm h))).mono fun _ h b => h b false

theorem linked (e : Accord w a side n y x) (h : Scene w a side) : Linked w a y x where
  tail := e.tiny.g
  wave := e.echoes.mono fun e => e.wave
  phase := e.echoes.mono fun e => e.phase
  silent := (e.matches_at h).mono fun m b z hz ha => (m.hush z hz ha).self_of_nhds b
  active := e.echoes.mono fun e b i hi _ hz => (e.same _ (.inr ⟨i, hi, hz⟩) b).1

lemma hits [Bank.API] (e : Accord w a side n y x) (h : Scene w a side)
    (hx : Sharp a n x) (hk : k < n) :
    Ev (Hits w.site a.site.aperture k y) := by
  filter_upwards [e.matches_at h, h.grid, hx.hits]
    with _ m g hx using m.hits g hk (hx _ hk)

lemma owned [Bank.API] (e : Accord w a side (n + 1) y x) (h : Scene w a side)
    (hx : Sharp a (n + 1) x) :
    eik w n a.site.aperture y :=
  (e.hits h hx (Nat.lt_succ_self n)).mono fun e => e.phase

lemma sharpen [Bank.API] (e : Accord w a side (n + 1) y x) (h : Scene w a side)
    (hx : Sharp a (n + 1) x) (hy : Sharp w n y) (hp : eik w n w.site.aperture y) :
    Sharp w (n + 1) y where
  mean _ hk := (e.hits h hx hk).mono fun e => e.mean
  phase k hk := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hy.phase k hk
    · exact hp
  wave _ hk := (e.hits h hx hk).mono fun e => e.wave

lemma passive [Bank.API] [Plain.API] (e : Accord w a side n y x) (h : Scene w a side)
    (hx : Sharp a n x) :
    Ev (∀ z ∈ U w.site a.site, (∀ b, ContDiffAt ℝ ∞ (y b).g z) ∧
      let p := project w.site.mint.par z
      (∀ᶠ b in 𝓝[≠] (0:ℝ), Bank.Sound p ((y b).g z)) ∧
      Weak n (fun b => Bank.form.resid (p, project
        (fun c => j2 ((y b).g ∘ putAt c)) z))) := by
  have hl := Plain.API.lift h.hw h.ha h.inh e.px e.tiny n
  filter_upwards [hl, e.matches_at h, h.grid, hx.hits, e.py.u_shift.reserve_quiet]
    with _ hl m g hx ht z hz
  obtain ⟨he, ha⟩ := g.U_safe hz
  obtain ⟨liftR, hc, hs⟩ := hl z he
  have hr := liftR fun k hk =>
    m.off g hk (hx k hk) he (fun h => ha (g.os.aperture_surround h))
  refine ⟨hc, hs, hr.congr (.of_forall fun b => ?_)⟩
  refine (bare (g.os.exterior_X he) ?_).symm
  exact (g.U_open.eventually_mem hz).mono fun _ hz => ht _ (g.U_reserve hz) b false

end Accord

/-! ## Operations on the invariant -/

lemma Change.after {u : Hist Film} (dx : Change w n (u - y)) (dy : Change w n (y - x)) :
    Change w n (u - x) :=
  (dx.add dy).congr (.of_forall (funext fun _ => funext fun _ => sub_add_sub_cancel ..))

lemma Change.plus {d : Hist Film} (hd : Change w n d) (x : Hist Film) :
    Change w n ((x + d) - x) :=
  hd.congr (.of_forall (funext fun _ => funext fun _ => (add_sub_cancel_left ..).symm))

lemma Profile.step (hy : Profile w side y) (hn : 2 ≤ n) (d : Change w n (y' - y)) :
    Profile w side y' where
  amplitude := hy.amplitude
  start h := ((d.weaken hn).add (hy.start h)).congr
    (.of_forall (funext fun _ => funext fun _ => sub_add_sub_cancel ..))
  absent := hy.absent
  back := hy.back
  active h := (Bool.false_ne_true h).elim

namespace Accord

theorem start [Plain.API] (h : Scene w a side) (py : Profile w side y)
    (px : Profile a side x) (he : Ev (y = x)) : Accord w a side 2 y x := by
  have ht : Diff w y x := by
    constructor <;> refine Tail.zero.congr (he.mono fun e => ?_) <;>
      (funext b; rw [e]; exact (sub_self _).symm)
  refine ⟨py, px, he.mono fun e => ?_, ht, Plain.API.start h.hw h.ha h.inh px ht⟩
  rw [e]
  exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ _ => rfl⟩

lemma both [Plain.API] (e : Accord w a side n y x) (h : Scene w a side)
    (hn : 2 ≤ n) {d : Hist Film} (dd : Change a n d) : Accord w a side n (y + d) (x + d) where
  py := e.py.step hn (h.shift (dd.plus y))
  px := e.px.step hn (dd.plus x)
  echoes := e.echoes.mono fun ee => by
    constructor
    · intro z hz b
      obtain ⟨eg, eb, ej⟩ := ee.same z hz b
      simp only [Pi.add_apply, map_add, eg, eb, ej, and_self]
    · intro b
      simp only [Pi.add_apply, map_add, ee.wave]
    · intro b z hz
      simp only [Pi.add_apply, map_add, ee.phase b hz]
  tiny := by
    constructor <;> simp only [Pi.add_apply, map_add, add_sub_add_right_eq_sub]
    · exact e.tiny.g
    · exact e.tiny.β
    · exact e.tiny.j
  sync := Plain.API.changeBoth h.hw h.ha h.inh hn e.px e.tiny e.sync dd

/-- Tentative move in lockstep. -/
theorem follow [Plain.API] (e : Accord w a side n y x) (h : Scene w a side)
    (hn : 2 ≤ n) (dx : Change a n (x' - x)) :
    Accord w a side n (y + (x' - x)) x' := by
  simpa only [add_sub_cancel] using e.both h hn dx

variable {g j : Hy (ℝ → Fabric)} {β : Hy (ℝ → Cmd)}

/-- After a correction synchronizing the next order. -/
theorem plus (e : Accord w a side n y x) (h : Scene w a side)
    (hn : 2 ≤ n) (d : Dots w a n g β j)
    (hs : Sync w a (n + 1) (y + row n g β j) x) :
    Accord w a side (n + 1) (y + row n g β j) x where
  py := e.py.step hn (Change.plus (d.shift h) _)
  px := e.px
  echoes := by
    filter_upwards [e.echoes, d.gG, d.βG, d.jG] with _ ee hg hb hj
    constructor
    · intro z hz b
      simpa only [Pi.add_apply, map_add, row, map_smul, Film.g_mk, Film.β_mk, Film.j_mk,
        Pi.smul_apply, hg z hz, hb z hz, hj z hz, smul_zero, add_zero] using ee.same z hz b
    · intro b
      simpa only [Pi.add_apply, map_add, row, map_smul, Film.v_mk, smul_zero, add_zero]
        using ee.wave b
    · intro b
      simpa only [Pi.add_apply, map_add, row, map_smul, Film.p_mk, smul_zero, add_zero]
        using ee.phase b
  tiny := by
    constructor <;> simp only [Pi.add_apply, map_add, add_sub_right_comm]
    · exact e.tiny.g.add (d.dg.tail.mono hn)
    · exact e.tiny.β.add (d.dβ.tail.mono hn)
    · exact e.tiny.j.add (d.dj.tail.mono hn)
  sync := hs

end Accord

structure Touch (t : Site) (y' y : ℝ → Film) : Prop where
  g (b) : (y' b).g = (y b).g
  β (b) : (y' b).β = (y b).β
  j (b) : (y' b).j = (y b).j
  v (b) : (y' b).v = (y b).v
  p (b) : EqOn (y' b).p (y b).p t.aperture

lemma touch {t : Site} {y' y : ℝ → Film}
    (h : ∀ b, ∃ p, y' b = y b + tweak p ∧ EqOn p 0 t.aperture) :
    Touch t y' y := by
  constructor <;> intro b <;> obtain ⟨_, e, hp⟩ := h b <;> rw [e, map_add]
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _
  · intro z hz
    rw [Pi.add_apply, tweak, Film.p_mk, hp hz, Pi.zero_apply, add_zero]

/-- Phase alone may change with no effect on the residual matching. -/
theorem Accord.retouch (e : Accord w a side n y x) (hk : 2 ≤ k)
    (dy : Change w k (y' - y)) (t : Ev (Touch a.site y' y)) :
    Accord w a side n y' x where
  py := e.py.step hk dy
  px := e.px
  echoes := by
    filter_upwards [e.echoes, t] with _ ee t
    refine ⟨?_, fun b => (t.v b).trans (ee.wave b), fun b => (t.p b).trans (ee.phase b)⟩
    simpa only [t.g, t.β, t.j] using ee.same
  tiny :=
    ⟨e.tiny.g.congr (t.mono fun t => funext fun b => by rw [t.g]),
     e.tiny.β.congr (t.mono fun t => funext fun b => by rw [t.β]),
     e.tiny.j.congr (t.mono fun t => funext fun b => by rw [t.j])⟩
  sync := by
    filter_upwards [e.sync, t] with _ hs t
    simpa only [R, t.g, t.β, t.j] using hs

/-! ## Brim and correction -/

lemma Accord.align (e : Accord w a side n y x) (h : Scene w a side) :
    Rim.Align w a y x where
  g := e.tiny.g
  β := e.tiny.β
  j := e.tiny.j
  split := by
    filter_upwards [e.matches_at h, h.grid] with _ m k z hz
    by_cases ha : z ∈ a.site.aperture
    · right
      filter_upwards [k.os.open_aperture.eventually_mem ha] with z ha
      obtain ⟨hg, ht⟩ := k.raw (.inl ha)
      refine ⟨hg, ht, k.carrier ha, fun b => ?_⟩
      obtain ⟨eg, eβ, -⟩ := m.same z (.inl ha) b
      exact ⟨eg, eβ, m.phase b ha, fun θ => congrFun (m.wave b) _⟩
    · left
      filter_upwards [m.hush z (k.exterior hz) ha] with z hz b θ
      rw [m.wave]
      exact ⟨hz b θ, hz b θ⟩

abbrev Trim (w : Theater) (n : ℕ) (y : Hist Film) :=
  Rim.OK w .run n n 0 (twice y)

lemma Right.trim (hy : Right w side n y) : Trim w n y :=
  hy.rim (by decide)

/-- If the old history has advanced further than the match, one
triple of corrections both brings the match to the next order and
repairs the gauge boundary condition (even allowing further phase
changes, when advancing from a ready history). -/
theorem Accord.correct [Rim.RestoreAPI] [FieldAPI] [Plain.API] {prev : Hist Film}
    (e : Accord w a side n y x) (h : Scene w a side) (hn : 2 ≤ n)
    (hp : Right w side n prev) (hx : Right a side (n + 1) x)
    (hm : Rim.Muffled a (n + 1) (x a.scale.a)) :
    ∃ (g : Hy (ℝ → Fabric)) (β : Hy (ℝ → Cmd)) (j : Hy (ℝ → Fabric)), Dots w a n g β j ∧
      Accord w a side (n + 1) (y + row n g β j) x ∧
      ∀ y' : Hist Film, Ev (Touch a.site y' (y + row n g β j)) →
        Accord w a side (n + 1) y' x → Change w n (y' - prev) → Trim w (n + 1) y' := by
  obtain ⟨k, β, hk, hf, ho, ht, hβ, close⟩ :=
    Rim.RestoreAPI.adjust h.hw h.ha h.inh hn e.px e.py (e.align h)
  have dβ : Dot w n β := ⟨⟨k, hk⟩, hf, ho⟩
  have q : Quiet (G w.site a.site) β := by
    filter_upwards [e.same, hβ, h.grid] with _ es hb k z hz
    apply hb
    filter_upwards [k.G_open.eventually_mem hz] with z hz
    exact ⟨(k.raw hz).1, (k.raw hz).2, fun b => ⟨(es z hz b).1, (es z hz b).2.1⟩⟩
  obtain ⟨g, j, dg, dj, gG, jG, jU, gB, sy⟩ :=
    Plain.API.correct h.hw h.ha h.inh hn e.px e.tiny e.sync h.map e.same dβ q
  have d : Dots w a n g β j := ⟨dg, dβ, dj, gG, q, jG, gB, ht, jU⟩
  refine ⟨g, β, j, d, e.plus h hn d sy, fun y' t e' dy => ?_⟩
  refine close y' e'.py (e'.align h) ?_ hx.trim hm prev hp.form hp.trim dy
  filter_upwards [t, gB, h.grid] with _ t gB k z hz
  filter_upwards [k.B_open.eventually_mem (k.brim hz)] with z hz b
  simp only [t.g, t.β, Pi.add_apply, map_add, row, map_smul, Film.g_mk, Film.β_mk,
    Pi.smul_apply, gB z hz, smul_zero, add_zero, and_self]

/-! ## Assembly -/

lemma Right.sharp (hy : Right w side n y) : Sharp w n y where
  mean := hy.accuracy.mean
  phase := hy.accuracy.phase
  wave k hk := hy.accuracy.wave k (by unfold earlyEnd; split; omega; exact hk)

lemma Right.stable [Splice] (hy : Right w side n y) (hw : w.Online) (dy : Change w n (y' - y)) :
    Sharp w n y' := by
  have st (k : ℕ) (hk : k < n) :
      Ev (source w .run k 0 (twice y') = source w .run k 0 (twice y)) :=
    Splice.stable hw hy.form dy hk
  constructor
  · intro k hk
    filter_upwards [st k hk, hy.sharp.mean k hk] with _ he hm
    rwa [he]
  · intro k hk
    filter_upwards [st k hk, hy.sharp.phase k hk] with _ he hp
    rwa [he]
  · intro k hk
    filter_upwards [st k hk, hy.sharp.wave k hk] with _ he hv
    rwa [he]

lemma right_succ (hn : 2 ≤ n) (py : Profile w side y) (hy : Sharp w (n + 1) y) (ht : Trim w (n + 1) y) :
    Right w side (n + 1) y where
  form := py
  two he := by omega
  four he := (Bool.false_ne_true he).elim
  accuracy := by
    rw [earlyEnd, ite_eq_right (by omega)]
    exact hy
  rim _ := ht
  border _ he := by cases he

variable [Bank.API] [Plain.API] [Splice]

theorem coat {g j : Hy (ℝ → Fabric)} {β : Hy (ℝ → Cmd)}
    (h : Scene w a side) (hy : Right w side n y)
    (hx : Right a side (n + 1) x') (dx : Change a n (x' - x))
    (d : Dots w a n g β j)
    (e : Accord w a side (n + 1) ((y + (x' - x)) + row n g β j) x') :
    Coat w a side n y x x' ((y + (x' - x)) + row n g β j) := by
  have dy : Change w n (((y + (x' - x)) + row n g β j) - y) :=
    (Change.plus (d.shift h) _).after (h.shift (dx.plus y))
  refine ⟨e.linked h, dy, ?_, e.py, hy.stable h.hw dy, e.owned h hx.sharp, ?_⟩
  · refine d.dg.tail.congr (.of_forall (funext fun b => ?_))
    simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, row, map_smul, Film.g_mk]
    abel
  · filter_upwards [e.passive h hx.sharp, dx.off_surround, h.grid]
      with _ hp hq k i hi pi z hz
    have hu : z ∈ U w.site a.site := ⟨i, hi, pi, hz⟩
    refine ⟨fun b => ?_, hp z hu⟩
    obtain ⟨he, ha⟩ := k.U_safe hu
    have h0 : Film.p (x' b - x b) z = 0 := hq z he ha b false
    simp only [Pi.add_apply, Pi.sub_apply, map_add, h0, row, map_smul, Film.p_mk,
      smul_zero, Pi.zero_apply, add_zero]

variable [Rim.RestoreAPI] [FieldAPI] [Light.API]

theorem pact (h : Scene w a side) : Pact w a side (Accord w a side) where
  layout := h.grid.mono fun k => k.layout
  linked e := e.linked h
  start hy hx := by
    refine Accord.start h hy.form hx.form ?_
    filter_upwards [hy.two rfl rfl, hx.two rfl rfl, Light.API.same h.hw h.ha h.inh]
      with _ hy hx he
    rw [he, ← hx] at hy
    exact funext fun b => congrFun (congrFun hy b) false
  advance hn e hy _ hx dx hm := by
    obtain ⟨g, β, j, d, e₁, trim⟩ := (e.follow h hn dx).correct h hn hy hx hm
    have c := coat h hy hx dx d e₁
    refine ⟨_, c, fun y' du ht he => ?_⟩
    have ht' := ht.mono fun h => touch h
    have e' := e₁.retouch hn du ht'
    have dy := du.after c.shift
    exact ⟨e', right_succ hn e'.py (e'.sharpen h hx.sharp (hy.stable h.hw dy) he)
      (trim y' ht' e' dy)⟩

public theorem provider [Way.API] [SightAPI] : API where
  pact hw ha h := ⟨_, pact (scene hw ha h)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Rest.Solder.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Solder
