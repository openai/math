module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section
open StableAttractors.Extensions
open scoped Price

section
open VacuumCollapse.Extensions

/-!
# Ray geometry of an outer node

Geometry, ray transport, and conversions used to identify operators
in the corner recursion ([V] K3). Readers of the recursion might
look here especially for the treatment of the singular end in transport.
Overview:

* **Diamond and polar sky.** A base ray through a point of the
  diamond can be followed to its vertex on the axis, and stays in
  the diamond (see `TubeAPI` for the geometry).
  Coordinates: lab `h.ax.lab x`, hub axis point `x`, polar
  `Face.outer.view x`. Ray label y (vertex time, direction);
  ray parameter t = time. Lab ray via `fire`, axis ray via `aim`
  or `walk`. Label and phase fields are polar regular.
* **Primitive along rays.** Rapid errors have rapid primitives
  in ray time.
* **Caps and rays.** Limiting form of the ray label on approach
  to radius zero; apertures; off-cap sectors; a vanishing argument
  using transport.
* **Ray transport factors.** Frame (`cage` and inverse `latch`)
  for the amplitude, from the work of `Conic` adjusting for
  normalization by radius instead of flight duration. These factors
  are polar regular as well.
* **Frame on fields**, **radiation lift**. Phase and amplitude
  transport predicates in axis coordinates (`PhaseFlow`, `AmpFlow`),
  and solving the transports with rapid RHS. Lifting vertex data
  gives homogeneous solutions on amplitude.
* **Base phase.** Polar regularity, leading coefficient.
* **Transport and lab derivatives.** Identify transport in lab formulas:
  specifically `Hub.Good.phase_by` for the eikonal principal part
  and `amp_by` for the front operator.

See `Plate` for diagonal operators on each face and the axis derivative frame.
-/

/-! ## Diamond and polar sky -/

open Veil ER _root_.Filter Topology
open scoped Accelerate

variable {h : Hub} {x : Pt} {p : Sky} {G : Gauge}

namespace Hub
section
variable (h : Hub)

/-- Hit, in hub axis coordinates. -/
def aim (y : Pt) (t : ℝ) : Pt :=
  h.ax.localize (h.ax.fire h.G y t)

/-- Point on the same ray at a different time. -/
def walk (B : Branch) (x : Pt) : ℝ → Pt := h.aim (h.label B x)

@[simp] theorem aim_time (y : Pt) (t : ℝ) : h.aim y t 0 = t := by
  rw [aim, Axis.localize_time, Axis.fire_time]

@[simp] theorem walk_time (B : Branch) (x : Pt) (t : ℝ) : h.walk B x t 0 = t :=
  h.aim_time _ _

end

/-- Closed outer polar sky. -/
def deck (h : Hub) : Set Sky :=
  {p | rad p.2 = 1 ∧ 0 ≤ p.1 ∧ |p.2 0 - h.t| + 4*p.1 ≤ h.R}

theorem deck_sub (h : Hub) : Face.outer.sky h ⊆ h.deck :=
  fun _ e => ⟨e.1.2, e.2.1, e.2.2.le⟩

theorem deck_compact (h : Hub) : IsCompact h.deck := by
  apply (isCompact_Icc (a := 0) (b := h.R) |>.prod (h.compact_barrel 1)).of_isClosed_subset
  · have c : Continuous (fun p : Sky => |p.2 0 - h.t| + 4*p.1) := by fun_prop
    exact (isClosed_eq (continuous_rad.comp continuous_snd) continuous_const).inter
      ((isClosed_le continuous_const continuous_fst).inter (isClosed_le c continuous_const))
  · rintro q ⟨a, b, c⟩
    exact ⟨⟨b, by price⟩, by price!, a.le⟩

/-- Signed version of the positive-radius sky. -/
def orient (B : Branch) (p : Sky) : Sky := (B.sgn * p.1, dilate B.sgn p.2)

theorem orient_view (B : Branch) (x : Pt) :
    orient B (Face.outer.view x) = B.polar x := by
  simp only [orient, Face.view, Face.outer_bd, dilate, hat_time, tail_hat]
  rfl

theorem orient_reg (B : Branch) : CAt ⊤ (orient B) p :=
  (contDiffAt_const.mul contDiffAt_fst).prodMk (CAt.chain cat_dilate contDiffAt_snd)

/-- Label in polar coordinates. -/
def tag (h : Hub) (B : Branch) (p : Sky) : Pt :=
  (h.heart.back (orient B p)).2

/-- Flight time per radius. -/
def factor (h : Hub) (B : Branch) (p : Sky) : ℝ :=
  h.heart.χ (orient B p)

@[simp] theorem tag_view (B : Branch) :
    h.tag B (Face.outer.view x) = h.label B x := by rw [tag, orient_view]; rfl

@[simp] theorem factor_view (B : Branch) :
    h.factor B (Face.outer.view x) = h.heart.χ (B.polar x) := by rw [factor, orient_view]

theorem rad_blow (hp : p ∈ h.deck) : rad (blow p) = p.1 :=
  (radius_blow hp.1).trans (abs_of_nonneg hp.2.1)

@[simp] theorem blow_time : blow p 0 = p.2 0 := X.cons_zero ..

theorem stone_blow (hp : p ∈ h.deck) : blow p ∈ h.stone := by
  change |blow p 0 - h.t| + 4*rad (blow p) ≤ h.R
  rw [blow_time, rad_blow hp]; exact hp.2.2

theorem view_blow (hp : p ∈ h.deck) (hn : 0 < p.1) :
    Face.outer.view (blow p) = p := by
  rw [Face.view, Face.outer_bd, rad_blow hp]
  change (p.1, hat (dilate p.1 p.2)) = p
  rw [hat_dilate hn, hat_of_unit hp.1]

/-- A diamond-contained ray up to the given endpoint. -/
structure Sync (h : Hub) (y : Pt) (t : ℝ) : Prop where
  label : Label y
  path : ∀ u ∈ Set.uIcc (y 0) t, h.aim y u ∈ h.stone

variable {y : Pt} {t u : ℝ}

theorem Sync.hit (hs : h.Sync y t) : h.aim y t ∈ h.stone :=
  hs.path _ Set.right_mem_uIcc

theorem Sync.launch (hs : h.Sync y t) : y 0 ∈ h.clocks := by
  have := diamond_time (hs.path _ Set.left_mem_uIcc)
  rwa [aim_time] at this

theorem Sync.exit (hs : h.Sync y t) : t ∈ h.clocks := by
  have := diamond_time hs.hit
  rwa [aim_time] at this

theorem Sync.sub (hs : h.Sync y t) (hu : u ∈ Set.uIcc (y 0) t) : h.Sync y u :=
  ⟨hs.label, fun _ e => hs.path _ (Set.uIcc_subset_uIcc Set.left_mem_uIcc hu e)⟩

namespace Good

variable (hh : h.Good)
include hh

theorem ax_fire (y : Pt) (ht : t ∈ h.clocks) :
    h.ax.GoodAt h.G (h.ax.fire h.G y t 0) := by rw [Axis.fire_time]; exact hh.ax_clock ht

theorem lab_aim (y : Pt) (ht : t ∈ h.clocks) :
    h.ax.lab (h.aim y t) = h.ax.fire h.G y t := (hh.ax_fire y ht).lab_localize

theorem self (hy : Label y) (ht : y 0 ∈ h.clocks) :
    h.aim y (y 0) = X.cons (y 0) 0 := by
  rw [aim, (hh.ax_clock ht).fire_self hy, Axis.localize_pos]

theorem conic (hs : h.Sync y t) : Conic.Good h.ax h.s h.g y t where
  label := hs.label
  launch := hh.ax_clock hs.launch
  clear := hh.heart.clear_short hs.label hs.launch hs.exit
  decoder hn := by
    obtain ⟨B, q⟩ := Branch.exists_of_ne (sub_ne_zero.mpr hn)
    exact ⟨_, hh.heart.decodes_fire hs.label hs.launch hs.exit B q⟩
  medium u hu := by
    have := (hh.base _ (hs.path u hu)).self_of_nhds.2.2.1
    rwa [hh.lab_aim y (hs.sub hu).exit] at this

theorem aim_reg (hs : h.Sync y t) :
    CAt ⊤ (fun v : Pt × ℝ => h.aim v.1 v.2) (y, t) :=
  CAt.chain (hh.ax_fire _ hs.exit).localize_reg
    ((hh.conic hs).clear.fire_reg (hh.ax_clock hs.launch))

variable (B : Branch)

theorem back (hp : p ∈ h.deck) : h.heart.BackGood (orient B p) := by
  apply hh.heart.back
  rcases hp with ⟨e, g, r⟩
  refine ⟨?_, ?_, ?_⟩
  · change rad (dilate B.sgn p.2) = 1
    rw [rad_dilate_abs, e, B.abs_sgn, mul_one]
  · simp only [orient, dilate_time]
    price! [hh.pos]
  · simp only [orient, abs_mul, B.abs_sgn]
    price

theorem tag_zero (hp : p ∈ h.deck) (hz : p.1 = 0) :
    h.tag B p = dilate B.sgn p.2 := by
  rw [tag, (hh.back B hp).works.fixed (by simp [orient, hz])]; rfl

theorem factor_zero (hp : p ∈ h.deck) (hz : p.1 = 0) :
    h.factor B p = 1 :=
  (hh.back B hp).works.one (by simp [orient, hz])

theorem factor_pos (hp : p ∈ h.deck) : 0 < h.factor B p :=
  lt_of_lt_of_le (by norm_num) (hh.back B hp).works.bound.1

theorem tag_label (hp : p ∈ h.deck) : Label (h.tag B p) :=
  (hh.back B hp).works.label

/-- Polar form of the diamond estimate, through radius zero. -/
theorem sky_height (hp : p ∈ h.deck) (ht : t ∈ Set.uIcc (h.tag B p 0) (p.2 0)) :
    let x := h.aim (h.tag B p) t
    |x 0 - h.t| + 4*rad x ≤ |p.2 0 - h.t| + 4*p.1 := by
  dsimp only
  rw [aim_time]
  rcases hp.2.1.eq_or_lt with hz|hn
  · have c : h.tag B p 0 = p.2 0 := by rw [hh.tag_zero B hp hz.symm, dilate_time]
    have clock : |h.tag B p 0 - h.t| ≤ h.R := by rw [c]; simpa [← hz] using hp.2.2
    rw [← c, Set.uIcc_self, Set.mem_singleton_iff] at ht
    rw [ht, hh.self (hh.tag_label B hp) clock]
    simp [rad, c, ← hz]
  · have e : h.tag B p = h.label B (blow p) := by rw [← tag_view, view_blow hp hn]
    rw [e, ← blow_time] at ht
    rw [e, ← blow_time, ← rad_blow hp]
    exact (hh.heart.height B (stone_blow hp) (show 0 < rad _ by rwa [rad_blow hp]) ht).trans
      (sub_le_self _ (abs_nonneg _))

theorem sync (hp : p ∈ h.deck) : h.Sync (h.tag B p) (p.2 0) :=
  ⟨hh.tag_label B hp, fun _ ht => (hh.sky_height B hp ht).trans hp.2.2⟩

theorem sky_path (hp : p ∈ Face.outer.sky h)
    (ht : t ∈ Set.uIcc (h.tag B p 0) (p.2 0)) :
    h.aim (h.tag B p) t ∈ h.dom :=
  (hh.sky_height B (h.deck_sub hp) ht).trans_lt hp.2.2

theorem tag_unit (hp : p ∈ Face.outer.sky h) : h.tag B p ∈ h.unit := by
  have ht := h.dom_cyl (hh.sky_path B hp Set.left_mem_uIcc)
  change _ ∈ h.times at ht
  rw [aim_time] at ht
  exact ⟨ht, hh.tag_label B (h.deck_sub hp)⟩

theorem tag_reg (hp : p ∈ h.deck) : CAt ⊤ (h.tag B) p :=
  (CAt.chain (hh.back B hp).works.smooth (orient_reg B)).snd

theorem factor_reg (hp : p ∈ h.deck) : CAt ⊤ (h.factor B) p :=
  (CAt.chain (hh.back B hp).works.smooth_factor (orient_reg B) :)

theorem label_reg (hx : x ∈ h.punct) : CAt ⊤ (h.label B) x :=
  hh.heart.leaf_reg B (h.dom_sub hx.1) hx.2

theorem sync_punct (hx : x ∈ h.punct) : h.Sync (h.label B x) (x 0) :=
  have dx := h.dom_sub hx.1
  ⟨hh.heart.label B dx hx.2, fun _ hu => hh.heart.stay B dx hx.2 hu⟩

theorem label_unit (hx : x ∈ h.punct) : h.label B x ∈ h.unit := by
  rw [← tag_view]; exact hh.tag_unit B (Face.view_sky hx)

theorem label_sgn (hx : x ∈ h.punct) : 0 < B.sgn * (x 0 - h.label B x 0) :=
  hh.heart.sgn B (h.dom_sub hx.1) hx.2

theorem clock_ne (hx : x ∈ h.punct) : x 0 ≠ h.label B x 0 :=
  sub_ne_zero.mp (right_ne_zero_of_mul (hh.label_sgn B hx).ne')

theorem fire_label (hx : x ∈ h.punct) :
    h.ax.fire h.G (h.label B x) (x 0) = h.ax.lab x :=
  hh.heart.fire_leaf B (h.dom_sub hx.1) hx.2

theorem walk_here (hx : x ∈ h.punct) : h.walk B x (x 0) = x := by
  have st := h.dom_sub hx.1
  rw [walk, aim, hh.fire_label B hx]
  exact (hh.heart.axis_diamond st).localize_lab

theorem walk_center (hx : x ∈ h.punct) :
    h.walk B x (h.label B x 0) = X.cons (h.label B x 0) 0 :=
  hh.self (hh.sync_punct B hx).label (hh.sync_punct B hx).launch

theorem walk_dom (hx : x ∈ h.punct) (ht : t ∈ Set.uIcc (h.label B x 0) (x 0)) :
    h.walk B x t ∈ h.dom := by
  change |h.walk B x t 0 - h.t| + 4 * rad (h.walk B x t) < h.R
  rw [walk_time]
  apply lt_of_le_of_lt (hh.heart.height B (h.dom_sub hx.1) hx.2 ht)
  exact lt_of_le_of_lt (sub_le_self _ (abs_nonneg _)) hx.1

theorem walk_along (hx : x ∈ h.punct) (ht : t ∈ Set.uIcc (h.label B x 0) (x 0))
    (hn : t ≠ h.label B x 0) :
    h.walk B x t ∈ h.punct ∧ h.label B (h.walk B x t) = h.label B x :=
  have e := hh.heart.along B (h.dom_sub hx.1) hx.2 ht hn
  ⟨⟨hh.walk_dom B hx ht, e.1⟩, e.2⟩

theorem walk_reg (hx : x ∈ h.punct) (ht : t ∈ Set.uIcc (h.label B x 0) (x 0)) :
    CAt ⊤ (h.walk B x) t :=
  (CAt.chain (hh.aim_reg ((hh.sync_punct B hx).sub ht))
    ((CAt.const (h.label B x)).prodMk (x := t) contDiffAt_id) :)

theorem walk_near (hx : x ∈ h.punct) :
    ∀ᶠ t in 𝓝 (x 0), h.walk B x t ∈ h.punct ∧ h.label B (h.walk B x t) = h.label B x := by
  have w : Tendsto (h.walk B x) (𝓝 (x 0)) (𝓝 x) := by
    simpa [hh.walk_here B hx] using (hh.walk_reg B hx Set.right_mem_uIcc).continuousAt.tendsto
  have s : Continuous (fun t : ℝ => B.sgn * (t - h.label B x 0)) := by fun_prop
  filter_upwards [w.eventually (h.open_punct.mem_nhds hx),
    s.continuousAt.eventually (lt_mem_nhds (hh.label_sgn B hx))] with t m p
  have st := hh.sync_punct B hx
  have c := diamond_time (h.dom_sub m.1)
  rw [walk_time] at c
  exact ⟨m, hh.heart.leaf_fire st.label st.launch c B p⟩

theorem walk_size (hx : x ∈ h.punct) (ht : t ∈ Set.uIcc (h.label B x 0) (x 0)) :
    rad (h.walk B x t) ≤ rad x := by
  have e := hh.heart.height B (h.dom_sub hx.1) hx.2 ht
  change |_ - h.t| + 4 * rad (h.walk B x t) ≤ |_ - h.t| + 4 * rad x - _ at e
  price! [hx.2]

end Good

theorem deck_regular {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Sky → F}
    (hu : COn ⊤ u h.deck) : Regular G (Face.outer.sky h) u :=
  Regular.inside h.deck_sub h.deck_compact hu

end Hub

theorem deck_view (hx : x ∈ h.punct) : Face.outer.view x ∈ h.deck :=
  h.deck_sub (Face.view_sky hx)

/-! ## Primitive along rays

`Along.ph`: an integral along a segment from vertex to observation
point (of a regular field) has polar regularity, by writing the
integral on a fixed interval. Thus a polyhomogeneous expansion.

If the integrand is rapid (extended across the axis), verify
decay for the integral — internally, at order zero of derivatives.
Thanks to polyhomogeneity this suffices: all terms vanish, no need
to estimate decay of derivatives directly.
-/

/-- Signed integral along the ray w.r.t. clock time, starting at vertex. -/
def along (h : Hub) (B : Branch) (u : W) : W :=
  fun x => ∫ t in h.label B x 0..x 0, u (h.walk B x t)

namespace Along

variable {u : W} (hh : h.Good) (B : Branch)
include hh

theorem der (hu : COn ⊤ u h.dom) (hx : x ∈ h.punct) :
    HasDerivAt (fun t => along h B u (h.walk B x t)) (u x) (x 0) := by
  have c t (ht : t ∈ Set.uIcc (h.label B x 0) (x 0)) :
      CAt ⊤ (u ∘ h.walk B x) t :=
    ContDiffAt.comp _ (hu _ (hh.walk_dom B hx ht)) (hh.walk_reg B hx ht)
  have := integral_hasDerivAt c
  rw [Function.comp_apply, hh.walk_here B hx] at this
  apply this.congr_of_eventuallyEq
  filter_upwards [hh.walk_near B hx] with t ht
  have e : h.walk B (h.walk B x t) = h.walk B x := by rw [Hub.walk, ht.2]; rfl
  rw [along, Hub.walk_time, ht.2, e]; rfl

def gap (h : Hub) (B : Branch) (p : Sky) := p.2 0 - h.tag B p 0
def slot (h : Hub) (B : Branch) (q : Sky × ℝ) :=
  gap h B q.1 * q.2 + h.tag B q.1 0
def path (h : Hub) (B : Branch) (q : Sky × ℝ) :=
  h.aim (h.tag B q.1) (slot h B q)

omit hh in
theorem slot_mem {q : Sky × ℝ} (hq : q.2 ∈ I) :
    slot h B q ∈ Set.uIcc (h.tag B q.1 0) (q.1.2 0) := by
  rw [slot, gap, mul_comm, ← AffineMap.lineMap_apply_ring', ← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ _ _ hq

theorem tagClock (hp : p ∈ h.deck) : CAt ⊤ (fun y => h.tag B y 0) p :=
  contDiffAt_pi.mp (hh.tag_reg B hp) _

theorem gap_reg (hp : p ∈ h.deck) : CAt ⊤ (gap h B) p := by
  have c : CAt ⊤ (fun y : Sky => y.2 0) p := by unfold CAt; fun_prop
  exact c.sub (tagClock hh B hp)

theorem path_regular : Regular G (Face.outer.sky h ×ˢ I) (path h B) := by
  refine Regular.inside (Set.prod_mono h.deck_sub Set.Subset.rfl)
    (h.deck_compact.prod isCompact_Icc) ?_
  rintro q ⟨p, z⟩
  have c : CAt ⊤ (slot h B) q :=
    ((CAt.chain (gap_reg hh B p) contDiffAt_fst).mul contDiffAt_snd).add
      (CAt.chain (tagClock hh B p) contDiffAt_fst)
  unfold path
  -- Block expected-type propagation: avoid expensive defeq.
  exact (CAt.chain (f := fun q => (h.tag B q.1, slot h B q))
    (hh.aim_reg ((hh.sync B p).sub (slot_mem B z)))
    ((CAt.chain (hh.tag_reg B p) contDiffAt_fst).prodMk c) :)

theorem ph {v : ℋ W} (hv : Regular G h.dom v) :
    PH G h .outer 0 (along h B v) := by
  have comp := hv.comp (path_regular hh B) (.all fun q =>
    hh.sky_path B q.1 (slot_mem B q.2))
  have gap := Hub.deck_regular (G := G) (fun _ p => gap_reg hh B p)
  apply (Sky.outer (gap.smul comp.integrate) hh).ph.congr
  evt []
  intro x hx
  have e : (Face.outer.view x).2 0 = x 0 := hat_time
  simpa [along, Along.gap, path, slot, e] using!
    intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (v ∘ h.walk B x)
      (x 0 - h.label B x 0) (h.label B x 0)

theorem tiny (hu : Rapid ordinary h .outer u) (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ h.punct, ‖along h B (extend u) x‖ ≤
      c * Face.outer.w x ^ (j:ℝ) * rad x := by
  obtain ⟨c, hc, b⟩ := (hu.rate hh j).uniform_std
  refine ⟨c * 2, by positivity, ?_⟩
  intro x hx
  have r := Face.w_pos (f := .outer) hx
  have p (t : ℝ) (ht : t ∈ Set.uIoc (h.label B x 0) (x 0)) :
      ‖extend u (h.walk B x t)‖ ≤ c * Face.outer.w x ^ (j:ℝ) := by
    have s := hh.walk_size B hx (Set.uIoc_subset_uIcc ht)
    unfold extend
    split
    · rename_i hp
      apply le_trans (b _ ⟨hh.walk_dom B hx (Set.uIoc_subset_uIcc ht), hp⟩)
      rw [Face.w_pow, Face.w_pow]
      have : 0 ≤ Face.outer.slope := by norm_num [Face.slope]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le s (by positivity)) (by positivity)
    · rw [norm_zero]; positivity
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const p)
  have a : |x 0 - h.label B x 0| ≤ 2 * rad x := hh.heart.leaf_dist B (h.dom_sub hx.1) hx.2
  apply le_trans (mul_le_mul_of_nonneg_left a (by positivity))
  exact le_of_eq (by ring)

theorem nil (hu : Rapid ordinary h .outer u) :
    term h .outer 0 (along h B (extend u)) = 0 := by
  have p := (ph hh B (hu.regular hh)).series.std
  funext j x
  by_cases hx : x ∈ h.cone
  · refine p.ray_flat hx ?_ j
    intro k ε he
    obtain ⟨c, hc, b⟩ := tiny hh B hu k
    filter_upwards [Face.eventually_rim (f := .outer) hx,
      (Face.rad_tip (f := .outer) hx.2).eventually
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos he hc)))]
      with s a r
    apply le_trans (b _ a)
    rw [Nat.cast_zero, sub_zero, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by price) (Real.rpow_nonneg (Face.w_pos a).le _)
  · exact p.plain.term_out hx

end Along

/-- Use extension for integrand defined only on punctured domain. -/
def primitive (h : Hub) (B : Branch) (u : W) := along h B (extend u)

theorem primitive_rapid (hh : h.Good) (B : Branch)
    {u : ℋ W} (hu : Rapid G h .outer u) :
    Rapid G h .outer (primitive h B u) :=
  Rapid.of_series hh (Along.ph hh B (hu.regular hh)).series
    (hu.classic.mono fun p => Along.nil hh B p)

theorem primitive_der (hh : h.Good) (B : Branch) {u : W}
    (hu : Rapid ordinary h .outer u) (hx : x ∈ h.punct) :
    HasDerivAt (fun t => primitive h B u (h.walk B x t)) (u x) (x 0) := by
  rw [← (extend_germ hx.2 u).self_of_nhds]
  exact Along.der hh B (hu.extend_smooth hh) hx

/-! ## Caps and rays -/

/-- Limiting form of the label on approach to radius zero. -/
def edge (B : Branch) (x : Pt) : Pt := dilate B.sgn (hat x)

def flip : Branch → Branch
  | .incoming => .outgoing
  | .outgoing => .incoming

@[simp] theorem flip_sgn (B : Branch) : (flip B).sgn = -B.sgn := by
  cases B <;> simp [flip, Branch.sgn]

theorem sgn_unit (B : Branch) (hx : x ∈ h.unit) : dilate B.sgn x ∈ h.unit :=
  ⟨Hub.dilate_cyl.mpr hx.1, by rw [rad_dilate_abs, B.abs_sgn, hx.2, mul_one]⟩

theorem edge_unit (B : Branch) (hx : x ∈ h.cone) : edge B x ∈ h.unit :=
  sgn_unit B (Hub.hat_unit hx)

@[simp] theorem edge_time (B : Branch) : edge B x 0 = x 0 := by simp [edge, dilate_time, hat_time]
@[simp] theorem edge_tail (B : Branch) : X.tail (edge B x) = B.sgn • dir x := by
  rw [edge, tail_dilate, tail_hat]

theorem edge_reg (B : Branch) (hx : 0 < rad x) : CAt ⊤ (edge B) x := by
  unfold edge
  exact CAt.chain cat_dilate (cat_hat hx)

theorem edge_dilate (B : Branch) {s : ℝ} (hs : 0 < s) :
    edge B (dilate s x) = edge B x := by simp [edge, hat_dilate hs]

theorem Regular.sgnPull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℋ (Pt → F)} (hu : Regular G h.unit u) (B : Branch) :
    Regular G h.unit (fun x => u (dilate B.sgn x)) :=
  hu.comp (Regular.inside h.sub_unitBarrel h.compact_unitBarrel (fun _ _ => cat_dilate))
    (.all fun p => sgn_unit B p)

namespace Hub

/-- Angular packet deviation for edge label. -/
def aperture (h : Hub) (B : Branch) (x : Pt) : ℝ :=
  len (X.tail (edge B x) - h.d)

@[simp] theorem ap_in : h.aperture .incoming x = len (dir x + h.d) := by
  rw [aperture, edge_tail, Branch.sgn, neg_one_smul,
    show -dir x - h.d = -(dir x + h.d) by abel, len_neg]

@[simp] theorem ap_out : h.aperture .outgoing x = len (dir x - h.d) := by
  simp [aperture, Branch.sgn]

theorem ap_dilate (B : Branch) {s : ℝ} (hs : 0 < s) :
    h.aperture B (dilate s x) = h.aperture B x := by rw [aperture, edge_dilate B hs]; rfl

theorem ap_cont (B : Branch) (hx : 0 < rad x) : ContinuousAt (h.aperture B) x :=
  continuous_len.continuousAt.comp
    ((edge_reg B hx).continuousAt.xtail.sub continuousAt_const)

theorem cap_closed (h : Hub) (e : ℝ) : IsClosed (h.cap e) :=
  (isClosed_eq continuous_rad continuous_const).inter
    ((isClosed_le ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
      (isClosed_le (continuous_len.comp (X.continuous_tail.sub continuous_const)) continuous_const))

variable {e : ℝ}

theorem cap_edge (B : Branch) (hx : x ∈ h.cone) :
    edge B x ∈ h.cap e ↔ |x 0 - h.t| ≤ e ∧ h.aperture B x ≤ e := by
  have l : Label (edge B x) := (edge_unit B hx).2
  simp only [cap, Set.mem_ofPred_eq, l, true_and, edge_time, aperture]

theorem angles_ap : h.angles e x ↔ ∃ B : Branch, h.aperture B x ≤ e := by
  unfold angles
  rw [← ap_in, ← ap_out]
  exact ⟨fun a => a.elim (fun p => ⟨_, p⟩) (fun p => ⟨_, p⟩),
    by rintro ⟨(_|_), a⟩; exact .inr a; exact .inl a⟩

theorem off_near (hx : 0 < rad x) (ho : ¬ h.angles e x) :
    ∀ᶠ y in 𝓝 x, ¬ h.angles e y := by
  simp only [angles_ap, not_exists, not_le] at ho ⊢
  let := branchFinite
  exact eventually_all.mpr fun B => (ap_cont B hx).eventually (lt_mem_nhds (ho B))

def off (h : Hub) (B : Branch) (e : ℝ) : Set Pt :=
  {x ∈ h.cone | edge B x ∉ h.cap e}

theorem off_sector (h : Hub) (B : Branch) (e c : ℝ) :
    (Root.euler c).Sector h (h.off B e) where
  cone _ p := p.1
  isOpen := isOpen_iff_mem_nhds.mpr (fun x hx =>
    inter_mem (h.open_cone.mem_nhds hx.1)
      ((edge_reg B hx.1.2).continuousAt.preimage_mem_nhds
        ((h.cap_closed e).isOpen_compl.mem_nhds hx.2)))
  dilation hx ht := ⟨(dilate_cone ht).mpr hx.1, by rw [edge_dilate B ht]; exact hx.2⟩
  slab eq := by cases eq

def away (h : Hub) (e : ℝ) : Set Pt :=
  {x ∈ h.cone | e < |x 0 - h.t|}

theorem away_sector (h : Hub) (e : ℝ) (r : Root) : r.Sector h (h.away e) where
  cone _ p := p.1
  isOpen := h.open_cone.inter (isOpen_lt continuous_const
    (continuous_abs.comp ((continuous_apply 0).sub continuous_const)))
  dilation hx ht := ⟨(dilate_cone ht).mpr hx.1, by rw [dilate_time]; exact hx.2⟩
  slab _ _ hx _ hy eq := ⟨hy, by rw [eq]; exact hx.2⟩

namespace Good

variable (hh : h.Good)
include hh

theorem sep {B C : Branch} (ne : B ≠ C) : 2 ≤ h.aperture B x + h.aperture C x := by
  have t : len h.d = 1 := hh.label
  have hz : X.tail (edge C x) = -X.tail (edge B x) := by
    cases B <;> cases C <;> first | contradiction | simp [Branch.sgn]
  unfold aperture
  apply le_trans _ (len_add_le ..)
  rw [hz, show X.tail (edge B x) - h.d + (-X.tail (edge B x) - h.d)
    = -((2:ℝ) • h.d) by rw [two_smul]; abel, len_neg, len_smul, t]
  norm_num

theorem same {B C : Branch} (p : h.aperture B x < 1) (q : h.aperture C x ≤ 1) :
    B = C := by
  by_contra ne
  price! only [hh.sep (x := x) ne, p, q]

theorem small_ap {B : Branch} (hx : x ∈ h.punct) (hc : h.label B x ∈ h.cap e) :
    h.aperture B x < e + 1/8 := by
  have s : len (X.tail (edge B x) - X.tail (h.label B x)) < 1/8 := by
    rw [edge_tail, show B.sgn • dir x - X.tail _ =
        B.sgn • (dir x - B.sgn • X.tail (h.label B x)) by
          rw [smul_sub, smul_smul, B.sgn_sq, one_smul],
      len_smul, B.abs_sgn, one_mul]
    exact hh.close B x hx
  have t := len_add_le (X.tail (edge B x) - X.tail (h.label B x))
    (X.tail (h.label B x) - h.d)
  rw [sub_add_sub_cancel] at t
  unfold aperture
  price! only [s, t, hc.2.2]

theorem selector_germ (B : Branch) (hx : 0 < rad x) (p : h.aperture B x < 1/2) :
    selector h =ᶠ[𝓝 x] (fun _ => if B = .incoming then 1 else 0) := by
  filter_upwards [(ap_cont B hx).eventually (gt_mem_nhds p)] with y q
  cases B
  · rw [ap_in] at q; exact hh.selector_one q.le
  · rw [ap_out] at q; exact hh.selector_zero q.le

variable (B : Branch)

theorem tag_axis (hx : x ∈ h.unit) : h.tag B (0, x) = dilate B.sgn x :=
  hh.tag_zero B (h.deck_sub (Face.skyZero hx)) rfl

theorem label_tendsto (hx : x ∈ h.cone) :
    Tendsto (fun s => h.label B (dilate s x)) Face.outer.tip (𝓝 (edge B x)) := by
  have hd := Hub.hat_unit hx
  have t : Tendsto (fun s => Face.outer.view (dilate s x))
      Face.outer.tip (𝓝 (0, hat x)) := by
    have u := (Face.rad_tip (f := .outer) hx.2).mono_right nhdsWithin_le_nhds
    refine Tendsto.congr' ?_ (u.prodMk_nhds tendsto_const_nhds)
    filter_upwards [Face.tip_pos] with s hs
    simp [Face.view, hat_dilate hs]
  simpa [Function.comp_def, hh.tag_axis B hd, edge] using!
    (hh.tag_reg B (h.deck_sub (Face.skyZero hd))).continuousAt.tendsto.comp t

theorem label_near (ε : ℝ) (pe : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ h.punct, rad x < δ → dist (h.label B x) (edge B x) < ε := by
  obtain ⟨δ, pd, w⟩ := Metric.uniformContinuousOn_iff.mp
    (h.deck_compact.uniformContinuousOn_of_continuous (fun _ hp =>
      (hh.tag_reg B hp).continuousAt.continuousWithinAt)) ε pe
  refine ⟨δ, pd, fun x hx r => ?_⟩
  have u := Hub.hat_unit (h.punct_cone hx)
  rw [edge, ← tag_view, ← hh.tag_axis B u]
  apply w _ (deck_view hx) _ (h.deck_sub (Face.skyZero u))
  simpa [Face.view, Prod.dist_eq, pd, abs_of_pos hx.2] using r

theorem label_off {y : Pt} (hy : y ∉ h.cap e) :
    ∃ δ > 0, ∀ x ∈ h.punct, h.label B x = y → rad x < δ → edge B x ∉ h.cap e := by
  obtain ⟨ε, p, r⟩ := Metric.isOpen_iff.mp (h.cap_closed e).isOpen_compl y hy
  obtain ⟨δ, q, c⟩ := hh.label_near B ε p
  exact ⟨δ, q, fun x hx t u => r (by rw [Metric.mem_ball, dist_comm, ← t]; exact c _ hx u)⟩

private theorem walk_tiny (hx : x ∈ h.punct) {δ : ℝ} (p : 0 < δ) :
    ∃ t ∈ Set.uIcc (h.label B x 0) (x 0), t ≠ h.label B x 0 ∧ rad (h.walk B x t) < δ := by
  let a := h.label B x 0
  have ne : a ≠ x 0 := (hh.clock_ne B hx).symm
  have v : rad (h.walk B x a) < δ := by
    simp [a, hh.walk_center B hx, rad, p]
  have c := continuous_rad.continuousAt.comp (hh.walk_reg B hx Set.left_mem_uIcc).continuousAt
  have cl : a ∈ closure (Set.uIoo a (x 0)) := by
    rw [closure_uIoo ne]; exact Set.left_mem_uIcc
  obtain ⟨t, w, m⟩ := mem_closure_iff_nhds.mp cl _ (c.eventually (gt_mem_nhds v))
  exact ⟨t, Set.uIoo_subset_uIcc_self m, fun e => Set.left_notMem_uIoo (e ▸ m), w⟩

/-- Vanishing of all terms in an off-cap sector plus homogeneous
propagation on off-cap rays implies exact vanishing on those rays. -/
theorem unique_off {e : ℝ} {n : ℕ} {u : W} (hu : Plain h .outer n u)
    (hz : ∀ j, Set.EqOn (term h .outer n u j) 0 (h.off B e))
    (der : ∀ y ∈ h.punct, h.label B y ∉ h.cap e →
      HasDerivAt (fun s => u (h.walk B y s)) 0 (y 0))
    (hx : x ∈ h.punct) (hc : h.label B x ∉ h.cap e) : u x = 0 := by
  -- Walk to sufficiently small radius: then the edge label is outside
  -- the cap too. Term vanishing there bounds |u| by C·radius. Meanwhile
  -- by transport, u still has its value from x.
  obtain ⟨δ, p, s⟩ := hh.label_off B hc
  obtain ⟨c, q, b⟩ := (hu.series.toExpansion.tail hh (n+5) (e := 4) (by price)).uniform_std
  by_contra ne
  obtain ⟨t, m, l, r⟩ := hh.walk_tiny B hx (δ := min δ (‖u x‖ / c)) (by positivity)
  have d (w : ℝ) (hw : w ∈ Set.uIcc t (x 0)) :
      HasDerivAt (fun s => u (h.walk B x s)) 0 w := by
    obtain ⟨p, e⟩ := hh.walk_along B hx
      (Set.uIcc_subset_uIcc m Set.right_mem_uIcc hw) (by
        rw [Set.mem_uIcc] at m hw
        price! only [hw, m, l])
    have g := der _ p (by rwa [e])
    have hwalk : h.walk B (h.walk B x w) = h.walk B x := by rw [walk, e]; rfl
    rwa [hwalk, walk_time] at g
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hh.walk_here B hx] at eq
  obtain ⟨pm, el⟩ := hh.walk_along B hx m l
  have off : h.walk B x t ∈ h.off B e :=
    ⟨h.punct_cone pm, s _ pm el (lt_min_iff.mp r).1⟩
  have z : below (n+5) (term h .outer n u) (h.walk B x t) = 0 := by
    rw [below, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hz j off
  have be := b _ pm
  rw [Pi.sub_apply, z, sub_zero, ← sub_eq_zero.mp eq.symm,
    Face.w_pow, show Face.outer.slope * 4 = 1 by norm_num [Face.slope], Real.rpow_one] at be
  price only [be, (lt_min_iff.mp r).2, q]

end Good
end Hub

/-! ## Ray transport factors -/

open scoped _root_.Matrix Matrix.Norms.Elementwise

namespace Hub
section
variable (h : Hub)

/-- Absolute flight per radius. -/
def ratio (B : Branch) (x : Pt) := h.heart.χ (B.polar x)
def d0 (x : Pt) : ℝ := (h.G (h.ax.lab x)).det
def qa (B : Branch) (x : Pt) := h.ax.q h.G (h.label B x) (x 0)
/-- Clock component of raised phase gradient; negative. -/
def tickRate (B : Branch) (x : Pt) : ℝ :=
  Conic.vel h.ax h.g (h.label B x) (x 0) 0

def rc (B : Branch) (x : Pt) :=
  Conic.RC h.ax h.s h.g (h.label B x) (x 0)
/-- Frame transforming ray-constant data to outer amplitude. -/
def cage (B : Branch) (x : Pt) := (h.ratio B x)⁻¹ • h.rc B x
def latch (B : Branch) (x : Pt) := h.ratio B x • (h.rc B x)⁻¹

/-- Phase diagonal acts by this times clock-derivative of radius times perturbation. -/
def bell (B : Branch) (x : Pt) : ℂ :=
  2 * h.d0 x * h.tickRate B x

/-- Amplitude diagonal, in the transport frame, acts by this times
radius times clock-derivative. -/
def reed (B : Branch) (k : ℤ) (x : Pt) : ℂ :=
  (h.d0 x : ℂ)^3 * (Complex.I * k) * 2 * h.tickRate B x

end

@[simp] theorem blow_view : blow (Face.outer.view x) = x := by
  rw [Face.view, Face.outer_bd]
  exact dilate_hat (x := x)

namespace Good
variable (hh : h.Good)
include hh

theorem temporal (hx : x ∈ h.stone) : TemporalAt ⊤ h.G (h.ax.lab x) :=
  (hh.base _ hx).self_of_nhds.1

theorem d0_reg (hx : x ∈ h.stone) : CAt ⊤ h.d0 x :=
  (CAt.chain (hh.temporal hx).smooth (hh.lab_reg hx)).det

theorem d0_nz (hx : x ∈ h.stone) : h.d0 x ≠ 0 :=
  (hh.temporal hx).temporal.lorentz.det

variable (B : Branch)

theorem vel_label (hx : x ∈ h.punct) :
    Conic.vel h.ax h.g (h.label B x) (x 0) = (h.G (h.ax.lab x)).inv.mv (h.qa B x) := by
  rw [Conic.vel_eq, hh.fire_label B hx]; rfl

theorem duration (hx : x ∈ h.punct) :
    x 0 - h.label B x 0 = B.sgn * rad x * h.ratio B x :=
  sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq' (hh.heart.phase_eq B (h.dom_sub hx.1) hx.2))

theorem ratio_pos (hx : x ∈ h.punct) : 0 < h.ratio B x := by
  simpa [factor_view, ratio] using hh.factor_pos B (deck_view hx)

theorem tick_neg (hx : x ∈ h.punct) : h.tickRate B x < 0 :=
  (hh.conic (hh.sync_punct B hx)).vel_neg

theorem bell_nz (hx : x ∈ h.punct) : h.bell B x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hh.d0_nz (h.dom_sub hx.1))))
    (Complex.ofReal_ne_zero.mpr (hh.tick_neg B hx).ne)

theorem reed_nz (hx : x ∈ h.punct) {k : ℤ} (hk : k ≠ 0) : h.reed B k x ≠ 0 := by
  have d := Complex.ofReal_ne_zero.mpr (hh.d0_nz (h.dom_sub hx.1))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ d)
    (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk))) (by norm_num))
    (Complex.ofReal_ne_zero.mpr (hh.tick_neg B hx).ne)

theorem rc_det (hx : x ∈ h.punct) : (h.rc B x).det ≠ 0 :=
  (hh.conic (hh.sync_punct B hx)).detC

theorem cage_latch (hx : x ∈ h.punct) (v : Ten ℂ) :
    h.cage B x *ᵥ (h.latch B x *ᵥ v) = v := by
  rw [cage, latch, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    inv_smul_smul₀ (hh.ratio_pos B hx).ne', Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hh.rc_det B hx)), Matrix.one_mulVec]

theorem latch_cage (hx : x ∈ h.punct) (v : Ten ℂ) :
    h.latch B x *ᵥ (h.cage B x *ᵥ v) = v := by
  rw [cage, latch, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_inv_smul₀ (hh.ratio_pos B hx).ne', Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hh.rc_det B hx)), Matrix.one_mulVec]

end Good

section
variable (h : Hub) (B : Branch)

def whenAt (p : Sky) := (h.tag B p, p.2 0)
def skyRC (p : Sky) := Function.uncurry (Conic.RC h.ax h.s h.g) (h.whenAt B p)
def skyCage (p : Sky) := (h.factor B p)⁻¹ • h.skyRC B p
def skyLatch (p : Sky) := h.factor B p • (h.skyRC B p)⁻¹
def skyTick (p : Sky) := Function.uncurry (Conic.vel h.ax h.g) (h.whenAt B p) 0

@[simp] theorem when_view : h.whenAt B (Face.outer.view x) = (h.label B x, x 0) := by
  rw [whenAt, tag_view]; simp [Face.view, hat_time]

@[simp] theorem rc_view : h.skyRC B (Face.outer.view x) = h.rc B x := by
  rw [skyRC, when_view]; rfl

@[simp] theorem cage_view : h.skyCage B (Face.outer.view x) = h.cage B x := by
  rw [skyCage, factor_view, rc_view]; rfl

@[simp] theorem latch_view : h.skyLatch B (Face.outer.view x) = h.latch B x := by
  rw [skyLatch, factor_view, rc_view]; rfl

@[simp] theorem tick_view : h.skyTick B (Face.outer.view x) = h.tickRate B x := by
  rw [skyTick, when_view]; rfl

end

namespace Good
variable (hh : h.Good) (B : Branch)
include hh

theorem when_reg (hp : p ∈ h.deck) : CAt ⊤ (h.whenAt B) p :=
  (hh.tag_reg B hp).prodMk (by fun_prop)

theorem skyCage_reg (hp : p ∈ h.deck) : CAt ⊤ (h.skyCage B) p := by
  have t : CAt ⊤ (h.skyRC B) p :=
    ContDiffAt.comp _ (g := Function.uncurry (Conic.RC h.ax h.s h.g)) (f := h.whenAt B)
      (hh.conic (hh.sync B hp)).smoothC (hh.when_reg B hp)
  exact ((hh.factor_reg B hp).inv (hh.factor_pos B hp).ne').smul t

theorem skyCage_axis (hx : x ∈ h.unit) : h.skyCage B (0, x) = 1 := by
  have d := h.deck_sub (Face.skyZero hx)
  have e := (hh.conic (hh.sync B d)).vertex.identityC
  rw [hh.tag_axis B hx, dilate_time] at e
  simp [skyCage, hh.factor_zero B d rfl, skyRC, whenAt, hh.tag_axis B hx, e]

theorem skyTick_reg (hp : p ∈ h.deck) : CAt ⊤ (h.skyTick B) p :=
  contDiffAt_pi.mp (ContDiffAt.comp _ (f := h.whenAt B)
    (hh.conic (hh.sync B hp)).vel_reg (hh.when_reg B hp)) _

theorem skyTick_neg (hp : p ∈ h.deck) : h.skyTick B p < 0 :=
  (hh.conic (hh.sync B hp)).vel_neg

theorem skyLatch_reg (hp : p ∈ h.deck) : CAt ⊤ (h.skyLatch B) p := by
  have t := hh.conic (hh.sync B hp)
  have inv : CAt ⊤ (fun z : Pt × ℝ => (Conic.RC h.ax h.s h.g z.1 z.2)⁻¹)
      (h.whenAt B p) := t.smoothInvC
  have c := CAt.chain inv (hh.when_reg B hp)
  exact (hh.factor_reg B hp).smul c

theorem from_sky (u : Sky → ℂ) {v : W} (hu : COn ⊤ u h.deck)
    (eq : ∀ x, u (Face.outer.view x) = v x) : PH G h .outer 0 v :=
  (Sky.outer (deck_regular hu) hh).ph.congr (.all fun _ => eq _)

theorem cage_ph (i j : IdS) : PH G h .outer 0 (fun x => h.cage B x i j) :=
  hh.from_sky _ (fun _ p => contDiffAt_matrix.mp (hh.skyCage_reg B p) i j)
    (by intro x; rw [cage_view])

theorem latch_ph (i j : IdS) : PH G h .outer 0 (fun x => h.latch B x i j) :=
  hh.from_sky _ (fun _ p => contDiffAt_matrix.mp (hh.skyLatch_reg B p) i j)
    (by intro x; rw [latch_view])

theorem d_inv_reg (hp : p ∈ h.deck) :
    CAt ⊤ (fun q => (h.d0 (blow q) : ℂ)⁻¹) p := by
  have b := stone_blow hp
  have c := CAt.chain (hh.d0_reg b) (blow_reg _)
  exact (c.clm Complex.ofRealCLM).inv (Complex.ofReal_ne_zero.mpr (hh.d0_nz b))

theorem t_inv_reg (hp : p ∈ h.deck) :
    CAt ⊤ (fun q => (h.skyTick B q : ℂ)⁻¹) p :=
  ((hh.skyTick_reg B hp).clm Complex.ofRealCLM).inv
    (Complex.ofReal_ne_zero.mpr (hh.skyTick_neg B hp).ne)

theorem bell_inv : PH G h .outer 0 (fun x => (h.bell B x)⁻¹) := by
  apply hh.from_sky (fun q => (2:ℂ)⁻¹ * (h.d0 (blow q) : ℂ)⁻¹ * (h.skyTick B q : ℂ)⁻¹)
  · exact fun _ p => (contDiffAt_const.mul (hh.d_inv_reg p)).mul (hh.t_inv_reg B p)
  · intro x; simp only [bell, mul_inv, blow_view, tick_view]

theorem reed_inv (k : ℤ) : PH G h .outer 0 (fun x => (h.reed B k x)⁻¹) := by
  apply hh.from_sky (fun q =>
    (h.d0 (blow q) : ℂ)⁻¹ ^ 3 * (Complex.I*k)⁻¹ * 2⁻¹ * (h.skyTick B q : ℂ)⁻¹)
  · exact fun _ p => ((((hh.d_inv_reg p).pow 3).mul contDiffAt_const).mul
      contDiffAt_const).mul (hh.t_inv_reg B p)
  · intro x; simp only [reed, mul_inv, blow_view, tick_view, inv_pow]

end Good
end Hub

/-! ## Frame on fields -/

def sample {ι : Type} (u : ι → W) (x : Pt) (i : ι) := u i x

/-- Pointwise transformation on tensor arrays by a matrix field. -/
def framed (M : Pt → Conic.Square ℂ) (u : Ten W) : Ten W :=
  fun i x => (M x *ᵥ sample u x) i

theorem framed_sum (M : Pt → Conic.Square ℂ) (u : Ten W) (i : IdS) :
    framed M u i = ∑ j, (fun x => M x i j) * u j := by
  funext x; rw [Finset.sum_apply]; rfl

namespace Hub.Good

variable (hh : h.Good) (B : Branch)
include hh

theorem latch_inj (hx : x ∈ h.punct) {u v : Ten W}
    (he : ∀ i, framed (h.latch B) u i x = framed (h.latch B) v i x) (i : IdS) :
    u i x = v i x := by
  have e : h.latch B x *ᵥ sample u x = h.latch B x *ᵥ sample v x := funext he
  have c := congrArg (h.cage B x *ᵥ ·) e
  rw [hh.cage_latch B hx, hh.cage_latch B hx] at c
  exact congrFun c i

omit hh in
theorem latch_zero (u : Ten W) (hz : ∀ i, u i x = 0) (i : IdS) :
    framed (h.latch B) u i x = 0 := by simp [framed_sum, hz]

theorem of_latch_zero (hx : x ∈ h.punct) {u : Ten W}
    (he : ∀ i, framed (h.latch B) u i x = 0) (i : IdS) : u i x = 0 :=
  hh.latch_inj B hx (v := 0) (fun j => (he j).trans (latch_zero B 0 (fun _ => rfl) j).symm) i

/-- Amplitude counterpart of `unique_off`, via latch. -/
theorem unique_amp {n : ℕ} {e : ℝ} {u : Ten W} (hu : ∀ i, Plain h .outer n (u i))
    (hz : ∀ i j, Set.EqOn (term h .outer n (u i) j) 0 (h.off B e))
    (der : ∀ y ∈ h.punct, h.label B y ∉ h.cap e → ∀ i,
      HasDerivAt (fun s => framed (h.latch B) u i (h.walk B y s)) 0 (y 0))
    (hx : x ∈ h.punct) (hc : h.label B x ∉ h.cap e) (i : IdS) : u i x = 0 := by
  refine hh.of_latch_zero B hx (fun l => ?_) i
  have g (j : IdS) := hh.latch_ph (G := ordinary) B l j
  have q := (Series.sum Finset.univ (fun j _ =>
    (g j).series.mul (hu j).series hh)).std
  rw [zero_add, ← framed_sum] at q
  apply hh.unique_off B q.plain _ (fun y a b => der y a b l) hx hc
  rw [q.term_eq]
  intro k y p
  simp [convolve, fun j l => hz j l p]

end Hub.Good

namespace Rapid

theorem frame (hh : h.Good) {M : Pt → Conic.Square ℂ} {u : ℋ (Ten W)}
    (hm : ∀ i j, PH G h .outer 0 (fun x => M x i j)) (hu : ∀ i, Rapid G h .outer (u i)) (i : IdS) :
    Rapid G h .outer (framed M u i) := by
  simp_rw [framed_sum]
  apply sum
  intro j _
  simpa only [mul_comm] using (hu j).mul (hm i j) hh

end Rapid

/-- Rapid-error solution on phase. -/
def answerPhase (h : Hub) (B : Branch) (u : W) : W :=
  fun x => (rad x)⁻¹ • primitive h B (u * (fun y => (h.bell B y)⁻¹)) x

/-- Undo normalization on amplitude source. -/
def inLatch (h : Hub) (B : Branch) (k : ℤ) (u : Ten W) : Ten W :=
  fun i x => (rad x)⁻¹ • (framed (h.latch B) u i x * (h.reed B k x)⁻¹)

/-- Rapid-error solution on amplitude. -/
def answerAmp (h : Hub) (B : Branch) (k : ℤ) (u : Ten W) : Ten W :=
  framed (h.cage B) (fun i => primitive h B (inLatch h B k u i))

namespace Hub.Good

variable (hh : h.Good) (B : Branch)
include hh

theorem rapid_phase {u : ℋ W} (hu : Rapid G h .outer u) :
    Rapid G h .outer (answerPhase h B u) :=
  (primitive_rapid hh B (hu.mul (hh.bell_inv B) hh)).divRadius hh

theorem rapid_latch {u : ℋ (Ten W)} (hu : ∀ i, Rapid G h .outer (u i)) (k : ℤ) (i : IdS) :
    Rapid G h .outer (inLatch h B k u i) :=
  ((Rapid.frame hh (hh.latch_ph B) hu i).mul (hh.reed_inv B k) hh).divRadius hh

theorem rapid_amp {u : ℋ (Ten W)} (hu : ∀ i, Rapid G h .outer (u i)) (k : ℤ) (i : IdS) :
    Rapid G h .outer (answerAmp h B k u i) :=
  Rapid.frame hh (hh.cage_ph B) (fun j => primitive_rapid hh B (hh.rapid_latch B hu k j)) i

end Hub.Good

/-- On outer phase diagonal operator `L`, a way to express `L u = v` at x. -/
def PhaseFlow (h : Hub) (B : Branch) (u v : W) (x : Pt) : Prop :=
  HasDerivAt (fun t => rad (h.walk B x t) • u (h.walk B x t))
    (v x * (h.bell B x)⁻¹) (x 0)

/-- Likewise for amplitude (nonzero harmonic). Latch applied to
the unknown obeys a simple along-ray derivative rule. -/
def AmpFlow (h : Hub) (B : Branch) (k : ℤ) (u v : Ten W) (x : Pt) : Prop :=
  ∀ i, HasDerivAt (fun t => framed (h.latch B) u i (h.walk B x t))
    (inLatch h B k v i x) (x 0)

namespace Hub.Good

variable (hh : h.Good) (B : Branch)
include hh

theorem flow_phase {u : W} (hu : Rapid ordinary h .outer u) (hx : x ∈ h.punct) :
    PhaseFlow h B (answerPhase h B u) u x := by
  apply (primitive_der hh B (hu.mul (hh.bell_inv B) hh) hx).congr_of_eventuallyEq
  filter_upwards [hh.walk_near B hx] with t ht
  rw [answerPhase, smul_inv_smul₀ ht.1.2.ne']

theorem flow_amp {u : Ten W} (hu : ∀ i, Rapid ordinary h .outer (u i))
    (k : ℤ) (hx : x ∈ h.punct) : AmpFlow h B k (answerAmp h B k u) u x := by
  intro i
  apply (primitive_der hh B (hh.rapid_latch B hu k i) hx).congr_of_eventuallyEq
  filter_upwards [hh.walk_near B hx] with t ht
  exact congrFun (hh.latch_cage B ht.1 _) i

theorem phase_inj {u v w : W} (hx : x ∈ h.punct)
    (hv : PhaseFlow h B u v x) (hw : PhaseFlow h B u w x) : v x = w x :=
  mul_right_cancel₀ (inv_ne_zero (hh.bell_nz B hx)) (HasDerivAt.unique hv hw)

theorem amp_inj {u v w : Ten W} {k : ℤ} (hk : k ≠ 0) (hx : x ∈ h.punct)
    (hv : AmpFlow h B k u v x) (hw : AmpFlow h B k u w x) (i : IdS) :
    v i x = w i x := by
  refine hh.latch_inj B hx (fun j => mul_right_cancel₀
    (inv_ne_zero (hh.reed_nz B hx hk)) ?_) i
  exact smul_right_injective _ (inv_ne_zero hx.2.ne') ((hv j).unique (hw j))

end Hub.Good

theorem AmpFlow.zero {B : Branch} {k : ℤ} {u v : Ten W}
    (hu : AmpFlow h B k u v x) (hz : ∀ i, v i x = 0) (i : IdS) :
    HasDerivAt (fun t => framed (h.latch B) u i (h.walk B x t)) 0 (x 0) := by
  have q := hu i
  rwa [inLatch, Hub.Good.latch_zero B v hz, zero_mul, smul_zero] at q

/-! ## Radiation lift -/

theorem liftTip_eq (B : Branch) (u : Trace) :
    liftTip h B u x = h.cage B x *ᵥ u (h.label B x) := by
  rw [Hub.cage, Matrix.smul_mulVec]; rfl

/-- Radiation propagation as linear map on the value at the ray label. -/
def liftL (h : Hub) (B : Branch) (x : Pt) : Ten ℂ →ₗ[ℝ] Ten ℂ where
  toFun v := liftTip h B (fun _ => v) x
  map_add' v w := by simp [liftTip, Matrix.mulVec_add]
  map_smul' r v := by simp [liftTip, Matrix.mulVec_smul, smul_comm _ r]

theorem liftL_star {B : Branch} (v : Ten ℂ) (x : Pt) :
    liftL h B x (star v) = star (liftL h B x v) := by
  change liftTip h B (fun _ => star v) x = star (liftTip h B (fun _ => v) x)
  ext l : 1
  simp [liftTip, Matrix.mulVec, dotProduct, Conic.RC]

theorem liftTip_apply {B : Branch} (H : Trace) (x : Pt) :
    liftTip h B H x = liftL h B x (H (h.label B x)) := rfl

def skyLift (h : Hub) (B : Branch) (u : Trace) (p : Sky) : Ten ℂ :=
  h.skyCage B p *ᵥ u (h.tag B p)

def liftArray (h : Hub) (B : Branch) (u : Trace) : Ten W :=
  fun i x => liftTip h B u x i

theorem skyLift_view (B : Branch) (u : Trace) :
    skyLift h B u (Face.outer.view x) = liftTip h B u x := by
  rw [skyLift, Hub.cage_view, Hub.tag_view, liftTip_eq]

namespace Hub.Good

variable (hh : h.Good) (B : Branch)
include hh

theorem latch_lift (u : Trace) (i : IdS) (hx : x ∈ h.punct) :
    framed (h.latch B) (liftArray h B u) i x = u (h.label B x) i := by
  change (h.latch B x *ᵥ liftTip h B u x) i = _
  rw [liftTip_eq, hh.latch_cage B hx]

theorem lift_flow (u : Trace) (k : ℤ) (hx : x ∈ h.punct) :
    AmpFlow h B k (liftArray h B u) 0 x := by
  intro i
  rw [inLatch, latch_zero B 0 (fun _ => rfl), zero_mul, smul_zero]
  apply (hasDerivAt_const (x 0) (u (h.label B x) i)).congr_of_eventuallyEq
  filter_upwards [hh.walk_near B hx] with t ht
  rw [hh.latch_lift B u i ht.1, ht.2]

variable {u : ℋ Trace}

theorem lift_regular (hu : Regular G h.unit u) :
    Regular G (Face.outer.sky h) (skyLift h B u) := by
  have c := hu.comp (deck_regular (fun _ hp => hh.tag_reg B hp)) (.all fun hp => hh.tag_unit B hp)
  refine Regular.pi fun i => ?_
  have m (j) := deck_regular (G := G) (fun _ p => contDiffAt_matrix.mp (hh.skyCage_reg B p) i j)
  exact Regular.sumFn Finset.univ (fun j _ => (m j).mul (c.apply j))

theorem lift_series (hu : Regular G h.unit u) (i : IdS) :
    Series G h .outer 0 (liftArray h B u i)
      (thin (Sky.block h .outer (fun p => skyLift h B u p i))) := by
  apply (Sky.outer ((hh.lift_regular B hu).apply i) hh).congr
  exact Ev.all fun _ => congrFun (skyLift_view B u) i

theorem lift_term (hu : Regular G h.unit u) (i : IdS) :
    Ev (Set.EqOn (term h .outer 0 (liftArray h B u i) 0) (fun x => u (edge B x) i) h.cone) := by
  evt [(hh.lift_series B hu i).terms] with e
  intro x hx
  rw [e, Sky.at_zero, chop_mem hx]
  have r := Hub.hat_unit hx
  simp [skyLift, hh.skyCage_axis B r, hh.tag_axis B r, edge]

end Hub.Good

/-! ## Base phase -/

namespace Hub

def skyPhase (h : Hub) (B : Branch) (p : Sky) : ℂ :=
  ((-B.sgn * h.factor B p : ℝ) : ℂ)

namespace Good

variable (hh : h.Good) (B : Branch)
include hh

theorem phase_reg : Regular G (Face.outer.sky h) (h.skyPhase B) :=
  deck_regular fun _ hp => CAt.clm (contDiffAt_const.mul (hh.factor_reg B hp)) Complex.ofRealCLM

theorem phase_series :
    Series G h .outer 0 (h.phase B) (thin (Sky.block h .outer (h.skyPhase B))) := by
  apply (Sky.outer (hh.phase_reg B) hh).congr
  evt []
  intro x _
  simp [phase, skyPhase, factor_view, chi]

theorem phase_head : Head h .outer 0 (h.phase B) (fun _ => -(B.sgn : ℂ)) := by
  apply Head.of_zero (hh.phase_series B).std
  rw [Sky.at_zero]
  intro x hx
  rw [chop_mem hx, skyPhase, hh.factor_zero B
    (h.deck_sub (Face.skyZero (Hub.hat_unit hx))) rfl, mul_one, Complex.ofReal_neg]

end Good
end Hub

end

/-! ## Transport and lab derivatives -/

open ER Veil _root_.Filter Topology
open scoped Accelerate

variable {h : Hub} {x : Pt} {u v : W}

namespace Hub

def readPhase (h : Hub) (B : Branch) (y : Pt) : ℝ :=
  h.heart.read h.ax B y 0

/-- Lab phase gradient as computed by the scaled rule. -/
def qField (h : Hub) (B : Branch) (s : Fin 4) : W :=
  (if s = 0 then 1 else 0) + h.brush.ds s * h.phase B + h.brush.d s (h.phase B)

namespace Good
variable (hh : h.Good) (B : Branch)
include hh

theorem read_pd (hx : x ∈ h.punct) (s : Fin 4) :
    pd s (h.readPhase B) (h.ax.lab x) = h.qa B x s := by
  rw [← hh.fire_label B hx]
  have d := hh.heart.decodes B (h.dom_sub hx.1) hx.2
  exact (pd_apply s (d.smooth.diff le_top) _).trans (congrFun d.jac s)

theorem readPhase_germ (hx : x ∈ h.punct) :
    h.readPhase B =ᶠ[𝓝 (h.ax.lab x)]
      ((fun x => x 0 + rad x * h.chi B x) ∘ h.ax.localize) := by
  have hy := hh.home_punct 0 hx
  simp only [Hub.there, add_zero, Hub.home, sub_zero] at hy
  filter_upwards [hy] with y hy
  change h.label B (h.ax.localize y) 0 = _
  have := hh.duration B hy
  unfold ratio at this
  rw [Function.comp_apply, chi]
  linear_combination -this

theorem q_look (s : Fin 4) :
    Look h 0 0 (h.qField B s) (complexify (pd s (h.readPhase B))) := by
  apply (Look.phase hh 0 (hh.phase_head B).plain.smooth s).replace_lab
  intro x hx
  rw [Hub.there, add_zero]
  have e := (hh.readPhase_germ B hx).fun_comp Complex.ofReal
  simp only [Function.comp_def, Complex.ofReal_add, Complex.ofReal_mul] at e
  simp only [Hub.home, sub_zero, Hub.phase]
  unfold complexify
  rw [← pd_ofReal]
  exact pd_congr_ev s e

theorem q_val (hx : x ∈ h.punct) (s : Fin 4) :
    h.qField B s x = (h.qa B x s : ℂ) := by
  rw [(hh.q_look B s).same hx, complexify, Hub.there, add_zero, hh.read_pd B hx]

theorem q_der (hx : x ∈ h.punct) (s t : Fin 4) :
    h.brush.d s (h.qField B t) x =
      (rad x : ℂ) * ((pd s (pd t (h.readPhase B)) (h.ax.lab x) : ℝ) : ℂ) := by
  rw [((hh.q_look B t).step0 hh s).eq x hx, Hub.there, add_zero, pow_one]
  unfold complexify
  rw [pd_ofReal]

end Good
end Hub

namespace Hub

def vField (h : Hub) (B : Branch) (x : Pt) :=
  (h.G (h.ax.lab x)).inv.mv (h.qa B x)

namespace Good

variable (hh : h.Good) (B : Branch)
include hh

/-- Identify phase transport: given the RHS formula involving
the raised phase gradient, apply the chain rule along the base ray
to see the phase-flow relation. -/
theorem phase_by (hu : COn ⊤ u h.punct) (hx : x ∈ h.punct)
    (e : v x = 2 * h.d0 x * ∑ s, h.vField B x s • h.brush.qVar u s x) :
    PhaseFlow h B u v x := by
  let φ (y : Pt) := (rad (h.home 0 y) : ℂ) * u (h.home 0 y)
  have der : DifferentiableAt ℝ φ (h.there 0 x) :=
    CAt.diff ((hh.at_home_rad 0 hx).mul ((Look.home hh 0 hu).lab x hx)) le_top
  have ray := (hh.conic (hh.sync_punct B hx)).clear.q_unique_vel
  have atEq : h.ax.fire h.G (h.label B x) (x 0) = h.there 0 x := by
    rw [hh.fire_label B hx, Hub.there, add_zero]
  have t : HasDerivAt (h.ax.fire h.G (h.label B x))
      ((h.tickRate B x)⁻¹ • h.vField B x) (x 0) := by
    simpa only [tickRate, hh.vel_label B hx, vField, hh.fire_label B hx] using! ray
  have chain := der.along_path t atEq
  rw [map_smul, fderiv_eq_sum] at chain
  have sum : (∑ s, h.vField B x s • pd s φ (h.there 0 x)) =
      ∑ s, h.vField B x s • h.brush.qVar u s x :=
    Finset.sum_congr rfl fun s _ => congrArg _ ((Look.radial hh 0 hu s).same hx).symm
  have factor : (h.tickRate B x)⁻¹ • (∑ s, h.vField B x s • pd s φ (h.there 0 x)) =
      v x * (h.bell B x)⁻¹ := by
    have a := Complex.ofReal_ne_zero.mpr (hh.d0_nz (h.dom_sub hx.1))
    have b := Complex.ofReal_ne_zero.mpr (hh.tick_neg B hx).ne
    rw [sum, e, bell, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  unfold PhaseFlow
  rw [← factor]
  apply chain.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by simp [φ, Hub.home, Hub.walk, Hub.aim]

end Good

open scoped Matrix Matrix.Norms.Elementwise

/-- Amplitude a/r in lab variables (no translation). -/
def wear (h : Hub) (a : Ten W) (y : Pt) : Ten ℂ :=
  (rad (h.home 0 y))⁻¹ • sample a (h.home 0 y)

namespace Good

variable (hh : h.Good) (B : Branch) {a b : Ten W}
include hh

theorem wear_look (ha : ∀ i, COn ⊤ (a i) h.punct) (i : IdS) :
    Look h 0 1 (a i) (fun y => h.wear a y i) :=
  Look.amp hh 0 (ha i)

theorem wear_reg (ha : ∀ i, COn ⊤ (a i) h.punct) (hx : x ∈ h.punct) :
    CAt ⊤ (h.wear a) (h.ax.lab x) := by
  rw [← show h.there 0 x = h.ax.lab x by simp [Hub.there]]
  exact contDiffAt_pi.mpr fun i => (hh.wear_look ha i).lab x hx

-- The frame quantity differentiated in `Conic.Good.cfront_hasDeriv`
-- coincides with ours up to sign (duration = sign × radius × ratio).

private theorem worn (hx : x ∈ h.punct) :
    h.latch B x *ᵥ sample a x =
      B.sgn⁻¹ • (x 0 - h.label B x 0) •
        ((h.rc B x)⁻¹ *ᵥ h.wear a (h.ax.fire h.G (h.label B x) (x 0))) := by
  have e : h.home 0 (h.ax.lab x) = x := by
    simpa only [Hub.there, add_zero] using hh.home_there 0 hx.1
  have bs : B.sgn ≠ 0 := by price only [B.abs_sgn]
  rw [hh.fire_label B hx, hh.duration B hx, wear, e, latch,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hx.2.ne']

/-- Identify amplitude transport: apply conic front operator formula
in the lab frame. -/
theorem amp_by {k : ℤ} (hk : k ≠ 0) (ha : ∀ i, COn ⊤ (a i) h.punct) (hx : x ∈ h.punct)
    (e : sample b x =
      ((h.d0 x : ℂ)^3 * (Complex.I * k) * (rad x : ℂ)^2) •
        h.s.cfront h.g (h.readPhase B) (h.wear a) (h.ax.lab x)) :
    AmpFlow h B k a b x := by
  let c := h.s.cfront h.g (h.readPhase B) (h.wear a) (h.ax.lab x)
  let d := ((rad x * h.ratio B x) / (2 * h.tickRate B x)) • ((h.rc B x)⁻¹ *ᵥ c)
  have sm : CAt 1 (h.wear a) (h.ax.fire h.G (h.label B x) (x 0)) := by
    rw [hh.fire_label B hx]; exact (hh.wear_reg ha hx).lower le_top
  have ray := (hh.conic (hh.sync_punct B hx)).cfront_hasDeriv (hh.clock_ne B hx)
    (hh.heart.decodes B (h.dom_sub hx.1) hx.2) sm
  rw [hh.fire_label B hx, hh.duration B hx, mul_assoc, mul_div_assoc, mul_smul] at ray
  have der : HasDerivAt (fun t => h.latch B (h.walk B x t) *ᵥ sample a (h.walk B x t))
      d (x 0) := by
    have bs : B.sgn ≠ 0 := by price only [B.abs_sgn]
    rw [← inv_smul_smul₀ bs d]
    apply (ray.const_smul B.sgn⁻¹).congr_of_eventuallyEq
    filter_upwards [hh.walk_near B hx] with t ht
    simpa only [rc, ht.2, walk_time] using! hh.worn B (a := a) ht.1
  intro i
  have val : inLatch h B k b i x = d i := by
    rw [inLatch, framed, e, Matrix.mulVec_smul, latch, Matrix.smul_mulVec]
    have rn := Complex.ofReal_ne_zero.mpr hx.2.ne'
    have tn := Complex.ofReal_ne_zero.mpr (hh.tick_neg B hx).ne
    have nz := hh.reed_nz B hx hk
    simp only [d, c, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    field_simp
    unfold reed
    ring
  rw [val]
  exact hasDerivAt_pi.mp der i

end Good
end Hub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
