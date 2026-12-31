module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Strong
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Transition
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.SafetyArmor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# Workspace in the chamber

We reserve space at a success of the strong placement, preparing for
the weak placement. In particular we reserve very small holes about
points in the chamber. Support conditions from the placements are in
physical coordinates; here we convert near the holes. We combine these
conditions with armor for safety.

Compare I, Xl and Xk. Here also record complete freedom from dirt
in the opposite chart (for `Shell.dirty`, which is truncated).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Cal Branching.Cyl SmoothBranching.Cyl Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances

/-! ## Relative distances -/

lemma rad_near (x y : V 4) : rad x ≤ rad y + 2 * dist x y := by
  have h := rad_add_le y (x - y)
  rw [add_sub_cancel] at h
  apply h.trans (add_le_add le_rfl _)
  rw [dist_eq_norm]
  exact (rad_le _).trans (by gcongr; norm_num [Real.sqrt_le_iff])

def height (z : V 4) : ℝ := rad (sp z)

lemma height_near (x y : V 4) : height x ≤ height y + 2 * dist x y := by
  have h := rad_add_le (sp y) (sp (x - y))
  rw [← sp_add, add_sub_cancel] at h
  apply h.trans (add_le_add le_rfl ((rad_le _).trans _))
  rw [dist_eq_norm]
  gcongr
  · norm_num [Real.sqrt_le_iff]
  · exact norm_sp_le _

@[simp] lemma height_shift (x : V 4) (t : ℝ) : height (x + tx t 0) = height x := by
  simp [height, sp_add]

lemma continuous_height : Continuous height := continuous_rad.comp continuous_sp

def Inset (w : ℝ) (x : V 4) : Prop :=
  x ∈ domI ∧ height (toI x) ≤ w

namespace Inset

variable {w τ : ℝ} {x : V 4}

lemma of (h : height x ≤ w) : Inset w (ofI x) := ⟨ofI_mem _, by rwa [toI_ofI]⟩

lemma mono {v : ℝ} (h : Inset w x) (hle : w ≤ v) : Inset v x := ⟨h.1, h.2.trans hle⟩

lemma form (h : Inset w x) (hle : w ≤ 0.117) :
    ∃ (a : ℝ) (y : V 3), 0 < a ∧ rad y ≤ w ∧ x = a • tx (-1) y := by
  have he := inside_place (inside_117 (h.2.trans hle))
  rw [ofI_toI h.1] at he
  exact ⟨_, _, Real.exp_pos _, h.2, he.trans (by rw [← tx_smul, mul_neg_one]; rfl)⟩

lemma neg (h : Inset w x) (hle : w ≤ 0.117) : x 0 < 0 := by
  obtain ⟨a, y, ha, _, rfl⟩ := form h hle
  simpa

lemma cavity (h : Inset w x) (hle : w ≤ 0.117) (hs : w < τ) : x ∈ Rig.cavity τ := by
  refine ⟨h.neg hle, ?_⟩
  obtain ⟨a, y, ha, hy, rfl⟩ := h.form hle
  simpa [sp_smul, rad_smul, abs_of_pos ha, mul_comm τ] using
    mul_lt_mul_of_pos_left (hy.trans_lt hs) ha

lemma rate (h : Inset w x) (hle : w ≤ 0.117) : rad x ≤ 2 * |x 0| := by
  obtain ⟨a, y, ha, hy, rfl⟩ := h.form hle
  have hx : ‖tx (-1) y‖ ≤ 1 := by
    rw [norm_tx]; exact max_le (by simp)
      (((norm_le_rad _).trans (hy.trans hle)).trans (by norm_num))
  simp only [rad_smul, Pi.smul_apply, tx_zero, smul_eq_mul, mul_neg_one, abs_neg]
  rw [mul_comm 2]
  gcongr
  exact (rad_le _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx |>.trans
    (by norm_num [Real.sqrt_le_iff]))

end Inset

lemma ofI_add (x : V 4) (t : ℝ) : ofI (x + tx t 0) = Real.exp (-t) • ofI x :=
  (place_shift .i x t).trans (by simp [place])

lemma ofI_scale (x : V 4) {a : ℝ} (ha : 0 < a) :
    ofI (x + tx (-Real.log a) 0) = a • ofI x := by
  rw [ofI_add, neg_neg, Real.exp_log ha]

lemma toI_scale {x : V 4} (hx : x ∈ domI) {a : ℝ} (ha : 0 < a) :
    a • x ∈ domI ∧ toI (a • x) = toI x + tx (-Real.log a) 0 := by
  have h := ofI_scale (toI x) ha
  rw [ofI_toI hx] at h
  rw [← h]
  exact ⟨ofI_mem _, toI_ofI _⟩

lemma Inset.scale {x : V 4} {w a : ℝ} (h : Inset w x) (ha : 0 < a) :
    Inset w (a • x) :=
  ⟨(toI_scale h.1 ha).1, by rw [(toI_scale h.1 ha).2, height_shift]; exact h.2⟩

/-- Either orientation of relative distance. -/
def By (δ : ℝ) (x y : V 4) := Around δ x y ∨ Around δ y x

lemma by_dist {δ : ℝ} {x y : V 4} (hδ : δ ∈ Icc 0 0.01) (h : By δ x y) :
    dist y x ≤ 2 * δ * rad x := by
  have h0 := hδ.1
  rcases h with h | h
  · rw [dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [h0]) (rad_nonneg _))
  · have hy : rad y ≤ 2 * rad x := by
      have hd : dist y x ≤ 0.01 * rad y := by
        rw [dist_comm, dist_eq_norm]
        exact h.trans (mul_le_mul_of_nonneg_right hδ.2 (rad_nonneg _))
      linarith only [hd, rad_near y x, rad_nonneg x]
    rw [dist_comm, dist_eq_norm, mul_comm 2, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hy h0)

def Neighbor (K : ℝ) : Prop :=
  ∀ ⦃x y : V 4⦄ ⦃δ : ℝ⦄, Inset 0.117 x → δ ∈ Icc 0 0.01 → By δ x y →
    y ∈ domI ∧ dist (toI y) (toI x) ≤ K * δ

theorem neighbor : ∃ K, 0 < K ∧ Neighbor K := by
  let U := Metric.closedBall (tx (-1) 0 : V 4) 0.5
  have hd : U ⊆ domI := by
    intro z hz
    have h : |z 0 - -1| ≤ 0.5 := by
      unfold U at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      simpa using (norm_le_pi_norm _ 0).trans hz
    exact .inr (by linarith only [(abs_le.mp h).2])
  obtain ⟨L, hL⟩ := ContDiffOn.exists_lipschitzOnWith
    (fun _ hz => (contDiffAt_toI (hd hz)).contDiffWithinAt)
    (by decide) (convex_closedBall ..) (isCompact_closedBall ..)
  refine ⟨(L + 1) * 4, by positivity, ?_⟩
  intro x y δ hx hδ h
  have hr := hx.rate le_rfl
  obtain ⟨a, z, ha, hz, rfl⟩ := hx.form le_rfl
  let u := tx (-1) z
  let v := a⁻¹ • y
  have hd' : dist v u ≤ 4 * δ := by
    have h' := by_dist hδ h
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ha.ne')
    rw [← dist_smul₀, show a • v = y by exact smul_inv_smul₀ ha.ne' _, Real.norm_of_nonneg ha.le,
      show a * (4 * δ) = 2 * δ * (2 * a) by ring]
    apply h'.trans
    gcongr
    · exact mul_nonneg (by norm_num) hδ.1
    · simpa [abs_of_pos ha] using hr
  have hu : dist u (tx (-1) 0) ≤ 0.117 := by
    rw [dist_eq_norm]
    simp [u, ← tx_sub, norm_tx]
    exact (norm_le_rad z).trans hz
  have hum : u ∈ U := hu.trans (by norm_num)
  have hv : v ∈ U := (dist_triangle _ u _).trans (by linarith only [hu, hd', hδ.2])
  rw [show y = a • v by rw [smul_inv_smul₀ ha.ne']]
  refine ⟨(toI_scale (hd hv) ha).1, ?_⟩
  rw [(toI_scale (hd hv) ha).2, (toI_scale (hd hum) ha).2, dist_add_right, mul_assoc]
  exact (hL.dist_le_mul _ hv _ hum).trans (by gcongr; simp)

/-! ## Locating dirt -/

/-- Radius of a reserved hole. Much smaller than the tent. -/
def pit (b : ℝ) := b ^ 900000

lemma pit_pos {b : ℝ} (h : 0 < b) : 0 < pit b := pow_pos h _

lemma pit_le {b : ℝ} (h : b ∈ Ioo 0 0.001) : pit b ≤ b :=
  pow_le_of_le_one h.1.le (h.2.le.trans (by norm_num)) (by decide)

/-- Every discrepancy occurs in the chamber and close to the indicated set. -/
def Buried (s : Shell) (Z : Set (V 4)) (r : ℝ) : Prop :=
  ∀ x, s.g x ≠ s.f x → x ∈ domI ∧ ∃ y ∈ Z, dist (toI x) y ≤ r

namespace Buried

variable {s : Shell} {Z : Set (V 4)} {r : ℝ} (h : Buried s Z r)
include h

lemma mono {Y} {a : ℝ} (hs : Z ⊆ Y) (hr : r ≤ a) : Buried s Y a := by
  intro x hn
  obtain ⟨hx, y, hy, hd⟩ := h x hn
  exact ⟨hx, y, hs hy, hd.trans hr⟩

lemma move (g) : Buried (s.move g) Z r := fun x hne => h x fun he => by
  apply hne
  rw [Shell.move_g, Shell.move_f, Pi.add_apply, Pi.sub_apply, he, add_sub_cancel]

lemma dirty {a : ℝ} (hr : r < a) {z} (hz : z ∈ s.dirty) : ∃ y ∈ Z, dist z y ≤ a := by
  have hz := hz.2
  rw [tsupport, Metric.mem_closure_iff] at hz
  obtain ⟨w, hw, hw'⟩ := hz _ (sub_pos.mpr hr)
  rw [Function.mem_support, Pi.sub_apply, Ne, sub_eq_zero, s.eq_at] at hw
  obtain ⟨_, y, hy, hd⟩ := h _ hw
  rw [toI_ofI] at hd
  exact ⟨y, hy, (dist_triangle z w y).trans (by linarith only [hw', hd])⟩

lemma inset {w} (ht : ∀ z ∈ Z, height z < w) {x} (hne : s.g x ≠ s.f x) :
    Inset (w + 2 * r) x := by
  obtain ⟨hx, y, hy, hd⟩ := h _ hne
  exact ⟨hx, (height_near _ y).trans (by linarith only [ht y hy, hd])⟩

end Buried

lemma Inset.dirty {s : Shell} {x : V 4} (hx : Inset 0.211 x) (hne : s.g x ≠ s.f x) :
    toI x ∈ s.dirty := by
  by_contra ht
  exact hne (((Shell.notMem_dirty_physical hx.1 hx.2).mp ht).self_of_nhds)

open SmoothBranching.PRS SmoothBranching.PRS.Mirror in
/-- A narrow physical discrepancy set only dirties this chamber, not the opposite one. -/
private lemma clean_rev {s : Shell} (h : ∀ x, s.g x ≠ s.f x → Inset 0.104 x) :
    s.rev.dirty = ∅ := by
  have r : (0 : ℝ) < 0.104 := by norm_num
  have bound : 0.211 < dual 0.104 := by
    rw [← dual_dual (show (0 : ℝ) < 0.211 by norm_num)]
    exact dual_anti r (dual_pos _) dual_rear
  apply eq_empty_iff_forall_notMem.mpr
  intro z
  rw [Shell.notMem_dirty_imp]
  intro hz
  change height z ≤ 0.211 at hz
  filter_upwards [continuous_height.continuousAt.eventually
    (gt_mem_nhds (hz.trans_lt bound))] with y hy
  have hpoint : s.g (PRS.turn true (ofI y)) = s.f (PRS.turn true (ofI y)) := by
    by_contra hn
    exact (not_le.mpr hy) ((other_le_dual r true y).mp (h _ hn))
  rw [Shell.eq_at, Shell.rev_g, Shell.rev_f,
    face_apply _ _ (ofI_ne _), face_apply _ _ (ofI_ne _), hpoint]

/-- Use of the strong support condition. -/
lemma strong_buried : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ (k : Kit) (s : Shell),
    (∀ i, k.has i → Inset 0.117 (k.vertex i).x) →
    EqOn s.f s.g (Optic.unpunctured 1000000 b k) → s.g 0 = s.f 0 →
    Buried s (slotSet k) (pit b / 16) := by
  obtain ⟨K, hk, hK⟩ := neighbor
  have hp : 0 < (16 * K)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.01))]
  intro b hb hu hv k s hi he h0 x hn
  change 0 < b at hb
  have hb' := hv.trans (by norm_num : (0.01 : ℝ) ≤ 1)
  obtain ⟨i, hki, har⟩ : ∃ i, k.has i ∧ Around (b ^ 1000000) (k.vertex i).x x := by
    by_contra! h
    refine hn (he ⟨fun (hx : x = 0) => hn (hx ▸ h0), fun i hk => le_of_not_gt ?_⟩).symm
    exact fun ht => h i hk.1 ht.le
  have hsmall (n : ℕ) (hn : n ≠ 0) : b ^ n ≤ b := pow_le_of_le_one hb.le hb' hn
  obtain ⟨hx, hd⟩ := hK (hi i hki)
    ⟨(pow_pos hb _).le, (hsmall _ (by decide)).trans hv⟩ (.inl har)
  refine ⟨hx, _, ⟨i, hki, rfl⟩, hd.trans ?_⟩
  rw [show (1000000 : ℕ) = 100000 + 900000 by decide, pow_add, ← mul_assoc, pit,
    div_eq_mul_inv, mul_comm (b ^ 900000)]
  refine mul_le_mul_of_nonneg_right ?_ ((pow_pos hb _).le)
  apply (mul_le_mul_of_nonneg_left ((hsmall _ (by decide)).trans hu) hk.le).trans
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

lemma vertex_shift (k : Kit) {i : ℕ} (hx : (k.v i).x ∈ domI) (n : ℤ) :
    (k.vertex (i, n)).x =
      ofI (toI (k.v i).x + tx (-(n * (shift k.period))) 0) := by
  rw [ofI_add, neg_neg, ← shift_mul, exp_shift, ofI_toI hx]
  rfl

lemma slot_periodic {k : Kit} (h : ∀ i, k.has i → (k.vertex i).x ∈ domI) :
    Function.Periodic (· ∈ slotSet k) (tx (shift k.period) 0) := by
  have e (i) (hi : i ∈ k.slots) (n : ℤ) : toI (k.vertex (i, n)).x =
      toI (k.v i).x + tx (-(n * shift k.period)) 0 := by
    rw [vertex_shift k (by simpa using h (i, 0) hi), toI_ofI]
  refine fun z => propext ⟨?_, ?_⟩
  · rintro ⟨⟨i, n⟩, hi, he⟩
    refine ⟨(i, n + 1), hi, ?_⟩
    rw [e i hi] at he ⊢
    rw [← eq_sub_iff_add_eq] at he
    rw [he, add_sub_assoc, ← tx_sub, sub_zero]
    push_cast; ring_nf
  · rintro ⟨⟨i, n⟩, hi, rfl⟩
    refine ⟨(i, n - 1), hi, ?_⟩
    rw [e i hi, e i hi, add_assoc, ← tx_add, add_zero]
    push_cast; ring_nf

/-! ## Budget for holes -/

structure Pad where
  a : Armor
  w : ℝ
deriving Inhabited

variable [SiteCore]

namespace Pad

variable (d : Pad) (φ : Farm)

def pit : ℝ := Mirror.pit d.a.b

/-- The region available after reserving tents. -/
def stage (Z : Set (V 4)) : Set (V 4) := {x | height x < d.w} \ d.a.tent Z

/-- Wing for new vertices, in the cores of new tents but still off the old tents. -/
def wing (Z Y : Set (V 4)) : Set (V 4) :=
  d.stage Z ∩ Metric.thickening (d.pit / 16) Y

structure Good : Prop where
  farm : φ.Valid
  armor : d.a.Good φ
  fit : d.w < d.a.δ / 10
  small : 10 * d.a.b < d.w
  short : ∀ {r s}, Header φ r s → Rig.Short 0.1 (4 * d.w) (met s.f)

/-- Reservation grid. -/
structure Grid (p : ℕ) (Z : Set (V 4)) : Prop where
  periodic : Function.Periodic (· ∈ Z) (tx (shift p) 0)
  tube : ∀ z ∈ Z, height z < d.w
  sep : Z.Pairwise (fun z u => d.a.b ^ 500 < dist z u)

/-- Screened on this grid. -/
structure Cover (s : Shell) (Z : Set (V 4)) : Prop where
  good : d.Good φ
  header : ∃ r, Header φ r s
  guard : d.a.Guard φ s
  grid : d.Grid s.p Z
  buried : Buried s Z (3 * d.pit / 4)

variable {d φ} {s : Shell} {Z Y : Set (V 4)} {x : V 4}

namespace Good

variable (h : d.Good φ)
include h

lemma pos : 0 < d.a.b := h.armor.b_mem.1

lemma small_one : d.a.b < 1 := h.armor.b_mem.2.trans (by norm_num)

lemma sub : 10 * d.w < φ.rho := by linarith only [h.fit, h.armor.δ_mem.2]

lemma main : d.w < 0.001 := by linarith only [h.sub, h.farm.rho_lt]

lemma narrow : d.w < φ.rho := by linarith only [h.sub, h.farm.rho_pos]

lemma width : 0 < d.w := by linarith only [h.small, h.pos]

lemma fit' : d.w < d.a.δ / 5 := by linarith only [h.fit, h.armor.δ_mem.1]

lemma pit_pos : 0 < d.pit := Mirror.pit_pos h.pos

lemma pit_small : 10 * d.pit < d.w := by
  have hp : d.pit ≤ d.a.b := pit_le h.armor.b_mem
  linarith only [hp, h.small]

lemma room : 10 * d.pit < d.a.b ^ 600 := by
  have hu : (10 : ℝ) * d.a.b ^ 899400 < 1 := by
    have : d.a.b ^ 899400 ≤ d.a.b :=
      pow_le_of_le_one h.pos.le h.small_one.le (by decide)
    linarith only [this, h.armor.b_mem.2]
  unfold pit Mirror.pit
  rw [show (900000 : ℕ) = 899400 + 600 by decide, pow_add, ← mul_assoc]
  exact mul_lt_of_lt_one_left (pow_pos h.pos _) hu

lemma tent : d.a.b ^ 600 ≤ d.a.b ^ 500 :=
  pow_le_pow_of_le_one h.pos.le h.small_one.le (by decide)

lemma wing_disjoint : Disjoint (d.stage Y) (d.wing Z Y) := by
  refine disjoint_left.mpr ?_
  rintro z hz ⟨_, hw⟩
  obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp hw
  exact hz.2 (Armor.mem_tent.mpr ⟨y, hy, by linarith only [hd, h.room, h.pit_pos]⟩)

lemma buried_loose (hb : Buried s Z (d.pit / 16)) : Buried s Z (3 * d.pit / 4) :=
  hb.mono subset_rfl (by linarith only [h.pit_pos])

lemma dirty (hb : Buried s Z (3 * d.pit / 4)) :
    ∀ z ∈ s.dirty, ∃ y ∈ Z, dist z y ≤ d.pit :=
  fun _ => hb.dirty (by linarith only [h.pit_pos])

lemma chamber (hb : Buried s Z (3 * d.pit / 4)) (ht : ∀ y ∈ Z, height y < d.w)
    (hne : s.g x ≠ s.f x) : Inset (2 * d.w) x :=
  (hb.inset ht hne).mono (by linarith only [h.pit_small, h.width])

lemma clean (hb : Buried s Z (3 * d.pit / 4)) (ht : ∀ y ∈ Z, height y < d.w) :
    s.dirty ⊆ {z | height z < φ.rho} ∧ s.rev.dirty = ∅ := by
  refine ⟨?_, clean_rev fun _ hne =>
    (h.chamber hb ht hne).mono (by linarith only [h.main])⟩
  intro z hz
  obtain ⟨y, hy, hd⟩ := h.dirty hb z hz
  exact (height_near z y).trans_lt (by linarith only [hd, ht y hy, h.sub, h.pit_small, h.width])

end Good

namespace Cover

variable (h : d.Cover φ s Z)
include h

lemma holes : d.a.Holes s Z where
  periodic := h.grid.periodic
  sep _ hz _ hu := h.grid.sep hz hu
  tube _ hz := (h.grid.tube _ hz).trans h.good.fit
  dirty := h.good.dirty h.buried

lemma chamber (hne : s.g x ≠ s.f x) : Inset (2 * d.w) x :=
  h.good.chamber h.buried h.grid.tube hne

lemma clean (hx : x ∈ d.stage Z) : x ∉ s.dirty :=
  fun hm => hx.2 (h.holes.dirty_subset ⟨h.good.pos.le, h.good.small_one.le⟩ hm)

lemma mono (hs : Z ⊆ Y) (hg : d.Grid s.p Y) : d.Cover φ s Y :=
  { h with grid := hg, buried := h.buried.mono hs le_rfl }

lemma isOpen_stage : IsOpen (d.stage Z) :=
  (isOpen_lt continuous_height continuous_const).sdiff (h.holes.isClosed_tent h.good.pos)

lemma periodic_stage : Function.Periodic (· ∈ d.stage Z) (tx s.P 0) := by
  intro x
  simp only [stage, Set.mem_sdiff, mem_ofPred, height_shift, h.holes.periodic_tent x]

lemma isOpen_wing : IsOpen (d.wing Z Y) :=
  h.isOpen_stage.inter Metric.isOpen_thickening

lemma periodic_wing (hg : d.Grid s.p Y) :
    Function.Periodic (· ∈ d.wing Z Y) (tx s.P 0) := by
  intro x
  simp only [wing, mem_inter_iff, h.periodic_stage x, Metric.mem_thickening_iff]
  have hp := hg.periodic
  change Function.Periodic (· ∈ Y) (tx s.P 0) at hp
  apply propext
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y, hy, hd⟩
    exact ⟨_, (hp.sub_eq y).mpr hy, by rwa [← dist_add_right x _ (tx s.P 0), sub_add_cancel]⟩
  · rintro ⟨y, hy, hd⟩
    exact ⟨_, (hp y).mpr hy, by rwa [dist_add_right]⟩

lemma stable : ∃ S : Safety, S.Stable φ s := by
  obtain ⟨r, hs⟩ := h.header
  obtain ⟨S, _, ht⟩ := h.good.armor.stable hs h.guard h.holes
  exact ⟨S, ht⟩

lemma sight (hx : x ∈ d.stage Z) {p} (hp : rad p = 1) :
    ∃ q, rad q = 1 ∧ rad (q - p) < 0.001 ∧ Sight φ s x q :=
  let ⟨_, hs⟩ := h.header
  h.good.armor.sight hs h.guard h.holes (hx.1.trans h.good.fit') hx.2 hp

lemma ports : d.stage Z ⊆ {z | Port φ s z} :=
  let ⟨_, hs⟩ := h.header
  fun _ hz => h.good.armor.port hs h.guard h.holes (hz.1.trans h.good.fit') hz.2

end Cover

lemma Cover.assets {m : Brief} {t : Hb.Tier} {q : Hb.Program} (h : d.Cover m.φ s Z)
    (hm : Marked m t s q) (hs : Spare m.c s.i q (d.stage Z)) :
    Assets m t ⟨s, q, default⟩ :=
  ⟨hm, h.stable, hs.mono h.ports, (h.good.clean h.buried h.grid.tube).2⟩

/-- Reservations ready for a second placement. -/
structure Ready (d : Pad) (m : Brief) (s : Shell) (Z Y : Set (V 4)) (q : Hb.Program) :
    Prop extends d.Cover m.φ s Z where
  tight : Buried s Z (d.pit / 16)
  sub : Z ⊆ Y
  new : d.Grid s.p Y
  spare : Spare m.c s.i q (d.stage Y)
  hinges : Hinges m s q (d.wing Z Y)

variable {m : Brief} {q : Hb.Program}

lemma prepare (h : d.Good m.φ) {r : ℝ} (hs : Header m.φ r s)
    (hg : d.a.Guard m.φ s) (hb : Buried s Z (d.pit / 16))
    (hp : Function.Periodic (· ∈ Z) (tx s.P 0))
    (hq : Board m d.a.b d.w Z Y s q) : d.Ready m s Z Y q where
  good := h
  header := ⟨r, hs⟩
  guard := hg
  grid := ⟨hp, fun _ hz => hq.tube _ (hq.subset hz), hq.separated.mono hq.subset⟩
  buried := h.buried_loose hb
  tight := hb
  sub := hq.subset
  new := ⟨hq.periodic, hq.tube, hq.separated⟩
  spare := hq.spare.mono fun _ hz =>
    ⟨hz.1, Armor.notMem_tent.mpr fun y hy => h.tent.trans_lt (hz.2 y hy)⟩
  hinges := hq.hinges.mono fun _ hz =>
    ⟨⟨hq.tube _ hz.1, Armor.notMem_tent.mpr fun y hy =>
      h.tent.trans_lt (hq.separated hz.1 (hq.subset hy) (fun e => hz.2 (e ▸ hy)))⟩,
     Metric.mem_thickening_iff.mpr ⟨_, hz.1, by rw [dist_self]; linarith only [h.pit_pos]⟩⟩

lemma Ready.assets (h : d.Ready m s Z Y q) (hm : Marked m .base s q) :
    Assets m .base ⟨s, q, default⟩ :=
  (h.toCover.mono h.sub h.new).assets hm h.spare

/-! ## The mask -/

/-- A smooth mask constant outside reserved holes and blackout on their cores. -/
structure Mask (d : Pad) (p : ℕ) (Y : Set (V 4)) (μ : V 4 → ℝ) : Prop where
  zero : μ 0 = 0
  echo : Echo p μ
  cd : ∀ x ∈ X, ContDiffAt ℝ ∞ μ x
  blackout : ∀ z, ∀ y ∈ Y, dist z y ≤ d.pit / 3 → μ (ofI z) = 0
  clear : ∀ x ∈ X, μ x ≠ 1 → x ∈ domI ∧ ∃ y ∈ Y, dist (toI x) y ≤ 2 * d.pit / 3

variable {p : ℕ}

private lemma cutout (h : d.Good φ) (hg : d.Grid p Y) :
    ∃ f : V 4 → ℝ, ContDiff ℝ ∞ f ∧ f.Periodic (tx (shift p) 0) ∧
      (∀ z, ∀ y ∈ Y, dist z y ≤ d.pit / 3 → f z = 0) ∧
      (∀ z, f z ≠ 1 → ∃ y ∈ Y, dist z y ≤ 2 * d.pit / 3) := by
  have hp := h.pit_pos
  let b : ContDiffBump (0 : V 4) :=
    ⟨d.pit / 3, 2 * d.pit / 3, by positivity, by linarith only [hp]⟩
  have ex (z : V 4) : ∃ c : ℝ, (∀ y ∈ Y, dist z y ≤ 2 * d.pit → c = 1 - b (z - y)) ∧
      (c ≠ 1 → ∃ y ∈ Y, dist z y ≤ 2 * d.pit / 3) := by
    by_cases e : ∃ y ∈ Y, dist z y ≤ 2 * d.pit
    · obtain ⟨y, hy, hd⟩ := e
      refine ⟨1 - b (z - y), fun u hu hr => ?_, fun hc => ⟨y, hy, ?_⟩⟩
      · have : y = u := by
          by_contra hn
          have hz := dist_triangle y z u
          rw [dist_comm y z] at hz
          linarith only [hg.sep hy hu hn, hz, hd, hr, hp, h.room, h.tent]
        rw [this]
      · by_contra! hlo
        apply hc
        rw [b.zero_of_le_dist, sub_zero]
        rw [dist_zero_right, ← dist_eq_norm]
        exact hlo.le
    exact ⟨1, fun y hy hd => (e ⟨y, hy, hd⟩).elim, by simp⟩
  choose f zone clear using ex
  refine ⟨f, contDiff_iff_contDiffAt.mpr fun z => ?_, fun z => ?_,
    fun z y hy hd => ?_, clear⟩
  · by_cases e : ∃ y ∈ Y, dist z y ≤ d.pit
    · obtain ⟨y, hy, hd⟩ := e
      have hc : ContDiff ℝ ∞ (fun z => 1 - b (z - y)) :=
        contDiff_const.sub (b.contDiff.comp (contDiff_id.sub contDiff_const))
      apply hc.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
        (ge_mem_nhds (show dist z y < 2 * d.pit by linarith only [hp, hd]))] with w hw
      exact zone w y hy hw
    · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds z (show 0 < d.pit / 3 by positivity)] with w hw
      by_contra hn
      obtain ⟨y, hy, hd⟩ := clear w hn
      apply e
      rw [Metric.mem_ball, dist_comm] at hw
      exact ⟨y, hy, (dist_triangle z w y).trans (by linarith only [hw, hd])⟩
  · by_cases e : ∃ y ∈ Y, dist z y ≤ 2 * d.pit
    · obtain ⟨y, hy, hd⟩ := e
      rw [zone _ _ ((hg.periodic y).mpr hy) (by rwa [dist_add_right]),
        zone _ _ hy hd, add_sub_add_right_eq_sub]
    · have c : f z = 1 := by
        by_contra hn
        obtain ⟨y, hy, hd⟩ := clear z hn
        exact e ⟨y, hy, by linarith only [hp, hd]⟩
      rw [c]
      by_contra hn
      obtain ⟨y, hy, hd⟩ := clear _ hn
      apply e
      refine ⟨_, (hg.periodic.sub_eq y).mpr hy, ?_⟩
      rw [← dist_add_right z _ (tx (shift p) 0), sub_add_cancel]
      linarith only [hp, hd]
  · rw [zone _ _ hy (by linarith only [hp, hd]), b.one_of_mem_closedBall, sub_self]
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hd

lemma Good.mask (h : d.Good φ) (hg : d.Grid p Y) :
    ∃ μ, d.Mask p Y μ := by
  classical
  obtain ⟨f, hf, he, hb, hc⟩ := cutout h hg
  let μ := fun x => if x = 0 then 0 else if x ∈ domI then f (toI x) else 1
  have ha {x} (hx : x ∈ domI) : μ x = f (toI x) :=
    (ite_eq_right (show x ≠ 0 by rw [← ofI_toI hx]; exact ofI_ne _)).trans (ite_eq_left hx)
  have clear (x) (hx : x ∈ X) (hn : μ x ≠ 1) :
      x ∈ domI ∧ ∃ y ∈ Y, dist (toI x) y ≤ 2 * d.pit / 3 := by
    by_cases hi : x ∈ domI
    · exact ⟨hi, hc _ (ha hi ▸ hn)⟩
    · exact (hn ((ite_eq_right hx).trans (ite_eq_right hi))).elim
  have pos {x} (hx : 0 < x 0) : μ x = 1 := by
    by_contra hn
    obtain ⟨hi, y, hy, hd⟩ := clear x (show x ≠ 0 by rintro rfl; simp at hx) hn
    have hj : Inset 0.117 x :=
      ⟨hi, (height_near _ y).trans
        (by linarith only [hg.tube y hy, hd, h.main, h.pit_small])⟩
    exact (hj.neg le_rfl).not_ge hx.le
  have split {x : V 4} (hx : x ≠ 0) : x ∈ domI ∨ 0 < x 0 := by
    by_contra! hn
    have hn' := hn.1
    simp [domI] at hn'
    apply hx
    rw [← tx_sp x, hn'.1, le_antisymm hn.2 hn'.2]
    simp
  refine ⟨μ, ite_eq_left rfl, fun x => ?_, fun x hx => ?_, fun z y hy hd => ?_, clear⟩
  · by_cases hx : x = 0
    · rw [hx]; simp [dy]
    rw [dy, ← exp_shift]
    rcases split hx with hx | hx
    · obtain ⟨hi, ht⟩ := toI_scale hx (Real.exp_pos (shift p))
      rw [ha hi, ht, ha hx, Real.log_exp]
      simpa [← tx_neg, sub_eq_add_neg] using he.sub_eq (toI x)
    · rw [pos (by exact mul_pos (Real.exp_pos _) hx), pos hx]
  · rcases split hx with hx | hx
    · apply (hf.contDiffAt.comp _ (contDiffAt_toI hx)).congr_of_eventuallyEq
      exact (isOpen_domI.eventually_mem hx).mono fun _ hy => ha hy
    · apply contDiffAt_const.congr_of_eventuallyEq
      exact ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => pos hy
  · rw [ha (ofI_mem z), toI_ofI]
    exact hb z y hy hd

variable {μ : V 4 → ℝ}

/-- Retaining a hole condition after another placement. -/
lemma Mask.buried (hm : d.Mask p Y μ) (h : d.Good φ) (hZ : Z ⊆ Y)
    (hs : Buried s Z (d.pit / 16))
    {t : Shell} (h0 : t.g 0 = t.f 0)
    (ht : ∀ x, μ x = 1 → s.f x = s.g x → t.f x = t.g x) : Buried t Y (3 * d.pit / 4) := by
  intro x hn
  have hx : x ≠ 0 := fun hx => hn (hx ▸ h0)
  by_cases he : μ x = 1
  · exact hs.mono hZ (by linarith only [h.pit_pos]) x fun h => hn (ht x he h.symm).symm
  · obtain ⟨hi, y, hy, hd⟩ := hm.clear x hx he
    exact ⟨hi, y, hy, by linarith only [hd, h.pit_pos]⟩

def Dark (d : Pad) (Y : Set (V 4)) (μ : V 4 → ℝ) (B : ℝ) : Prop :=
  ∀ ⦃x z : V 4⦄, x ∈ domI → (∃ y ∈ Y, dist (toI x) y ≤ d.pit / 16) →
    By B⁻¹ x z → μ z = 0

lemma Mask.dark (hm : d.Mask p Y μ) (h : d.Good φ) (hg : d.Grid p Y) :
    ∀ᶠ B in atTop, d.Dark Y μ B := by
  obtain ⟨K, _, hK⟩ := neighbor
  have hz : Tendsto (fun B : ℝ => K * B⁻¹) atTop (𝓝 0) :=
    by simpa using tendsto_inv_atTop_zero.const_mul K
  have hp : 0 < d.pit / 16 := by linarith only [h.pit_pos]
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.01)),
    hz.eventually (ge_mem_nhds hp)] with B hb hu hl
  rintro x z hx ⟨y, hy, hd⟩ ha
  have hi : Inset 0.117 x :=
    ⟨hx, (height_near _ y).trans (by linarith only [hd, hg.tube y hy, h.main, h.pit_small])⟩
  obtain ⟨he, he'⟩ := hK hi ⟨inv_nonneg.mpr hb, hu⟩ ha
  rw [← ofI_toI he]
  apply hm.blackout _ y hy
  exact (dist_triangle _ (toI x) _).trans (by
    have hk := he'.trans hl
    linarith only [hk, hd, hp])

omit [SiteCore] in
lemma Dark.maskGood {B : ℝ} (hd : d.Dark Y μ B) (hZ : Z ⊆ Y)
    (hs : Buried s Z (d.pit / 16)) {k : Kit}
    (hg : k.g = s.g) (hf : k.f = s.f) (hm : k.mask = μ)
    (hw : ∀ i, k.big i → (k.vertex i).x ∈ domI ∧ toI (k.vertex i).x ∈ d.wing Z Y) :
    k.MaskGood B := by
  intro z _ hn
  rw [hm] at hn
  refine ⟨fun x ha => ?_, fun i hi ha => ?_⟩
  · rw [hf, hg]
    by_contra hne
    obtain ⟨hx, y, hy, hxy⟩ := hs _ (Ne.symm hne)
    exact hn (hd hx ⟨y, hZ hy, hxy⟩ (.inr ha))
  · obtain ⟨hx, _, hi⟩ := hw i hi
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hi
    exact hn (hd hx ⟨y, hy, hxy.le⟩ (.inl ha))

end Pad

/-- The intermediate goal between placements. -/
def Room (m : Brief) (h I : ℕ) : Prop :=
  ∃ s : Site, Medal m h .base 0.200 s ∧ IsCd I s.f ∧
    ∃ (d : Pad) (Z Y : Set (V 4)), d.Ready m s.shell Z Y s.program

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
