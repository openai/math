module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.BootDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSliceEst
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Geometry of the nonlinear extension

Geometry shared across the exterior bootstrap tool (`Boot`),
the correction iteration (both interior and exterior), and high persistence.
We solve on spatial tori, which motivates two uses of tapers: setting up
the equation on the torus, and returning to physical space.

* Compactness tools for obtaining margins and choosing radii.
* Time folding and spatial translations (`hop`).
* `Taper`: 1 on a smaller spatial ball and supported on a larger one,
  also rolled to the torus. Gives a smooth map from the torus to the larger ball.
* Support condition `Keeps` on corrections, and unrolling via `Taper.cut`.
* Strict rim, collar and flux. `Fence`: maintaining support by inflow.
* Jet bounds and classical compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate
open Set Filter Topology

open Extensions
open ER Torus
open Wave hiding tube
open Cyl hiding slab

variable {a b r R L : ℝ}

/-! ## Compact margins and boxes -/

/-- Relax an inequality when checking an open condition on a compact set. -/
theorem relax {X : Type} [TopologicalSpace X] {K : Set X} {P : X → Prop} {f : X → ℝ}
    (hc : IsCompact K) (hf : Continuous f) {t : ℝ}
    (h : ∀ x ∈ K, f x ≤ t → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝 t, ∀ x ∈ K, f x ≤ r → P x := by
  apply hc.eventually_forall_of_forall_eventually
  intro x hx
  rcases le_or_gt (f x) t with he | he
  · exact ((continuousAt_snd (p := (t, x))).eventually (h x hx he)).mono fun _ hy _ => hy
  · exact ((isOpen_lt continuous_fst (hf.comp continuous_snd)).eventually_mem
      (x := (t, x)) he).mono fun _ hy hz => (not_lt_of_ge hz hy).elim

theorem compact_cyl {D} (hc : IsCompact D) (a b) : IsCompact (cyl D a b) := by
  let e := (X.consEquiv 3).toHomeomorph.symm
  exact e.isCompact_preimage.2 (isCompact_Icc.prod hc)

theorem compact_box (R a L) : IsCompact (box R a L) :=
  compact_cyl (ball_compact R) _ _

theorem box_mono (hle : r ≤ R) : box r a L ⊆ box R a L :=
  fun _ hx => ⟨hx.1, le_trans hx.2 hle⟩

theorem widen {P : X 4 → Prop} (h : ∀ x ∈ box R a L, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝 R, ∀ x ∈ box r a L, P x := by
  filter_upwards [relax (compact_box (R+1) a L) continuous_rad
    (fun x hx he => h x ⟨hx.1, he⟩), gt_mem_nhds (lt_add_one R)] with r hr hle
  exact fun x hx => hr x (box_mono hle.le hx) hx.2

theorem collar {P : X 4 → Prop} (h : ∀ x ∈ box R a L, rad x = R → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝 R, ∀ x ∈ box R a L, r ≤ rad x → P x := by
  filter_upwards [continuousAt_id.neg.eventually <| relax (compact_box R a L) continuous_rad.neg
    (fun x hx he => h x hx (le_antisymm hx.2 (neg_le_neg_iff.mp he)))] with r hr
  exact fun x hx he => hr x hx (neg_le_neg he)

theorem room {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [ProperSpace E]
    {K : Set X} {P : X × E → Prop} {B : ℝ} (hc : IsCompact K)
    (h : ∀ x ∈ K, ∀ z, ‖z‖ ≤ B → ∀ᶠ y in 𝓝 (x, z), P y) :
    ∀ᶠ t in 𝓝 B, ∀ x ∈ K, ∀ z, ‖z‖ ≤ t → P (x, z) := by
  have s := hc.prod (isCompact_closedBall (0 : E) (B+1))
  filter_upwards [relax s continuous_snd.norm (fun p hp => h p.1 hp.1 p.2),
    gt_mem_nhds (lt_add_one B)] with t ht ht'
  exact fun x hx z hz => ht (x, z) ⟨hx, mem_closedBall_zero_iff.mpr (hz.trans ht'.le)⟩ hz

variable {x : X 4}

theorem rad_shift (x : X 4) (t) : rad (x + X.cons t 0) = rad x := by simp [rad]

theorem fold_time (a) (hL : 0 < L) (x : X 4) :
    ∃ y ∈ slab (Icc a (a+L)), ∃ m : ℤ, x = y + X.cons (m*L) 0 := by
  obtain ⟨m, y, hy, e⟩ := exists_base a hL x
  exact ⟨y, Ico_subset_Icc_self hy, m, e⟩

theorem fold_box (a) (hL : 0 < L) (hx : x ∈ tube R) :
    ∃ y ∈ box R a L, ∃ m : ℤ, x = y + X.cons (m*L) 0 := by
  obtain ⟨y, hy, m, rfl⟩ := fold_time a hL x
  refine ⟨y, ⟨hy, ?_⟩, m, rfl⟩
  change rad y ≤ R
  rw [← rad_shift y (m * L)]
  exact hx

/-! ## Slabs and cubes -/

-- Shared spatial lattice translation, strip and cube geometry from SliceEst.

export Wave.FIR (strip strip_closed strip_regular jets_strip jets_strip_all
  hop hop_time hop_tail hop_cons hop_slab hop_cube hop_eq per_hop cAt_translate
  SPer SPer.hop_eq SPer.pds SPer.bound brick compact_brick hop_brick)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X 4 → E} {k : ℕ∞} {I : Set ℝ}

theorem pds_translate (w d) (u : X 4 → E) :
    pds w (fun x => u (x+d)) = fun x => pds w u (x+d) :=
  pds_comp_add_right ..

theorem periodic_pds (h : Cyl.Periodic u L) (w) : Cyl.Periodic (pds w u) L :=
  Function.Periodic.pds h w

abbrev Radius (r : ℝ) : Prop := r ∈ Ioo 0 Real.pi

/-- Copies of one ball, periodically extended. -/
abbrev islands (r : ℝ) := orbit (ball r)

theorem islands_closed (r) : IsClosed (islands r) :=
  isClosed_orbit (ball_compact r)

namespace Radius
variable {y : X 3}

theorem lt (h : Radius R) (hr : r ∈ Ioo 0 R) : Radius r := ⟨hr.1, hr.2.trans h.2⟩

theorem domain (h : Radius r) : CylDomain (ball r) := ball_cylDomain_pi h.1 h.2

theorem cube (h : Radius r) : ball r ⊆ cube 3 :=
  fun y hy => mem_cube_of_lt ((norm_le_len y).trans_lt (lt_of_le_of_lt hy h.2))

theorem mem_islands (h : Radius r) (hy : y ∈ Torus.cube 3) :
    y ∈ islands r ↔ len y ≤ r := by
  refine ⟨fun he => ?_, fun he => subset_orbit _ he⟩
  change y ∈ ball r
  rw [← orbit_inter_cube h.cube]
  exact ⟨he, hy⟩

theorem off_islands (h : Radius r) (hx : x.tail ∈ Torus.cube 3) (hr : r < rad x) :
    x.tail ∉ islands r :=
  fun he => hr.not_ge ((h.mem_islands hx).mp he)

end Radius

theorem hop_islands (x m) : (hop x m).tail ∈ islands r ↔ x.tail ∈ islands r := by
  rw [hop_tail]
  exact (per_orbit _ _ _).to_iff

theorem off_islands_nhds (h : x.tail ∉ islands r) :
    ∀ᶠ y : X 4 in 𝓝 x, y.tail ∉ islands r :=
  X.continuous_tail.continuousAt.eventually ((islands_closed _).isOpen_compl.eventually_mem h)

/-! ## Tapers -/

/-- Fixed smooth cutoff. -/
structure Taper (r R : ℝ) where
  χ : X 3 → ℝ
  sep : r ∈ Ioo 0 R
  big : Radius R
  range (y) : χ y ∈ Icc 0 1
  cAt {k : ℕ∞} (y) : CAt k χ y
  core {y} : len y ≤ r → ∀ᶠ z in 𝓝 y, χ z = 1
  edge {y} : R ≤ len y → ∀ᶠ z in 𝓝 y, χ z = 0

theorem Radius.taper (h : Radius R) (hr : r ∈ Ioo 0 R) : Nonempty (Taper r R) := by
  obtain ⟨s, hs, hRs⟩ := exists_between hr.2
  obtain ⟨t, hst, ht⟩ := exists_between hRs
  have hs' := hr.1.trans hs
  have ht' := hs'.trans hst
  have d := sub_pos.mpr (pow_lt_pow_left₀ hst hs'.le (by decide : (2 : ℕ) ≠ 0))
  exact ⟨{
    χ := fun y => Real.smoothTransition ((t^2 - len y^2) / (t^2 - s^2))
    sep := hr
    big := h
    range := fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    cAt := fun _ => (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_len_sq).div_const _)).contDiffAt
    core := fun hy => (continuous_len.continuousAt.eventually
      (gt_mem_nhds (hy.trans_lt hs))).mono fun _ hz => Real.smoothTransition.one_of_one_le
        ((one_le_div d).mpr (sub_le_sub_left (pow_le_pow_left₀ (len_nonneg _) hz.le _) _))
    edge := fun hy => (continuous_len.continuousAt.eventually
      (lt_mem_nhds (ht.trans_le hy))).mono fun _ hz => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ ht'.le hz.le _)) d.le)
  }⟩

namespace Taper
variable (c : Taper r R)

include c in
theorem small : Radius r := c.big.lt c.sep

theorem smooth : ContDiff ℝ k c.χ := contDiff_iff_contDiffAt.mpr c.cAt

theorem support : Function.support c.χ ⊆ ball R :=
  fun _ hy => not_lt.mp fun h => hy (c.edge h.le).self_of_nhds

theorem compact : HasCompactSupport c.χ :=
  .of_support_subset_isCompact (ball_compact R) c.support

end Taper

omit [NormedSpace ℝ E] in
theorem roll_eq_local (h : Radius R) {u : X 3 → E} (hu : Function.support u ⊆ ball R)
    {y} (hy : y ∈ cube 3) : roll u =ᶠ[𝓝 y] u := by
  rcases le_or_gt (len y) R with he | he
  · have hlt := (norm_le_len y).trans_lt (he.trans_lt h.2)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hlt)] with z hz
    exact roll_eqOn_cube (hu.trans h.cube) (mem_cube_of_lt hz)
  · have off : y ∉ islands R := fun e => he.not_ge ((h.mem_islands hy).mp e)
    filter_upwards [(islands_closed R).isOpen_compl.eventually_mem off] with z hz
    exact Eq.trans (by_contra fun ne => hz (orbit_mono hu (support_roll _ ne)))
      (by_contra fun ne => hz (subset_orbit _ (hu (Ne.symm ne))))

namespace Taper
variable (c : Taper r R)

/-- Taper in physical space. -/
def mask (x : X 4) := c.χ x.tail

/-- Rolled variant. -/
def gain (x : X 4) := roll c.χ x.tail

/-- Map into `tube R`, with time unchanged, by the torus version of `χ(y) • y`
(spatial coordinate y). Identity up to radius r. -/
def move (x : X 4) :=
  X.cons (x 0) (roll (fun y => c.χ y • y) x.tail)

theorem mask_cAt : CAt k c.mask x :=
  (c.smooth.comp X.contDiff_tail).contDiffAt

theorem mask_one (hx : rad x ≤ r) : ∀ᶠ y in 𝓝 x, c.mask y = 1 :=
  X.continuous_tail.continuousAt.eventually (c.core hx)

theorem mask_zero (hx : R ≤ rad x) : ∀ᶠ y in 𝓝 x, c.mask y = 0 :=
  X.continuous_tail.continuousAt.eventually (c.edge hx)

theorem gain_cAt : CAt k c.gain x :=
  ((contDiff_roll c.compact c.smooth).comp X.contDiff_tail).contDiffAt

theorem gain_eq (hx : x.tail ∈ cube 3) : c.gain =ᶠ[𝓝 x] c.mask :=
  X.continuous_tail.continuousAt.eventually (roll_eq_local c.big c.support hx)

theorem gain_one (hx : rad x ≤ r) : ∀ᶠ y in 𝓝 x, c.gain y = 1 :=
  (c.gain_eq (c.small.cube hx)).trans (c.mask_one hx)

theorem gain_zero (hx : x.tail ∈ cube 3) (hr : R ≤ rad x) : ∀ᶠ y in 𝓝 x, c.gain y = 0 :=
  (c.gain_eq hx).trans (c.mask_zero hr)

@[simp] theorem gain_hop (x m) : c.gain (hop x m) = c.gain x := by
  rw [gain, hop_tail]; exact per_roll _ _ _

@[simp] theorem gain_time (x t) : c.gain (x + X.cons t 0) = c.gain x := by simp [gain]

@[simp] theorem move_time (x) : c.move x 0 = x 0 := by simp [move]

@[simp] theorem move_hop (x m) : c.move (hop x m) = c.move x := by
  rw [move, hop_time, hop_tail, per_roll]; rfl

@[simp] theorem move_shift (x t) : c.move (x + X.cons t 0) = c.move x + X.cons t 0 :=
  X.ext_tail (by simp) (by simp [move])

private theorem move_support :
    Function.support (fun y => c.χ y • y) ⊆ ball R :=
  fun _ hy => c.support (fun he => hy (by simp [he]))

theorem move_cAt : CAt k c.move x := by
  have f : ContDiff ℝ k (roll (fun y => c.χ y • y)) :=
    contDiff_roll (.of_support_subset_isCompact (ball_compact R) c.move_support)
      (c.smooth.smul contDiff_id)
  exact ((contDiff_apply ℝ ℝ 0).xcons (f.comp X.contDiff_tail)).contDiffAt

private theorem move_formula (hx : x.tail ∈ cube 3) :
    ∀ᶠ y in 𝓝 x, (c.move y).tail = c.mask y • y.tail := by
  filter_upwards [X.continuous_tail.continuousAt.eventually
    (roll_eq_local c.big c.move_support hx)] with y hy
  rw [move, X.tail_cons]; exact hy

theorem move_id (hx : rad x ≤ r) : c.move =ᶠ[𝓝 x] (fun y => y) := by
  filter_upwards [c.move_formula (c.small.cube hx), c.mask_one hx] with y hy he
  exact X.ext_tail (c.move_time y) (by rw [hy, he, one_smul])

theorem moved (x) : c.move x ∈ tube R := by
  obtain ⟨m, hm⟩ := hop_cube x
  rw [← c.move_hop x m]
  let y := hop x m
  change len (c.move y).tail ≤ R
  rw [(c.move_formula hm).self_of_nhds]
  rcases le_total R (rad y) with h | h
  · rw [(c.mask_zero h).self_of_nhds, zero_smul, len_zero]
    exact c.big.1.le
  · obtain ⟨hp, h1⟩ : c.mask y ∈ Icc 0 1 := c.range _
    rw [len_smul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (len_nonneg _) h1).trans h

theorem move_in (hx : x ∈ strip a b) : c.move x ∈ cyl (ball R) a b :=
  ⟨c.move_time x ▸ hx, c.moved x⟩

end Taper

/-! ## Unrolling supported fields -/

/-- Vanish off islands at times in I. -/
def Keeps (r : ℝ) (I : Set ℝ) (u : X 4 → E) : Prop :=
  ∀ x ∈ slab I, x.tail ∉ islands r → u x = 0

def DataKeeps (r : ℝ) (d : YData E) : Prop :=
  ∀ y ∉ islands r, d.1 y = 0 ∧ d.2 y = 0

theorem Keeps.jets_zero (h : Keeps r (Icc a b) u) (hab : a < b)
    (hx : x ∈ strip a b) (hu : CAt k u x) (he : x.tail ∉ islands r) :
    JEq x k u (fun _ => 0) := by
  apply jets_strip hab hx hu (CAt.const _)
  filter_upwards [eventually_mem_nhdsWithin, (off_islands_nhds he).filter_mono nhdsWithin_le_nhds]
    with y hy he
  exact h y hy he

theorem Keeps.data (h : Keeps r (Icc a b) u) (hab : a < b)
    (hu : COn 1 u (strip a b)) {t} (ht : t ∈ Icc a b) : DataKeeps r (ydata u t) := by
  intro y hy
  have hx : X.cons t y ∈ strip a b := ht
  have e := h.jets_zero hab hx (hu _ hx) (by simpa)
  refine ⟨e.value, ?_⟩
  change pd 0 u _ = _
  simpa only [pds_cons, pds_nil, pd_const] using e.jets [0] le_rfl

namespace Taper
variable (c : Taper r R)

/-- Cut to center copy by fixed taper (also outside the time slab of interest). -/
def cut (u : X 4 → E) (x : X 4) := c.mask x • u x

theorem cut_zero (u : X 4 → E) (hx : R ≤ rad x) :
    c.cut u =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [c.mask_zero hx] with y hy
  simp only [cut, hy, zero_smul]

theorem cut_inner (u : X 4 → E) (hx : rad x ≤ r) : c.cut u =ᶠ[𝓝 x] u := by
  filter_upwards [c.mask_one hx] with y hy
  simp only [cut, hy, one_smul]

theorem cut_reg {D} (hu : COn k u D) : COn k (c.cut u) D :=
  fun x hx => c.mask_cAt.smul (hu x hx)

theorem cut_eq (h : Keeps r I u) (hx : x ∈ slab I) (hy : x.tail ∈ cube 3) :
    c.cut u x = u x := by
  rcases le_or_gt (rad x) r with hi | hi
  · exact (c.cut_inner u hi).eq_of_nhds
  · rw [cut, h x hx (c.small.off_islands hy hi), smul_zero]

theorem cut_out (h : Keeps r I u) (hx : x ∈ slab I) (hi : r < rad x) : c.cut u x = 0 := by
  rcases le_total R (rad x) with hr | hr
  · exact (c.cut_zero u hr).eq_of_nhds
  · have hy := c.big.cube hr
    rw [c.cut_eq h hx hy]
    exact h x hx (c.small.off_islands hy hi)

theorem cut_out_jets (h : Keeps r (Icc a b) u) (hab : a < b) (hu : COn k u (strip a b))
    (hx : x ∈ strip a b) (hi : r < rad x) :
    JEq x k (c.cut u) (fun _ => 0) := by
  apply jets_strip hab hx (c.cut_reg hu x hx) (CAt.const _)
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hi))] with y hy he
  exact c.cut_out h hy he

theorem cut_jets (h : Keeps r (Icc a b) u) (hab : a < b) (hu : COn k u (strip a b))
    (hx : x ∈ strip a b) (hy : x.tail ∈ cube 3) :
    JEq x k (c.cut u) u := by
  rcases le_or_gt (rad x) r with hi | hi
  · exact (JEq.of_eq (hu x hx) (c.cut_inner _ hi).symm).symm
  · exact (c.cut_out_jets h hab hu hx hi).trans
      (h.jets_zero hab hx (hu x hx) (c.small.off_islands hy hi)).symm

theorem cut_congr {D} (he : EqOn u v D) : EqOn (c.cut u) (c.cut v) D :=
  fun _ hx => congrArg _ (he hx)

theorem cut_norm (u : X 4 → E) (x) : ‖c.cut u x‖ ≤ ‖u x‖ := by
  obtain ⟨hp, h1⟩ : c.mask x ∈ Icc 0 1 := c.range _
  rw [cut, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

def cutData (d : YData E) : YData E :=
  (fun y => c.χ y • d.1 y, fun y => c.χ y • d.2 y)

theorem cutData_zero : c.cutData (0 : YData E) = 0 := by
  apply Prod.ext <;> funext y <;> simp [cutData]

theorem cut_data (hu : COn 1 u (slab I)) {t} (ht : t ∈ I) :
    ydata (c.cut u) t = c.cutData (ydata u t) := by
  apply Prod.ext <;> funext y
  · change c.cut _ _ = _
    rw [cut, mask, X.tail_cons]
    rfl
  · have hx : X.cons t y ∈ slab I := ht
    have d := hasDerivAt_slice (c.cut_reg hu _ hx).diff1
    apply d.unique
    simp only [slice, cut, mask, X.tail_cons]
    exact (hasDerivAt_slice (hu _ hx).diff1).const_smul _

theorem cut_bound {B t} (h : Keeps r I u) (ht : t ∈ I) (hp : Per (slice u t))
    (hb : ∀ y, ‖slice (c.cut u) t y‖ ≤ B) : ∀ y, ‖slice u t y‖ ≤ B := by
  refine (hp.comp (fun z => ‖z‖ ≤ B)).of_cube fun y hy => ?_
  have hx : X.cons t y ∈ slab I := ht
  rw [slice, ← c.cut_eq h hx (by simpa)]
  exact hb y

end Taper

/-! ## Strict rim and its collar -/

variable {bc : Boundary} {G : Ten ℝ} {g : TenF}

def barrierFun (bc : Boundary) : X 4 → ℝ := if bc = .out then rad else -rad

def Strict (bc : Boundary) (x : X 4) (G : Ten ℝ) : Prop :=
  ClockAt (unpack G) (barrierFun bc) x

namespace Strict

theorem near (h : Strict bc x G) :
    ∀ᶠ p : X 4 × Ten ℝ in 𝓝 (x, G), Strict bc p.1 p.2 := by
  have hu : Continuous (unpack (R := ℝ)) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  have hp : ContinuousAt (fun y i => pd i (barrierFun bc) y) x :=
    continuousAt_pi.mpr fun i => (h.1.pd (l := 0) i le_rfl).continuousAt
  have hc : ContinuousAt (fun p => (unpack p.2, (dtCov : X 4), fun i => pd i (barrierFun bc) p.1))
      (x, G) :=
    (hu.comp continuous_snd).continuousAt.prodMk
      (continuousAt_const.prodMk (hp.comp_of_eq (x := (x, G)) continuousAt_fst rfl))
  filter_upwards [continuousAt_fst.eventually (h.1.ev (by decide)), hc.eventually h.2.eventually]
    with p a b
  exact ⟨a, b⟩

theorem test (h : Strict bc x G) (ht : Temporal (unpack G)) {v}
    (hv : Timelike (wp G).metric dtCov v) :
    0 < fderiv ℝ (barrierFun bc) x v := by
  have tv := ht.wpOf_timelike.mp hv
  have d := ht.isTime_iff.mp h.2 v tv.future tv.ne
  rw [dotProduct_comm] at d
  rw [fderiv_eq_sum]
  exact d

theorem shift (h : Strict bc x G) (t) : Strict bc (x + X.cons t 0) G := by
  have hp (t) : Function.Periodic (barrierFun bc) (X.cons t 0) := by
    intro y
    unfold barrierFun
    split <;> simp [rad_shift]
  constructor
  · rw [← funext (hp (-t))]
    apply cAt_translate
    rw [add_assoc, ← X.cons_add, add_neg_cancel, add_zero, X.cons_zero_zero, add_zero]
    exact h.1
  · simp only [(hp _).pd _ x]
    exact h.2

end Strict

theorem Rim.collar (h : Rim bc R g) (hL : 0 < L) (hp : Periodic g L)
    (hc : COn k g (tube R)) :
    ∀ᶠ r in 𝓝 R, ∀ x ∈ tube R, r ≤ rad x → Strict bc x (g x) := by
  have localStrict x (hx : x ∈ box R 0 L) (hr : rad x = R) :
      ∀ᶠ y in 𝓝 x, Strict bc y (g y) :=
    (continuousAt_id.prodMk (hc _ hx.2).continuousAt).eventually (Strict.near (h _ hr))
  filter_upwards [E5.collar localStrict] with r hr x hx he
  obtain ⟨y, hy, m, rfl⟩ := fold_box 0 hL hx
  rw [hp.int_mul]
  rw [rad_shift] at he
  exact (hr y hy he).shift _

variable {p : X 4 → WP}

/-- Strict sign when testing on future **timelike** vectors. -/
def Flux (bc : Boundary) (r : ℝ) (I : Set ℝ) (p : X 4 → WP) : Prop :=
  ∀ x ∈ slab I, rad x = r → ∀ v, Timelike (p x).metric dtCov v →
    0 < fderiv ℝ (barrierFun bc) x v

theorem Flux.of_strict (h : ∀ x ∈ slab I, rad x = r →
    ∃ G, p x = wp G ∧ Temporal (unpack G) ∧ Strict bc x G) :
    Flux bc r I p := by
  intro x hx he v
  obtain ⟨G, hp, ht, hs⟩ := h x hx he
  rw [hp]
  exact fun hv => hs.test ht hv

theorem Flux.outflow (h : Flux bc r (Icc a b) p) (hr : Radius r) (hp : SPer (Icc a b) p) :
    Outflow p (Icc a b) (fun _ => bc.side (ball r)) := by
  refine Boundary.Barrier.outflow (p := p) ?_ hr.domain (fun _ _ => rfl) hp
  obtain ⟨s, rfl⟩ : ∃ s : Side, bc = s.boundary :=
    match bc with
    | .out => ⟨.inner, rfl⟩
    | .supp => ⟨.outer, rfl⟩
  refine ball_barrier hr.1 (fun x hx he v hv => ?_)
  have d := h x hx he v hv
  cases s <;> simpa [Side.boundary, Side.sign, barrierFun, fderiv_neg] using d

/-! ## Exterior propagation -/

theorem Radius.cell_out (h : Radius r) :
    cell (Boundary.supp.side (ball r)) = (islands r)ᶜ := by
  rw [Boundary.side, cell_outside, cell,
    closure_orbit ((ball_compact r).isBounded.subset interior_subset),
    h.domain.lip.closure_interior, (ball_compact r).isClosed.closure_eq]

section
variable {ι : Type} [Fintype ι]

/-- The zero solution is admissible on the exterior with outflow from it,
for an equation on the spatial torus. -/
structure Fence (r : ℝ) (I : Set ℝ) (Q : QEq ι) : Prop where
  radius : Radius r
  per : SPer I (fun x => Q.wp (x, 0))
  wp : ∀ x ∈ slab I, CAt 1 Q.wp (x, 0)
  good : ∀ x ∈ slab I, (Q.wp (x, 0)).Good
  low : ∀ x ∈ slab I, CAt 1 Q.low (x, 0)
  flux : Flux .supp r I (fun x => Q.wp (x, 0))
  zero : ∀ x ∈ slab I, x.tail ∉ islands r → Q.low (x, 0) = 0

/-- If data are supported, solutions are supported. Use flux for the zero solution. -/
theorem Fence.propagate {Q : QEq ι} (h : Fence r (Icc a b) Q) (hab : a ≤ b)
    {w : X 4 → ι → ℝ} (hw : COn 2 w (strip a b))
    (he : ∀ x ∈ strip a b, pds [0, 0] w x = Q.acc w x)
    (hi : DataKeeps r (ydata w a)) :
    Keeps r (Icc a b) w := by
  let D := fun _ : ℝ => Boundary.supp.side (ball r)
  let p := fun x => Q.wp (x, 0)
  let S := strip a b ∩ Wave.tube D
  have hp : Energy.Regular p (strip a b) :=
    ⟨fun x hx => (h.wp x hx).comp x (contDiffAt_id.prodMk contDiffAt_const), h.good⟩
  have hs : closure S ⊆ strip a b :=
    closure_minimal inter_subset_left (strip_closed a b)
  have hd {y} : y ∈ cell (D a) ↔ y ∉ islands r := by
    unfold D
    rw [h.radius.cell_out]
    rfl
  have zl : EqOn (fun y => Q.low (y, 0)) (fun _ => 0) (closure S) := by
    refine EqOn.of_subset_closure (fun y hy => h.zero y hy.1 (hd.mp hy.2)) ?_
      continuousOn_const subset_closure subset_rfl
    exact fun x hx => ((h.low _ (hs hx)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt
  -- Quiet difference on the exterior closure.
  have zp : pd 0 (0 : X 4 → ι → ℝ) = 0 := funext fun _ => pd_const _ _
  have q : Energy.Quiet p (0-w) (pd 0 (0-w)) (closure S) := by
    refine Energy.quiet_sub (Q := Q) (u := 0)
      (fun _ _ => CAt.const _) (fun _ hx => hw _ (hs hx))
      (fun _ hx => h.wp _ (hs hx)) (fun _ hx => h.good _ (hs hx)) ?_ ?_
    · intro x hx
      rw [zp, Wave.jet_zero]
      exact h.low _ (hs hx)
    · intro x hx
      rw [he _ (hs hx), sub_self, sub_eq_zero, QSym.acc, zp, QSym.vel,
        WP.vel_zero, Wave.jet_zero, zero_add]
      exact (pds_zero _).trans (zl hx).symm
  -- Zero initial data outside the islands, so zero difference throughout by outflow.
  have zi y (hy : y ∈ cell (D a)) :
      (0-w) (X.cons a y) = 0 ∧ pd 0 (0-w) (X.cons a y) = 0 := by
    obtain ⟨h1, h2⟩ : w (X.cons a y) = 0 ∧ pd 0 w (X.cons a y) = 0 := hi y (hd.mp hy)
    rw [zero_sub]
    exact ⟨by simp [h1], (pd_neg 0).trans (by rw [h2, neg_zero])⟩
  have z := Energy.zero_outflow hab (h.flux.outflow h.radius h.per) hp
    (h.per.bound hp.smooth.continuousOn) q zi
  intro x hx hy
  have hx' : x ∈ closure S := subset_closure ⟨hx, hd.mpr hy⟩
  exact (sub_eq_zero.mp (congrFun (z hx') none)).symm

end

/-! ## Classical compactness -/

section
variable {D D' : Set (X 4)} {l : ℕ∞} {C C' : ℝ}

theorem jbd_mono (h : JetsBd k u D C) (hs : D' ⊆ D) (hl : l ≤ k) (hc : C ≤ C') :
    JetsBd l u D' C' :=
  ((h.subset hs).lower hl).mono hc

theorem jbd_congr (hab : a < b) (hu : JetsBd k u (strip a b) C)
    (hv : COn k v (strip a b)) (he : EqOn v u (strip a b)) : JetsBd k v (strip a b) C :=
  ⟨hv, fun d hd x hx => by
    rw [(jets_strip_all hab hv hu.smooth he hx).jets d hd]
    exact hu.bound d hd x hx⟩

theorem Taper.cut_jbd (c : Taper r R) (hab : a < b) (hu : JetsBd k u (strip a b) C)
    (hs : Keeps r (Icc a b) u) : JetsBd k (c.cut u) (strip a b) C := by
  refine ⟨c.cut_reg hu.smooth, fun d hd x hx => ?_⟩
  have h := hu.bound d hd x hx
  rcases le_or_gt (rad x) r with hi | hi
  · rwa [pds_congr d (c.cut_inner u hi)]
  · rw [(c.cut_out_jets hs hab hu.smooth hx hi).jets d hd, pds_zero, norm_zero]
    exact (norm_nonneg _).trans h

theorem jbd_shift (s) (h : JetsBd k u D C) (hs : MapsTo (· + X.cons s 0) D' D) :
    JetsBd k (shift s u) D' C :=
  ⟨fun x hx => cAt_translate (h.smooth _ (hs hx)),
    fun d hd x hx => by rw [pds_shift]; exact h.bound d hd _ (hs hx)⟩

end

section
variable {D : ℋ (Set (X 4))} {C S : ℋ ℝ} {w : ℋ (X 4 → E)}

theorem jbd_sym (h : Ev (JetsBd k w D C)) {z : ℋ (X 4)} (hz : Ev (z ∈ D)) (hc : ordinary.Dom C S) :
    ordinary.Sym k w z (fun _ => 1) S where
  uc := .of_ev (by evt [h, hz]; exact h.smooth _ hz)
  bound d hd _ := by
    have hone : (d.map (fun _ => (1 : ℝ))).prod = 1 := List.prod_eq_one (by simp)
    simp only [hone, mul_one]
    exact Gauge.Dom.trans (.of_le (by
      evt [h, hz]
      exact (h.bound d hd _ hz).trans (le_abs_self _))) hc

/-- Classical compactness for expanding domains: if they contain every bounded
hyperpoint and we have uniform jet bounds, we have classical convergence, losing one order. -/
theorem extract [ProperSpace E] {M : ℝ} (h : Ev (JetsBd (k+1) w D M))
    (hD : ∀ (z : ℋ (X 4)) y, Cv z y → Ev (z ∈ D)) :
    ∃ u, JetsCv k univ w u := by
  obtain ⟨u, hu⟩ := exists_cvJet isOpen_univ
    (fun y _ z cv => jbd_sym h (hD z y cv) (.const _))
  exact ⟨u, fun z _ y hy => hu y hy z⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
