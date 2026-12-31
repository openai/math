module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Exact local diamond geometry

* Affine compatibility of physical and zoom charts and shoots.
* Reduce zoom geometry to a one-node `Fleet`.
* `Lens`: working hypotheses for a packet.
* Inlet agreement on the diamond; lane geometry near the zoomed node.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Stab.Port Stab.Laser Stab.Laser.Ray Stab.Laser.Ray.Local Ultra Stab.Laser.Polar.Reef EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {W : Way} {i : UnitID}

/-- One packet, with just the frame hypotheses. -/
structure Origin (W : Way) (i : UnitID) : Prop extends W.Foot where
  present : W.has i

/-! ## Cholesky change of basis -/

section
variable {n : ℕ}

private def Upper (A : Mat n n) : Prop :=
  A.BlockTriangular id ∧ ∀ j, 0 < A j j

private lemma Upper.mul {A B : Mat n n} (a : Upper A) (b : Upper B) :
    Upper (A * B) := by
  refine ⟨a.1.mul b.1, fun j => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact mul_pos (a.2 j) (b.2 j)
  intro k _ ne
  rcases ne.lt_or_gt with h | h
  · rw [a.1 h, zero_mul]
  · rw [b.1 h, mul_zero]

private lemma Upper.unique {A B : Mat n n} (a : Upper A) (b : Upper B)
    (h : Aᵀ * A = Bᵀ * B) : A = B := by
  apply Matrix.ext
  intro i
  induction i using WellFoundedLT.induction with | ind i ih =>
  have hm (j : Fin n) : A i i * A i j = B i i * B i j := by
    have e := congrArg (fun C : Mat n n => C i j) h
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
    refine add_right_cancel (e.trans (congrArg ((B i i * B i j) + ·) ?_))
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases (Finset.mem_erase.mp hk).1.lt_or_gt with h | h
    · rw [ih k h i, ih k h j]
    · rw [a.1 h, b.1 h, zero_mul, zero_mul]
  have he : A i i = B i i := (sq_eq_sq₀ (a.2 i).le (b.2 i).le).mp (by rw [sq, sq, hm])
  intro j
  apply mul_left_cancel₀ (a.2 i).ne'
  rw [hm, he]

private lemma upper_chol {g : Mat n n} (hg : g.PosDef) : Upper (cholesky g) :=
  ⟨fun {_ _} => cholesky_upper _ _ _, cholesky_diag_pos hg⟩

private lemma chol_change {g h e : Mat n n} (hg : g.PosDef) (hh : h.PosDef) (he : e.PosDef)
    (eq : h = pull g (cholesky e)⁻¹) :
    (cholesky e)⁻¹ * (cholesky h)⁻¹ = (cholesky g)⁻¹ := by
  rw [← Matrix.mul_inv_rev]
  refine congrArg Inv.inv (((upper_chol hh).mul (upper_chol he)).unique (upper_chol hg) ?_)
  rw [cholesky_spec hg, Matrix.transpose_mul, mul_assoc, ← mul_assoc (cholesky h)ᵀ,
    cholesky_spec hh]
  rw [← mul_assoc, ← pull, eq, ← pull_mul,
    Matrix.nonsing_inv_mul _ (isUnit_det_cholesky he), pull_one]

end

local notation "B" => W.basis i
local notation "S" => Node.base (W.met i.origin (W.event i))
local notation "M" => W.zoomModel i

lemma basis_time (W : Way) (i : UnitID) (v : V 4) :
    (W.basis i *ᵥ v) 0 = W.basis i 0 0 * v 0 := by
  simp [basis, basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma basis_space (v : V 3) :
    B *ᵥ tx 0 v = tx 0 (S *ᵥ v) := by
  ext j
  cases j using Fin.cases with
  | zero => rw [basis_time, tx_zero, tx_zero, mul_zero]
  | succ j =>
    simp [basis, basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-! ## Geometry of the rescaled tile -/

namespace Origin

variable (G : Origin W i) {X : V 4}
include G

lemma unit : IsUnit (B).det := (G.basis_det G.present).isUnit

lemma normalized : W.zoomG i 0 = eta 4 := by
  rw [W.zoomG_in i (by norm_num), W.blow_zero, G.basis_ortho G.present]

lemma blow_near (h : ‖X‖ < 1) : rad (sp (W.blow i X)) < 0.10 :=
  G.centered _ G.present _ ((G.blow_mem_tile_iff G.present _).mpr h.le)

lemma blow_sliced (h : ‖X‖ < 1) : Sliced (W.met i.origin (W.blow i X)) :=
  G.sliced _ ((G.blow_near h).le.trans (by norm_num))

lemma event_sliced : Sliced (W.met i.origin (W.event i)) := by
  rw [← W.blow_zero]
  exact G.blow_sliced (by norm_num)

lemma space_unit : IsUnit (S).det :=
  (mat_inv_det_ne (det_cholesky_pos G.event_sliced.sliceMetric_posDef).ne').isUnit

lemma zoom_sliced (h : ‖X‖ < 1) : Sliced (W.zoomG i X) := by
  rw [W.zoomG_in i h.le]
  exact (G.blow_sliced h).pull_of_zero G.unit.ne_zero (fun v hv => by rw [basis_time, hv, mul_zero])

lemma zoom_cd (h : ‖X‖ < 1) : ContDiffAt ℝ ∞ (W.zoomG i) X := by
  refine ((((G.met_cd i.origin).comp (W.cd_blow i)).contDiffAt).pull
    (contDiffAt_const (c := B))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with Y hY
  exact W.zoomG_in i hY.le

/-- Spatial orthonormalization is compatible with zoom: what matters
is the upper-triangular spatial frame on each slice. -/
lemma basis_base (h : ‖X‖ < 1) :
    S * Node.base (W.zoomG i X) = Node.base (W.met i.origin (W.blow i X)) := by
  refine chol_change (G.blow_sliced h).sliceMetric_posDef (G.zoom_sliced h).sliceMetric_posDef
    G.event_sliced.sliceMetric_posDef ?_
  refine bil_ext fun v w => ?_
  rw [bil_sliceMetric, W.zoomG_in i h.le, bil_pull, basis_space, basis_space,
    bil_pull, bil_sliceMetric]
  rfl

lemma normal (h : ‖X‖ < 1) :
    B *ᵥ sliceNormal (W.zoomG i X) = sliceNormal (W.met i.origin (W.blow i X)) := by
  let n := sliceNormal (W.zoomG i X)
  have pn : 0 < n 0 := (G.zoom_sliced h).sliceNormal_time.2
  have velocity (w) :
      bil (W.met i.origin (W.blow i X)) (B *ᵥ n) (B *ᵥ w) = bil (W.zoomG i X) n w := by
    rw [← bil_pull, ← W.zoomG_in i h.le]
  have u := (velocity n).trans (G.zoom_sliced h).sliceNormal_unit
  refine (G.blow_sliced h).sliceNormal_unique ⟨u.trans_lt (by norm_num), ?_⟩ u ?_
  · rw [basis_time]; exact mul_pos (G.basis_pos G.present) pn
  intro w
  obtain ⟨v, rfl⟩ : ∃ v, B *ᵥ v = w :=
    ⟨B⁻¹ *ᵥ w, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ G.unit, Matrix.one_mulVec]⟩
  rw [basis_time, velocity, (G.zoom_sliced h).bil_sliceNormal]
  rw [mul_eq_zero, or_iff_right (G.basis_pos G.present).ne']
  intro hv
  rw [hv, mul_zero]

lemma pole :
    (W.zoomNode i).pole (W.zoomG i) = (W.node i).pole (W.met i.origin) := by
  rw [Node.pole, show (W.zoomNode i).event = 0 from rfl, G.normalized,
    Node.base, sliceMetric_eta, cholesky_one, inv_one, Matrix.transpose_one, Matrix.one_mulVec]
  rfl

lemma reference :
    (W.zoomNode i).reference (W.zoomG i) = (W.node i).reference (W.met i.origin) := by
  rw [Node.reference, G.pole]
  rfl

lemma rot :
    (W.zoomNode i).rot (W.zoomG i) = (W.node i).rot (W.met i.origin) := by
  unfold Node.rot
  rw [G.pole, G.reference]

lemma valid : (W.zoomNode i).Valid (W.zoomG i) where
  p_ne := by
    have inj : Function.Injective (Sᵀ).mulVec :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact G.space_unit))
    intro e
    exact (G.node_good G.present).p_ne (inj (e.trans (Matrix.mulVec_zero _).symm))
  reference_ne := by rw [G.reference]; exact (G.node_good G.present).reference_ne

lemma model_valid : (M).Valid := by
  refine ⟨⟨G.valid, ?_⟩, ?_⟩
  · change ∀ᶠ z in 𝓝 (0 : V 4), _
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0 : V 4)‖ < 1 by norm_num))]
      with z hz using ⟨G.zoom_cd hz, G.zoom_sliced hz⟩
  · show rad (sp (0 : V 4)) < 1
    simp

end Origin

/-! ## Comparing chart origins -/

lemma top_two : maxT ≤ 2 := by norm_num [maxT, L]

lemma top_pos : 0 < maxT := by norm_num [maxT, L]

lemma tiny : 4 * tw < maxT := by norm_num [maxT, tw, L]

namespace Origin

variable (G : Origin W i) {s : ℝ}
include G

lemma zoom_center_bound (hs : |s| ≤ maxT) :
    ‖W.zoom i (W.center i (W.ζ i * s))‖ < 1 := by
  have hn : ‖tx s (0 : V 3)‖ ≤ maxT := by simpa [norm_tx]
  rw [← W.chart_center]
  refine (G.chart_bound G.present (hn.trans (by norm_num [maxT, L]))).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans_lt (by norm_num [maxT, L])

lemma center (hs : |s| ≤ maxT) :
    (M).center s = W.zoom i (W.center i (W.ζ i * s)) := by
  let P := Node.drift (W.zoomG i)
  let γ (t : ℝ) := W.zoom i (W.center i (W.ζ i * t))
  have hp : P.Good := odeC_good _
  suffices hh : P.Sol γ (Icc (-maxT) maxT) by
    change P.flow 0 0 s = γ s
    simpa only [show γ 0 = 0 by simp [γ]] using
      hp.eq_of_sol isPreconnected_Icc hh (s := 0)
        ⟨neg_nonpos.mpr top_pos.le, top_pos.le⟩
        (abs_le.mp hs)
  intro t ht
  have hb : ‖γ t‖ < 1 := G.zoom_center_bound (abs_le.mpr ht)
  constructor
  · exact (((G.zoom_cd hb).sliceNormal (G.zoom_sliced hb)).comp
      (f := Prod.snd) (t, γ t) contDiffAt_snd).of_le (show (1 : ℕ∞ω) ≤ ∞ from by decide)
  have ht' : |t| ≤ maxT := abs_le.mpr ht
  have hv := (G.axis G.present (ht'.trans top_two)).center_velocity
  have hv' : HasDerivAt (fun u => W.center i (W.ζ i * u))
      (W.ζ i • (B *ᵥ sliceNormal (W.zoomG i (γ t)))) t := by
    rw [G.normal hb, G.blow_zoom G.present]
    refine hv.scomp (h := fun u => W.ζ i * u) t ?_
    simpa only [mul_one] using ((hasDerivAt_id' _).const_mul (W.ζ i))
  have hh := (((W.cd_zoom i).differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t hv'
  rw [← jacmat_mulVec, W.jacmat_zoom, Matrix.smul_mulVec, Matrix.mulVec_smul,
    inv_smul_smul₀ (G.ζ_pos G.present).ne', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ G.unit,
    Matrix.one_mulVec] at hh
  exact hh.hasDerivWithinAt

lemma clock (hs : |s| ≤ maxT) :
    (M).clock s = W.zoomTime i (W.stamp i s) := by
  change (M).center s 0 = _
  rw [G.center hs, G.zoom_time G.present]
  rfl

lemma mat (hs : |s| ≤ maxT) :
    S * (W.zoomNode i).mat (W.zoomG i) s =
      (W.node i).mat (W.met i.origin) (W.ζ i * s) := by
  rw [Node.mat, G.rot, ← mul_assoc]
  have hc : (W.zoomNode i).center (W.zoomG i) s = _ := G.center hs
  rw [hc, G.basis_base (G.zoom_center_bound hs), G.blow_zoom G.present]
  rfl

/-- Chart agreement is literal across a time slab. -/
lemma chart {z : V 4} (hs : |z 0| ≤ maxT) :
    (M).chart z = W.zoom i (W.chart i z) := by
  suffices e : W.blow i ((M).chart z) = W.chart i z by rw [← e, G.zoom_blow G.present]
  let A := (W.zoomNode i).mat (W.zoomG i) (z 0)
  rw [show (M).chart z = (M).center (z 0) + tx 0 (A *ᵥ sp z) from rfl,
    G.center hs, blow, Matrix.mulVec_add, smul_add, ← add_assoc, ← Way.blow,
    G.blow_zoom G.present, basis_space, Matrix.mulVec_mulVec,
    show S * A = _ from G.mat hs, ← tx_smul, mul_zero, ← Matrix.mulVec_smul,
    Way.chart, Node.place, sp_smul]
  rfl

lemma momentum (hs : |s| ≤ maxT) (v) :
    Sᵀ *ᵥ (W.node i).momentum (W.met i.origin) (W.ζ i * s) v =
      (W.zoomNode i).momentum (W.zoomG i) s v := by
  rw [Node.momentum, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    ← G.mat hs, Matrix.mul_inv_rev, mul_assoc, Matrix.nonsing_inv_mul _ G.space_unit, mul_one]
  rfl

lemma clock_bound (hs : |s| ≤ maxT) : |(M).clock s| < 0.1 := by
  rw [G.clock hs]
  let y := W.zoomTime i (W.stamp i s)
  have h : |y - s| ≤ _ := G.stamp_err G.present (hs.trans top_two)
  have n : maxT = 0.016 := by norm_num [maxT, L]
  show |y| < _
  linarith only [hs, h, n, abs_sub_abs_le_abs_sub y s]

end Origin

/-! ## One-node fleet

We also specify the small quantitative input we will use from the uniform
shoot estimates.
-/

structure Setup (W : Way) (i : UnitID) : Prop extends W.Optics, Origin W i where
  ready : (W.zoomModel i).Ready maxT
  scale {z : Pnt} : |z.t| < maxT → |Model.arrival z| < maxT → rad z.u = 1 →
    |(W.zoomModel i).ρ z - 1| ≤ 0.0001

/-- Single zoom node inserted into a fleet. Echo step here is arbitrary
and plays no role. Use `tw` also as the angular spread here: this eclipses
the required aperture, which will let us invoke the fleet geometry.
-/
def frame (W : Way) (i : UnitID) : Frame 1 :=
  ⟨W.zoomG i, 1, 1, fun _ => W.zoomNode i, L, tw⟩

abbrev fleet (W : Way) (i : UnitID) := (frame W i).fleet

local notation "F" => fleet W i

variable {s : ℝ} {l : Label}

namespace Setup
variable (G : Setup W i)
include G

lemma fg : (frame W i).Good where
  L_pos := L_pos
  small := by show maxT < _; norm_num [maxT, L]
  P_pos := one_pos
  width_pos := tw_pos
  width := by show 4 * tw ≤ L / 100; norm_num [tw, L]
  valid _ := G.model_valid
  ready _ := G.ready
  separate {i' j' t u k l} ht hu he := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    change (M).clock t + (k : ℝ) * 1 = (M).clock u + (l : ℝ) * 1 at he
    have a := abs_lt.mp (G.clock_bound ht.le)
    have b := abs_lt.mp (G.clock_bound hu.le)
    have h : (-1 : ℝ) < k - l ∧ (k : ℝ) - l < 1 := by
      constructor <;> linarith only [he, a, b]
    have h' : -1 < k - l ∧ k - l < 1 := by exact_mod_cast h
    omega

lemma fleet_ok : (F).LocalOK := G.fg.ok

lemma short (hl : l ∈ W.labels i) : |(W.zoomLabel i l).1| < maxT :=
  (G.label_time G.present hl).trans tiny

lemma small (hl : l ∈ W.labels i) : W.zoomLabel i l ∈ (F).labels := by
  suffices h : (F).size (W.zoomLabel i l) ≤ W.size i l from h.trans_lt hl
  rw [Fleet.size, add_div, size, ← div_pow, div_pow (rad l.2)]
  refine add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _)
    (pow_pos (G.w_pos G.present) _) ?_)
  exact pow_le_pow_left₀ (G.w_pos G.present).le (G.w_small G.present).le _

lemma stamp_label (l : Label) : W.stamp i (W.zoomLabel i l).1 = W.clock i l.1 :=
  (G.clock_stamp G.present _).symm

lemma start_lt (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    W.start i.origin i l < W.stamp i s := by
  refine (G.reach_early G.present hl sleeve_top).trans ((G.zoomTime_mono G.present).lt_iff_lt.mp ?_)
  rw [G.zoom_blowTime G.present, ← G.clock hs.le]
  exact lt_trans (by norm_num) (abs_lt.mp (G.clock_bound hs.le)).1

lemma launch_time (hl : l ∈ W.labels i) :
    (M).clock (W.zoomLabel i l).1 = W.zoomTime i (W.clock i l.1) := by
  rw [G.clock (G.short hl).le, G.stamp_label]

open Stab.Laser.Ray.Local.Frame.Good (rawPt end_raw)
open Bichar

lemma aim (hl : l ∈ W.labels i) (s : ℝ) :
    (F).sky 0 (W.zoomLabel i l) = (M).aim (rawPt (W.zoomLabel i l) s) :=
  G.fg.sky_aim (G.small hl) _

lemma fleet_through (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    Through (W.zoomG i) (F).field ((M).clock (W.zoomLabel i l).1)
      ((F).sky 0 (W.zoomLabel i l)).phase ((M).clock s) := by
  have h : (M).Raw _ := G.fg.raw 0 (G.small hl) hs
  have ht := h.through
  rw [end_raw] at ht
  rw [G.aim hl s]
  exact ht.mono fun _ h => h.1

lemma fleet_shape (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    let q := W.zoomLabel i l
    ∃ z : V 4,
      z 0 = s ∧
      rad (sp z) ∈ Icc (0.9999 * |s - q.1|) (1.0001 * |s - q.1|) ∧
      (F).place 0 q ((M).clock s) = (M).chart z := by
  intro q
  let a := rawPt q s
  let p := (M).point a
  have e : Model.arrival a = s := end_raw
  have h : (M).Raw a := G.fg.raw 0 (G.small hl) hs
  have u : rad a.u = 1 := G.fg.unit (G.small hl)
  refine ⟨p.point, e, ?_, ?_⟩
  · have un : p.u ≠ 0 := rad_pos_iff.mp ((h.point_rad.trans u).symm ▸ one_pos)
    have hr := abs_le.mp (G.scale (z := a) (G.short hl) (by rw [e]; exact hs) u)
    rw [Pnt.point, sp_tx, rad_smul, rad_dir un, mul_one,
      show p.r = (s - q.1) * (M).ρ a from rfl,
      abs_mul, abs_of_pos h.pos, mul_comm |s - q.1|]
    constructor <;> apply mul_le_mul_of_nonneg_right _ (abs_nonneg _) <;> linarith only [hr]
  · rw [h.image u]
    rw [Model.X, Model.target, e, Fleet.place, Fleet.fly]
    have he' : (F).sky 0 q = (M).aim a := G.aim hl s
    rw [he']
    rfl

/-! ## Affine ray conjugacy -/

private def changeOfFrame (W : Way) (i : UnitID) : Change :=
  ⟨W.blow i, fun _ => (W.ζ i)⁻¹, 1⟩
local notation "C" => changeOfFrame W i

omit G in
private lemma jac (x) : (C).jac x = W.ζ i • B := W.jacmat_blow ..

private lemma change_at {X} (h : ‖X‖ < 1) :
    (C).At (W.zoomG i) (W.met i.origin) X where
  source := ⟨(G.zoom_cd h).of_le (by decide), by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)]
      with y hy using G.zoom_sliced hy⟩
  target := ⟨(G.met_cd _).contDiffAt.of_le (by decide), by
    have r : rad (sp ((C).f X)) < 0.14 := (G.blow_near h).trans (by norm_num)
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds r)]
      with y hy using G.sliced _ hy.le⟩
  cd := (W.cd_blow i).contDiffAt.of_le (by decide)
  cd_w := contDiffAt_const
  pos := inv_pos.mpr (G.ζ_pos G.present)
  sign := one_pow _
  eqn := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [W.zoomG_in i hy.le, Change.metric, Change.frame, jac,
      show (C).w y = (W.ζ i)⁻¹ from rfl, inv_smul_smul₀ (G.ζ_pos G.present).ne']
    rfl
  positive := by
    refine ⟨_, (G.zoom_sliced h).sliceNormal_time, ?_⟩
    rw [jac, Matrix.smul_mulVec, Pi.smul_apply, basis_time]
    exact mul_pos one_pos (mul_pos (G.ζ_pos G.present)
      (mul_pos (G.basis_pos G.present) (G.zoom_sliced h).sliceNormal_time.2))

omit G in
private lemma back (X p) :
    (C).back (W.met i.origin) X p = W.ζ i • (Sᵀ *ᵥ p) := by
  have space (v : V 4) : sp (Bᵀ *ᵥ v) = Sᵀ *ᵥ sp v := by
    ext j
    simp [basis, basisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sp]
  rw [Change.back, jac, Matrix.transpose_smul, Matrix.smul_mulVec, show (C).σ = 1 from rfl,
    one_smul, sp_smul, space, sp_wav]

private lemma unit_through (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    Through (W.zoomG i) {X | ‖X‖ < 1} ((M).clock (W.zoomLabel i l).1)
      ((F).sky 0 (W.zoomLabel i l)).phase ((M).clock s) := by
  have h := G.fleet_through hl hs
  refine ⟨h.lives, fun t ht => ?_⟩
  have r : rad (sp _) < 1 := h.mem t ht
  rw [sp_tx] at r
  rw [mem_ofPred, norm_tx, Real.norm_eq_abs]
  refine max_lt ?_ ((norm_le_rad _).trans_lt r)
  exact lt_trans (abs_lt.mpr ((convex_Ioo ..).ordConnected.uIcc_subset
    (abs_lt.mp (G.clock_bound (G.short hl).le))
    (abs_lt.mp (G.clock_bound hs.le)) ht)) (by norm_num)

variable [ChangeAPI]

private lemma phase_start (hl : l ∈ W.labels i) :
    (C).phase (W.zoomG i) ((M).clock (W.zoomLabel i l).1)
      ((F).sky 0 (W.zoomLabel i l)).phase = rescale (W.ζ i)⁻¹ (W.spot i l).phase := by
  let u := (W.zoomLabel i l).1
  let Y := (M).center u
  have y : Y = W.zoom i (W.center i l.1) := by
    rw [show Y = _ from G.center (G.short hl).le,
      show W.ζ i * (W.zoomLabel i l).1 = l.1 from mul_div_cancel₀ _ (G.ζ_pos G.present).ne']
  have n : ‖Y‖ < 1 := by
    unfold Y
    rw [G.center (G.short hl).le]
    exact G.zoom_center_bound (G.short hl).le
  rw [Change.phase,
    show tx ((M).clock (W.zoomLabel i l).1) ((F).sky 0 (W.zoomLabel i l)).phase.1 = Y from tx_sp _]
  apply Prod.ext
  · change sp (W.blow i Y) = _
    rw [y, G.blow_zoom G.present]
    rfl
  · let p := (W.ζ i)⁻¹ • (W.spot i l).2
    have b : (C).back (W.met i.origin) Y p = ((F).sky 0 (W.zoomLabel i l)).phase.2 := by
      rw [back]
      dsimp only [p]
      rw [Matrix.mulVec_smul, smul_inv_smul₀ (G.ζ_pos G.present).ne']
      have e := G.momentum (G.short hl).le (skyDir l.2)
      rw [show W.ζ i * (W.zoomLabel i l).1 = l.1 from mul_div_cancel₀ _ (G.ζ_pos G.present).ne'] at e
      exact e
    have h := (G.change_at n).push_back p
    rw [b] at h
    exact h

/-- Compatibility of shoots on the short segment, including the vertex. -/
lemma conj (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    (F).place 0 (W.zoomLabel i l) ((M).clock s) =
      W.zoom i (W.place i.origin i l (W.stamp i s)) := by
  let X := (F).place 0 (W.zoomLabel i l) ((M).clock s)
  suffices e : W.place i.origin i l (W.stamp i s) = W.blow i X by
    rw [e, G.zoom_blow G.present]
  have h := (G.unit_through hl hs).ray_map (fun _ h => G.change_at h)
  have te (t v) : (C).time (tx t v) = W.blowTime i t := W.blow_time _ _
  rw [G.phase_start hl, te, te] at h
  have e1 : W.blowTime i ((M).clock (W.zoomLabel i l).1) = (W.spot i l).t := by
    rw [G.launch_time hl, G.blow_zoomTime G.present]
    rfl
  have e2 : W.blowTime i ((M).clock s) = W.stamp i s := by
    rw [G.clock hs.le, G.blow_zoomTime G.present]
  rw [e1, e2, ray_rescale (inv_pos.mpr (G.ζ_pos G.present))] at h
  rw [← W.sky_place, G.home G.present hl (G.start_lt hl hs).le]
  have space :
      (ray (W.met i.origin) (W.spot i l).t (W.spot i l).phase (W.stamp i s)).1 =
        sp (W.blow i X) := congrArg Prod.fst h
  change tx _ (ray _ _ _ _).1 = _
  rw [space, ← show W.blow i X 0 = W.stamp i s from (W.blow_time i X).trans e2, tx_sp]

end Setup

/-- Working hypotheses for one packet, now including the conjugacy
of the ray charts in the short time slab. -/
structure Lens (W : Way) (i : UnitID) : Prop extends Setup W i where
  align {l : Label} {s : ℝ} : l ∈ W.labels i → |s| < maxT →
    (fleet W i).place 0 (W.zoomLabel i l) ((W.zoomModel i).clock s) =
      W.zoom i (W.place i.origin i l (W.stamp i s))

lemma Setup.lens [Bichar.ChangeAPI] (G : Setup W i) : Lens W i :=
  ⟨G, fun hl hs => G.conj hl hs⟩

/-! ## Diamond agreement -/

variable {T : ℝ} {x : V 4}

lemma Origin.diamond_bound (G : Origin W i) (h : x ∈ W.diamond i maxT) :
    ‖W.zoom i x‖ < 0.1 := by
  obtain ⟨z, hz, rfl⟩ := h
  have hb := dia_small hz
  exact (G.chart_bound G.present (hb.le.trans (by norm_num [maxT, L]))).trans_lt (by
    norm_num [maxT, L] at hb
    linarith only [hb])

lemma Origin.diamond_tile (G : Origin W i) (ht : T ≤ maxT) :
    W.diamond i T ⊆ W.tile i :=
  fun _ h => (G.diamond_bound (W.diamond_mono _ ht h)).le.trans (by norm_num)

lemma Origin.hole_tile (G : Origin W i) : W.hole i ⊆ W.tile i :=
  subset_trans (W.hole_diamond _) (G.diamond_tile eight_le)

namespace Lens

variable (G : Lens W i)
include G

lemma zoom_inj : Function.Injective (W.zoom i) :=
  Function.LeftInverse.injective (G.blow_zoom G.present)

lemma image_iff {u : Set (V 4)} (hu : ∀ z ∈ u, |z 0| ≤ maxT) :
    W.zoom i x ∈ (M).chart '' u ↔ x ∈ W.chart i '' u :=
  exists_congr fun z => and_congr_right fun hz => by rw [G.chart (hu z hz), G.zoom_inj.eq_iff]

lemma diamond_iff (ht : T ≤ maxT) :
    W.zoom i x ∈ (F).diamond 0 T ↔ x ∈ W.diamond i T :=
  G.image_iff fun _ hz => (dia_time hz).le.trans ht

lemma hole_iff :
    W.zoom i x ∈ (F).hole 0 ↔ x ∈ W.hole i :=
  G.image_iff fun _ hz => hz.1.trans (by show L ≤ maxT; norm_num [maxT, L])

lemma diamond_open (ht : T ≤ maxT) : IsOpen (W.diamond i T) := by
  have e : W.zoom i ⁻¹' (F).diamond 0 T = W.diamond i T :=
    Set.ext fun _ => G.diamond_iff ht
  exact e ▸ (G.fleet_ok.diamond_open 0 ht).preimage (W.cd_zoom i).continuous

lemma diamond_loc (ht : T ≤ maxT) (h : x ∈ W.diamond i T) :
    W.loc i x ∈ dia T ∧ W.chart i (W.loc i x) = x := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [G.loc_chart G.present (((dia_time hz).le.trans ht).trans top_two)]
  exact ⟨hz, rfl⟩

lemma locate (h : x ∈ W.diamond i maxT) :
    (M).locate (W.zoom i x) = W.loc i x := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [← G.chart (dia_time hz).le, G.loc_chart G.present ((dia_time hz).le.trans top_two)]
  exact (G.ready.chart hz).2.1

lemma diamond_bound' {X} (hx : X ∈ (F).diamond 0 maxT) : ‖X‖ < 0.1 := by
  rw [← G.zoom_blow G.present X] at hx ⊢
  exact G.diamond_bound ((G.diamond_iff le_rfl).mp hx)

lemma dia_lt {X} (hx : X ∈ (F).diamond 0 maxT) : ‖X‖ < 1 :=
  (G.diamond_bound' hx).trans (by norm_num)

/-! ## Points inside the local time slab -/

/-- Times in the local slab (defined by vertex chart time, not zoom time). -/
def Short (W : Way) (i : UnitID) (t : ℝ) : Prop :=
  ∃ s, |s| < maxT ∧ W.stamp i s = t

omit G in
lemma short_dia (h : x ∈ W.diamond i maxT) : Short W i (x 0) := by
  obtain ⟨_, hz, rfl⟩ := h
  exact ⟨_, dia_time hz, (W.chart_time i _).symm⟩

lemma short_clock (hl : l ∈ W.labels i) : Short W i (W.clock i l.1) :=
  ⟨_, G.short hl, G.stamp_label l⟩

variable {t : ℝ} {σ : Half}

lemma short_start (hl : l ∈ W.labels i) (ht : Short W i t) :
    W.start i.origin i l < t := by
  obtain ⟨_, hs, rfl⟩ := ht
  exact G.start_lt hl hs

lemma short_segment {a b} (ha : Short W i a) (hb : Short W i b) (ht : t ∈ uIcc a b) :
    Short W i t := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  have bound {s} (h : s ∈ uIcc a b) := abs_lt.mpr
    ((convex_Ioo ..).ordConnected.uIcc_subset (abs_lt.mp ha) (abs_lt.mp hb) h)
  have c : ContinuousOn (W.stamp i) (uIcc a b) :=
    fun _ h => (G.stamp_cd G.present ((bound h).le.trans top_two)).continuousAt.continuousWithinAt
  obtain ⟨_, h, he⟩ := intermediate_value_uIcc c ht
  exact ⟨_, bound h, he⟩

lemma short_place (hl : l ∈ W.labels i) (ht : Short W i t) :
    (F).place 0 (W.zoomLabel i l) (W.zoomTime i t) =
      W.zoom i (W.place i.origin i l t) := by
  obtain ⟨_, hs, rfl⟩ := ht
  rw [← G.clock hs.le]
  exact G.align hl hs

lemma zoom_order {a b : ℝ} :
    0 < σ.sign * (W.zoomTime i a - W.zoomTime i b) ↔ 0 < σ.sign * (a - b) := by
  cases σ <;> simp [Half.sign, (G.zoomTime_mono G.present).lt_iff_lt]

omit G in
lemma leg_side :
    0 < σ.sign * (t - W.clock i l.1) ↔
      t ≠ W.clock i l.1 ∧ W.leg i.origin i l t = σ := by
  cases σ
  · simp only [Half.sign, one_mul, sub_pos, leg_out, home_out]
    exact ⟨fun h => ⟨h.ne', h⟩, And.right⟩
  · simp only [Half.sign, neg_one_mul, neg_pos, sub_neg, leg_back, home_out, not_lt]
    exact lt_iff_le_and_ne.trans and_comm

/-- The physical lanes coincide with the corresponding zoom fleet lanes
for these times, after excluding the vertices. -/
lemma short_on (hl : l ∈ W.labels i) (ht : Short W i (x 0)) :
    (F).On 0 σ (W.zoomLabel i l) (W.zoom i x) ↔
      W.On i.origin i l x ∧ W.leg i.origin i l (x 0) = σ := by
  have eo :
      0 < σ.sign * (W.zoom i x 0 - ((F).sky 0 (W.zoomLabel i l)).t) ↔
        x 0 ≠ W.clock i l.1 ∧ W.leg i.origin i l (x 0) = σ := by
    have e : ((F).sky 0 (W.zoomLabel i l)).t = _ := G.launch_time hl
    rw [e, G.zoom_time G.present, G.zoom_order, leg_side]
  have ep :
      (F).place 0 (W.zoomLabel i l) (W.zoom i x 0) = W.zoom i x ↔
        W.place i.origin i l (x 0) = x := by
    rw [G.zoom_time G.present, G.short_place hl ht, G.zoom_inj.eq_iff]
  constructor
  · intro h
    obtain ⟨hne, hs⟩ := eo.mp h.side
    exact ⟨⟨⟨G.present, hl, G.short_start hl ht, fun _ => hne⟩, ep.mp h.eq⟩, hs⟩
  · rintro ⟨h, hs⟩
    refine ⟨⟨G.small hl, ?_, eo.mpr ⟨h.off rfl, hs⟩⟩, ep.mpr h.eq⟩
    obtain ⟨_, hs, he⟩ := ht
    rw [G.zoom_time G.present, ← he, ← G.clock hs.le]
    exact G.fleet_through hl hs

lemma short_lane (hx : W.On i.origin i l x) (ht : Short W i (x 0)) :
    (F).On 0 (W.leg i.origin i l (x 0)) (W.zoomLabel i l) (W.zoom i x) :=
  (G.short_on hx.small ht).mpr ⟨hx, rfl⟩

lemma diamond_segment (hx : W.On i.origin i l x) (ht : T ≤ maxT) (hd : x ∈ W.diamond i T)
    (hm : t ∈ uIcc (W.clock i l.1) (x 0)) :
    W.place i.origin i l t ∈ W.diamond i T := by
  have sx := short_dia (W.diamond_mono _ ht hd)
  have st := G.short_segment (G.short_clock hx.small) sx hm
  rw [← G.diamond_iff ht, ← G.short_place hx.small st]
  apply G.fleet_ok.to_vertex ht (G.short_lane hx sx) ((G.diamond_iff ht).mpr hd)
  have e : (F).clock 0 (W.zoomLabel i l).1 = _ := G.launch_time hx.small
  rw [e, G.zoom_time G.present]
  exact (G.zoomTime_mono G.present).monotone.mapsTo_uIcc hm

/-! ## Identifying inlet lanes -/

variable (p : V 4 → Reduced.Param)

lemma diamond_axis (hx : W.On i.origin i l x) (hd : x ∈ W.diamond i maxT) :
    sp (W.loc i x) ≠ 0 := by
  rw [← G.locate hd]
  exact G.fleet_ok.off_axis (G.short_lane hx (short_dia hd)) ((G.diamond_iff le_rfl).mpr hd)

/-- In the diamond, inlet lane membership also corresponds to physical
lane membership: it records inversion of the polar chart. `star.on_iff`
in the single-node fleet is the bridge. -/
lemma inlet_on (hd : x ∈ W.diamond i maxT) :
    (W.inlet i p).On σ (W.zoomLabel i l) (W.zoom i x) ↔
      W.On i.origin i l x ∧ W.leg i.origin i l (x 0) = σ := by
  let z := (F).toChart 0 (W.zoom i x)
  let q := signed σ z
  have m := (G.diamond_iff le_rfl).mpr hd
  have d : z ∈ dia maxT := G.fleet_ok.toChart_mem le_rfl m
  have e : (F).image 0 q = W.zoom i x :=
    (congrArg _ (point_signed σ z)).trans (G.fleet_ok.right_inv m)
  constructor
  · intro h
    have hp := signed_mem σ d h.off_axis
    have hl : l ∈ W.labels i := h.small
    apply (G.short_on hl (short_dia hd)).mp
    rw [← e]
    apply ((G.fleet_ok.star 0).on_iff hp (signed_pos σ h.off_axis) (G.small hl)).mpr
    have a := congrArg Prod.fst h.eq
    have b := congrArg Prod.snd h.eq
    exact Prod.ext a (Prod.ext ((G.fleet_ok.star 0).launch_r hp) b)
  · intro h
    have hf := (G.short_on h.1.small (short_dia hd)).mpr h
    have hn := G.fleet_ok.off_axis hf m
    have hp := signed_mem σ d hn
    refine ⟨h.1.small, m, hn, ?_⟩
    have he := ((G.fleet_ok.star 0).on_iff hp (signed_pos σ hn) hf.small).mp (by rw [e]; exact hf)
    have a := congrArg (fun r : Pnt => (r.t, r.u)) he
    exact a

lemma inlet_phase (hx : W.On i.origin i l x) (hd : x ∈ W.diamond i maxT) :
    (W.inlet i p).c.φ (W.leg i.origin i l (x 0)) (W.zoom i x) = W.phase i.origin x :=
  ((G.inlet_on p hd).mpr ⟨hx, rfl⟩).phase.trans (G.phase_eq hx).symm

lemma inlet_k (hx : W.On i.origin i l x) (hd : x ∈ W.diamond i maxT) :
    (W.inlet i p).c.k (W.leg i.origin i l (x 0)) (W.zoom i x) =
      Bᵀ *ᵥ W.k i.origin x := by
  let X := W.zoom i x
  have e : W.blow i X = x := G.blow_zoom G.present x
  have ht : Tendsto (W.blow i) (𝓝 X) (𝓝 x) := by
    simpa only [e] using ((W.cd_blow i).continuous.tendsto X)
  have eq : (W.inlet i p).c.φ (W.leg i.origin i l (x 0)) =ᶠ[𝓝 X]
      W.phase i.origin ∘ W.blow i := by
    filter_upwards [ht.eventually (G.near_on hx), ht ((G.diamond_open le_rfl).mem_nhds hd)]
      with Y hy dy
    have v := G.inlet_phase p hy.1 dy
    rw [G.zoom_blow G.present, leg, hy.2] at v
    exact v
  have dg : DifferentiableAt ℝ (W.phase i.origin) (W.blow i X) :=
    e.symm ▸ (G.phase_cd hx.lanes).differentiableAt (by decide)
  have d :
      (W.inlet i p).c.k (W.leg i.origin i l (x 0)) X =
        (jacmat (W.blow i) X)ᵀ *ᵥ grad (W.phase i.origin) (W.blow i X) := by
    ext j
    rw [Cove.k, grad, eq.pd_eq, pd_comp dg ((W.cd_blow i).differentiable (by decide) X),
      fderiv_apply_eq_sum_pd]
    rfl
  rw [d, W.jacmat_blow, e, G.grad_phase hx, Matrix.transpose_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_inv_smul₀ (G.ζ_pos G.present).ne']

lemma inlet_flux (hx : W.On i.origin i l x) (hd : x ∈ W.diamond i maxT) :
    (W.inlet i p).flux (W.zoom i x) = W.ζ i ^ 2 * W.flux i.origin x := by
  change W.zoomFlux i (W.zoom i x) = _
  unfold zoomFlux
  rw [G.blow_zoom G.present]
  exact ite_eq_left ⟨hd, _, hx⟩

lemma diamond_blow {X} (h : X ∈ (F).diamond 0 maxT) : W.blow i X ∈ W.diamond i maxT := by
  rwa [← G.diamond_iff le_rfl, G.zoom_blow G.present]

lemma inlet_blow {X} (h : (W.inlet i p).On σ (W.zoomLabel i l) X) :
    W.On i.origin i l (W.blow i X) ∧ W.leg i.origin i l (W.blow i X 0) = σ := by
  rwa [← G.inlet_on p (G.diamond_blow h.mem), G.zoom_blow G.present]

lemma inlet_relabel {X} (h : (W.inlet i p).On σ l X) :
    let l' := W.relabel i l
    W.On i.origin i l' (W.blow i X) ∧ W.leg i.origin i l' (W.blow i X 0) = σ :=
  G.inlet_blow p (by rwa [G.zoomLabel_relabel G.present])

lemma inlet_point (hl : l ∈ W.labels i) (ha : W.start i.origin i l < t)
    (hd : W.place i.origin i l t ∈ W.diamond i maxT) :
    (W.inlet i p).point (W.zoomLabel i l) (W.zoomTime i t) =
      W.zoom i (W.place i.origin i l t) := by
  have e : (W.inlet i p).c.clock (W.zoomLabel i l).1 = _ := G.launch_time hl
  rw [Inlet.point, e]
  split_ifs with h
  · rw [(G.zoomTime_mono G.present).injective h, G.vertex G.present hl]
    have v := G.center (G.short hl).le
    rw [show W.ζ i * (W.zoomLabel i l).1 = l.1 from mul_div_cancel₀ _ (G.ζ_pos G.present).ne'] at v
    exact v
  let P (X : V 4) :=
    X 0 = W.zoomTime i t ∧ ∃ σ, (W.inlet i p).On σ (W.zoomLabel i l) X
  have ex : ∃ X, P X := by
    have hp : W.Pass i.origin i l t := ⟨G.present, hl, ha, fun _ ht => h (congrArg _ ht)⟩
    exact ⟨_, G.zoom_time G.present _, _, (G.inlet_on p hd).mpr ⟨hp.on, rfl⟩⟩
  generalize hx : Classical.epsilon P = X
  have v : P X := hx ▸ Classical.epsilon_spec ex
  obtain ⟨v, _, ho⟩ := v
  have on := (G.inlet_blow p ho).1
  have eq : W.blow i X 0 = t := by rw [W.blow_time, v, G.blow_zoomTime G.present]
  rw [← eq, on.eq, G.zoom_blow G.present]

/-! ## Cutting away a hole -/

lemma occupied {b} (hx : W.On b i l x) {j} (hj : W.has j) (e : b = j.origin)
    (hh : x ∈ W.hole j) : i = j := by
  have o : Origin W j := ⟨G.toFoot, hj⟩
  exact (G.tile_own hj e (o.hole_tile hh) hx).symm

lemma home_exterior (hx : W.On i.origin i l x) :
    x ∈ W.exterior i.origin ↔ x ∉ W.hole i :=
  ⟨fun h => h.2 i G.present rfl,
    fun n => ⟨G.on_field hx, fun _ hj e hh => n ((G.occupied hx hj e hh).symm ▸ hh)⟩⟩

lemma away_exterior {b} (hx : W.On b i l x) (hne : b ≠ i.origin) : x ∈ W.exterior b :=
  ⟨G.on_field hx, fun _ hj e hh => hne ((G.occupied hx hj e hh).symm ▸ e)⟩

omit G in
lemma cut_short (σ : Half) : |σ.sign * L| < maxT := by
  rw [abs_mul, σ.abs_sign]; norm_num [maxT, L]

lemma cut_local (hx : W.On i.origin i l x) (ht : Short W i (x 0)) :
    x ∈ W.exterior i.origin ↔
      0 < (W.leg i.origin i l (x 0)).sign * (x 0 - W.cut i (W.leg i.origin i l (x 0))) := by
  have e (σ) : (F).cut 0 σ = W.zoomTime i (W.cut i σ) := G.clock (cut_short σ).le
  rw [G.home_exterior hx, ← G.hole_iff, G.fleet_ok.hole_iff (G.short_lane hx ht), e,
    G.zoom_time G.present, G.zoom_order]

lemma cut_iff (hx : W.On i.origin i l x) :
    x ∈ W.exterior i.origin ↔
      let σ := W.leg i.origin i l (x 0)
      0 < σ.sign * (x 0 - W.cut i σ) := by
  by_cases ht : Short W i (x 0)
  · exact G.cut_local hx ht
  dsimp only
  apply iff_of_true
  · rw [G.home_exterior hx]
    exact fun hh => ht (short_dia (W.diamond_mono _ eight_le (W.hole_diamond _ hh)))
  generalize e : W.leg i.origin i l (x 0) = σ
  have side := leg_side.mpr ⟨hx.off rfl, e⟩
  by_contra! hn
  have s : Short W i (W.cut i σ) := ⟨_, cut_short σ, rfl⟩
  apply ht
  apply G.short_segment (G.short_clock hx.small) s
  rw [mem_uIcc]
  cases σ
  · simp only [Half.sign, one_mul, sub_pos, sub_nonpos] at side hn
    exact .inl ⟨side.le, hn⟩
  · simp only [Half.sign, neg_one_mul, neg_pos, neg_nonpos, sub_neg, sub_nonneg] at side hn
    exact .inr ⟨hn, side.le⟩

lemma exterior_leg (hx : W.On i.origin i l x) (he : x ∈ W.exterior i.origin) :
    0.9 * L < (W.leg i.origin i l (x 0)).sign * W.zoomTime i (x 0) := by
  have h := (G.cut_iff hx).mp he
  dsimp only at h
  generalize W.leg i.origin i l (x 0) = σ at *
  have est : |W.zoomTime i (W.cut i σ) - σ.sign * L| ≤ _ :=
    G.stamp_err G.present ((cut_short σ).le.trans top_two)
  rw [abs_mul, σ.abs_sign, abs_of_pos L_pos, abs_le] at est
  rw [← G.zoom_order] at h
  cases σ <;> simp only [Half.sign] at est h ⊢ <;> linarith only [h, est, L_pos]

/-! ## Local footprint bounds -/

lemma shape (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    let x := W.place i.origin i l (W.stamp i s)
    let d := |s - (W.zoomLabel i l).1|
    W.chart i (W.loc i x) = x ∧ W.loc i x 0 = s ∧
      rad (sp (W.loc i x)) ∈ Icc (0.9999 * d) (1.0001 * d) := by
  intro x
  obtain ⟨z, t, r, e⟩ := G.fleet_shape hl hs
  have hz : |z 0| ≤ maxT := t.symm ▸ hs.le
  rw [G.align hl hs, G.chart hz] at e
  have ex : x = W.chart i z := G.zoom_inj e
  rw [ex, G.loc_chart G.present (hz.trans top_two)]
  exact ⟨rfl, t, r⟩

lemma shape_bound (hl : l ∈ W.labels i) (hs : |s| < maxT) :
    let x := W.place i.origin i l (W.stamp i s)
    W.chart i (W.loc i x) = x ∧ W.loc i x 0 = s ∧
      rad (sp (W.loc i x)) ≤ 1.0001 * |s| + 0.00005 * L := by
  obtain ⟨e, t, -, r⟩ := G.shape hl hs
  have hb : |(W.zoomLabel i l).1| < _ := G.label_time G.present hl
  unfold tw at hb
  exact ⟨e, t, r.trans (by linarith only [hb, abs_sub s (W.zoomLabel i l).1, L_pos])⟩

lemma cone_width (hx : W.On i.origin i l x) (hd : x ∈ W.diamond i maxT) :
    let z := W.loc i x
    |z 0 - (W.leg i.origin i l (x 0)).sign * rad (sp z)| ≤
      0.00005 * L + 0.001 * rad (sp z) := by
  obtain ⟨s, hs, st⟩ := short_dia hd
  have h := G.shape hx.small hs
  rw [st, hx.eq] at h
  obtain ⟨-, t, r⟩ := h
  dsimp only
  rw [t]
  generalize e : W.leg i.origin i l (x 0) = σ
  let u := (W.zoomLabel i l).1
  have hb : |u| < _ := G.label_time G.present hx.small
  have side := leg_side.mpr ⟨hx.off rfl, e⟩
  rw [← G.zoom_order, ← st, ← G.clock hs.le, ← G.launch_time hx.small] at side
  have ord : 0 < σ.sign * (s - u) :=
    (G.fg.order (i := 0) hs (G.short hx.small)).mp side
  rw [abs_le]
  change _ ∈ Icc (0.9999 * |s - u|) (1.0001 * |s - u|) at r
  rw [mem_Icc] at r
  rw [abs_lt, tw] at hb
  cases σ
  · rw [Half.sign, one_mul] at ord
    rw [abs_of_pos ord] at r
    rw [Half.sign]
    constructor <;> linarith only [r, hb, ord, L_pos]
  · rw [Half.sign, neg_one_mul, neg_pos] at ord
    rw [abs_of_neg ord] at r
    rw [Half.sign]
    constructor <;> linarith only [r, hb, ord, L_pos]

lemma short_pair (hl : l ∈ W.labels i) (ht : |W.zoomTime i t| ≤ 4 * L) :
    let x := W.place i.origin i l t
    x ∈ W.diamond i (15 * L) ∧
      ‖W.loc i x‖ ≤ 1.01 * |W.zoomTime i t| + 0.0001 * L := by
  intro x
  let s := W.loc i x 0
  have tx : x 0 = t := rfl
  have ht' : |W.zoomTime i (x 0)| ≤ 1.2 := tx.symm ▸ ht.trans (by norm_num [L])
  have st : W.stamp i s = t :=
    (W.chart_time i (W.loc i x)).symm.trans (by rw [G.chart_loc G.present ht']; exact tx)
  have err := G.loc_time_err G.present ht'
  rw [tx] at err
  have hs : |s| ≤ 1.00002 * |W.zoomTime i t| := by
    have h := (abs_sub_abs_le_abs_sub s _).trans err
    linarith only [h]
  have h := G.shape_bound hl (s := s) (by unfold maxT; linarith only [ht, hs, L_pos])
  rw [st] at h
  have r : rad (sp (W.loc i x)) ≤ _ := h.2.2
  constructor
  · exact ⟨W.loc i x, show |s| + 2 * _ < _ by linarith only [r, hs, ht, L_pos], h.1⟩
  · rw [← tx_sp (W.loc i x), norm_tx, Real.norm_eq_abs]
    exact max_le (hs.trans (by linarith only [L_pos, abs_nonneg (W.zoomTime i t)]))
      ((norm_le_rad _).trans (by linarith only [r, hs, L_pos, abs_nonneg (W.zoomTime i t)]))

/-! ## Overlap seam -/

omit G in
lemma seam_short (σ : Half) : |σ.sign * (2 * L)| < maxT := by
  rw [abs_mul, σ.abs_sign]; norm_num [maxT, L]

lemma fleet_seam (σ) : (F).seam 0 σ = W.zoomTime i (W.seam i σ) :=
  G.clock (seam_short σ).le

lemma seam_stretch (hl : l ∈ W.labels i) (σ) : W.seam i σ ∈ W.stretch i.origin i l σ := by
  have side : 0 < σ.sign * (W.seam i σ - W.clock i l.1) := by
    cases σ
    · rw [Half.sign, one_mul, sub_pos]
      exact (G.seams G.present hl).2
    · rw [Half.sign, neg_one_mul, neg_pos, sub_neg]
      exact (G.seams G.present hl).1
  obtain ⟨hn, he⟩ := leg_side.mp side
  have hp : W.Pass i.origin i l (W.seam i σ) :=
    ⟨G.present, hl, G.start_lt hl (seam_short σ), fun _ => hn⟩
  refine ⟨⟨hp, he⟩, (G.cut_iff hp.on).mpr ?_⟩
  dsimp only
  rw [W.place_time, he]
  cases σ
  · rw [Half.sign, one_mul, sub_pos]
    exact (G.seam_cuts G.present).2
  · rw [Half.sign, neg_one_mul, neg_pos, sub_neg]
    exact (G.seam_cuts G.present).1

lemma seam_diamond (hl : l ∈ W.labels i) (σ) :
    W.place i.origin i l (W.seam i σ) ∈ W.diamond i (8 * L) := by
  have hs : Short W i (W.seam i σ) := ⟨_, seam_short σ, rfl⟩
  rw [← G.diamond_iff eight_le, ← G.short_place hl hs, ← G.fleet_seam]
  exact G.fleet_ok.seam_diamond _ _ (G.small hl)

lemma inlet_seam (hl : l ∈ W.labels i) (σ) :
    (W.inlet i p).seam σ (W.zoomLabel i l) = W.zoom i (W.place i.origin i l (W.seam i σ)) := by
  rw [Inlet.seam, show (W.inlet i p).stamp σ = _ from G.fleet_seam σ]
  exact G.inlet_point p hl (G.seam_stretch hl σ).1.1.after
    (W.diamond_mono _ eight_le (G.seam_diamond hl σ))

/-! ## Inlet core -/

lemma base_cd {X} (hx : ‖X‖ < 1) : ContDiffAt ℝ ∞ (W.zoomBase i) X :=
  Reduced.encode_cd (G.zoom_cd hx) (Reduced.sliced_entry (G.zoom_sliced hx)).ne'

lemma inlet_core (wet : W.Wet i p) : (W.inlet i p).Core where
  L_pos := L_pos
  small := G.fleet_ok.small
  star := { G.fleet_ok.star 0 with }
  diamond_open := G.fleet_ok.diamond_open 0
  chart_cd := G.fleet_ok.chart_cd 0
  toChart_cd := G.fleet_ok.toChart_cd 0
  left_inv := G.fleet_ok.left_inv 0
  chart_ortho := G.fleet_ok.chart_ortho 0
  chart_center _ := (F).chart_center 0 _
  chart_time _ := (F).chart_time 0 _
  clock_cd := G.fleet_ok.clock_cd 0
  clock_pos := G.fleet_ok.clock_pos 0
  clock_mono := G.fleet_ok.clock_mono 0
  metric h := (Reduced.decode_encode_sliced (G.zoom_sliced (G.dia_lt h))).symm
  base_good h := Reduced.good_encode (G.zoom_sliced (G.dia_lt h))
  base_cd h := G.base_cd (G.dia_lt h)
  param_cd h := wet.cd (G.dia_lt h)
  wave h := wet.wave (G.dia_lt h)
  tw_pos := tw_pos
  tw_small := by show 4 * tw ≤ L / 100; norm_num [tw, L]
  spread_pos := G.w_pos G.present
  spread_small := le_trans
    (mul_le_mul_of_nonneg_left (G.w_small G.present).le (by norm_num)) (by norm_num [tw, L])
  k_face {t u} ht hu := by
    let q : Pnt := (t, 0, u)
    change |t| < maxT at ht
    have hp : q ∈ Fleet.polar maxT :=
      ⟨by simpa [q, Pnt.t, Pnt.r] using ht, rad_pos_iff.mp (hu.symm ▸ zero_lt_one)⟩
    have e : q.normal = q := Prod.ext rfl (Prod.ext rfl (dir_eq hu))
    change _ *ᵥ (M).wavK q = _
    rw [Model.wavK, (G.ready.here hp).dst_face rfl, e, Model.K, Model.Shot.target_face _ rfl]
    change _ *ᵥ Bichar.wav _ (Node.momentum _ _ t (dir u)) = _
    rw [dir_eq hu]
    exact (G.ready.axis ht).axis.frame_wav hu

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom
