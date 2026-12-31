module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra

/-!
# Exact support and algebra of state filters

Compare ADS Xflat; see `Tie.Dyad`. These are *sharp* frequency
support statements for the filters, not asymptotic localization. Despite
the reflection averaging, frequency support is simple: to get a
contribution, an intermediate frequency has to see the filter mask,
and the input and output both have to have degree close to that
frequency, with exactly the same temporal frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ContDiff
open Micro Ultra RM Years Action

/-- Matrix supported in a finite rectangle. -/
structure RectFin {I J : Type} (X : MatOp I J) : Prop where
  cols : Set.Finite {i | ∃ j, X.get j i ≠ 0}
  rows : Set.Finite {j | ∃ i, X.get j i ≠ 0}

section
variable [Period]

/-- Exact algebra of a reflected state filter. -/
structure CutLaws (X : COp Ix.State Ix.State) : Prop where
  rowFin : X.RowFin
  colFin : X.ColFin
  dag : X† = X
  symm {j i} (hne : X.get j i ≠ 0) : X.get i j ≠ 0
  mbd : MBd 1 1 X 1
  bar : cbarMat X = X
  bar_ap (x) : X (cbar x) = cbar (X x)
  mirror : X ⊚ reflectState .wall = reflectState .wall ⊚ X
  mirror_all (r : Reflection) : X ⊚ reflectState r = reflectState r ⊚ X
  time {j i} (hne : X.get j i ≠ 0) : j.1.1 = i.1.1
  gap {j i} (hne : X.get j i ≠ 0) : |slam j.1.2 - slam i.1.2| ≤ 12
  gap_lam {j i} (hne : X.get j i ≠ 0) : |lam j.1 - lam i.1| ≤ 12

/-- In particular applies to high-pass. Both input and (by
`CutLaws.symm`) output must satisfy these bounds. -/
structure HighCut (p : ℝ) (X : COp Ix.State Ix.State) : Prop extends CutLaws X where
  lower {j i} (hne : X.get j i ≠ 0) : p / 16 ≤ lam i.1
  lower' {j i} (hne : X.get j i ≠ 0) : p / 2 - 6 ≤ lam i.1

structure ThinCut (p : ℝ) (X : COp Ix.State Ix.State) : Prop extends HighCut p X where
  upper {j i} (hne : X.get j i ≠ 0) : lam i.1 ≤ 16 * p
  upper' {j i} (hne : X.get j i ≠ 0) : lam i.1 ≤ 2 * p + 6
  time_le {j i} (hne : X.get j i ≠ 0) : |tau i.1.1| ≤ 2 * p
  finite : RectFin X

structure WideCut (p : ℝ) (X : COp Ix.State Ix.State) : Prop extends CutLaws X where
  lower {j i} (hne : X.get j i ≠ 0) : p / 2^35 ≤ lam i.1
  upper {j i} (hne : X.get j i ≠ 0) : lam i.1 ≤ 2^35 * p
  finite : RectFin X

end

/-- A fixed-size tray of dyads about a frequency. For inserting a
partition on the support of a wide cutoff. -/
def tray (p : ℝ) (j : Fin 81) : ℝ :=
  max 1 (p / 2^40) * 2 ^ j.val

theorem tray_size {p : ℝ} (hp : 1 ≤ p) (j : Fin 81) :
    1 ≤ tray p j ∧ p / 2^40 ≤ tray p j ∧ tray p j ≤ 2^80 * p := by
  have hp' := (zero_le_one' ℝ).trans hp
  have ha : max 1 (p / 2^40) ≤ p :=
    max_le hp (div_le_self hp' (one_le_pow₀ one_le_two))
  have hb : max 1 (p / 2^40) ≤ tray p j :=
    le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (one_le_pow₀ one_le_two)
  refine ⟨(le_max_left ..).trans hb, (le_max_right ..).trans hb, ?_⟩
  rw [mul_comm _ p]
  exact mul_le_mul ha
    (pow_le_pow_right₀ one_le_two (show j.val ≤ 80 by omega)) (by positivity) hp'

def traySupport [Period] (p : ℝ) (x : CField Ix.State) : Prop :=
  ∀ i, x i ≠ 0 → lam i.1 ∈ Set.Icc (p / 2^35) (2^35 * p)

/-- Algebra and support of state cutoffs. -/
class CutAPI : Prop where
  cut_laws [Period] {p : ℝ} (hp : 1 ≤ p) : ThinCut p (cut p)
  cutT_laws [Period] {p : ℝ} (hp : 1 ≤ p) : ThinCut p (cutT p)
  cutT_time [Period] {p : ℝ} (hp : 1 ≤ p) {j i}
    (hne : (cutT p).get j i ≠ 0) : p / 64 ≤ |tau i.1.1|
  cutT_eq [Period] {p : ℝ} (hp : 1 ≤ p) {j i : CIdx × Ix.State}
    (h : p / 32 ≤ |tau i.1.1|) : (cutT p).get j i = (cut p).get j i
  vent_laws [Period] {p : ℝ} (hp : 1 ≤ p) : WideCut p (vent p)
  vent_eq [Period] {p : ℝ} (hp : 1 ≤ p) {j i : CIdx × Ix.State}
    (h : lam i.1 ∈ Set.Icc (p / 2^24) (2^24 * p) ∨
      lam j.1 ∈ Set.Icc (p / 2^24) (2^24 * p)) : (vent p).get j i = unit i j

  top_laws [Request] [Design] [Moment] {p : ℝ} (hp : 1 ≤ p) : HighCut p (cutTop p)
  cutTop_sum [Request] [Design] [Moment] : ∑ p ∈ allBands, cutTop p = 1

  overflow_not_mem [Request] [Design] [Moment] : overflow ∉ dyads
  one_mem [Request] [Design] [Moment] : (1 : ℝ) ∈ dyads
  overflow_size [Request] [Design] [Moment] :
    m ^ (-10 : ℝ) < overflow ∧ overflow ≤ 2 * m ^ (-10 : ℝ)
  dyads_size [Request] [Design] [Moment] {p : ℝ} (hp : p ∈ dyads) : 1 ≤ p ∧ p ≤ m ^ (-10 : ℝ)
  allBands_size [Request] [Design] [Moment] {p : ℝ} (hp : p ∈ allBands) : 1 ≤ p ∧ p ≤ overflow
  cutTop_eq [Request] [Design] [Moment] {p : ℝ} (hp : p ∈ dyads) : cutTop p = cut p
  bumpBand_sum [Request] [Design] [Moment] {l : ℝ} (hl : 1 ≤ l) :
    ∑ p ∈ dyads, bumpBand (l / p) = bumpLow (2 * l / overflow)

  bumpLow_eq_one {x : ℝ} (h : |x| ≤ 1) : bumpLow x = 1
  bumpLow_eq_zero {x : ℝ} (h : 2 ≤ |x|) : bumpLow x = 0
  bumpLow_mem (x : ℝ) : bumpLow x ∈ Set.Icc (0 : ℝ) 1
  bumpBand_mem (x : ℝ) : bumpBand x ∈ Set.Icc (0 : ℝ) 1
  bumpBand_support {p x : ℝ} (hp : 0 < p) (hne : bumpBand (x / p) ≠ 0) :
    |x| ∈ Set.Ioo (p / 2) (2 * p)

  bumpLow_smooth : ContDiff ℝ ∞ bumpLow
  bumpBand_smooth : ContDiff ℝ ∞ bumpBand

  ventProfile_one {x : ℝ} (h : x ∈ Set.Icc (1 / 2^30) (2^30)) : ventProfile x = 1

  tray_sum [Period] {p : ℝ} (hp : 1 ≤ p) {x : CField Ix.State} (hx : traySupport p x) :
    ∑ j, cut (tray p j) x = x

export CutAPI (cut_laws cutT_laws cutT_time cutT_eq vent_laws vent_eq top_laws cutTop_sum
  overflow_not_mem overflow_size dyads_size allBands_size cutTop_eq bumpBand_sum
  bumpLow_eq_one bumpLow_eq_zero bumpLow_mem bumpBand_mem bumpBand_support
  bumpLow_smooth bumpBand_smooth tray_sum ventProfile_one)

/-- Dyad count costs. -/
class DyadAPI [Request] [Design] [Scene] : Prop where
  allBands_card : (↑allBands.card) ≲[faint] 1
  dyads_card : (↑dyads.card) ≲[faint] 1

export DyadAPI (allBands_card dyads_card)

/-! ## Finite-rectangle helpers -/

variable {I J K L : Type} {X : MatOp I J} {Y : MatOp J K}

theorem exists_of_ap_ne {x : Arr I} {j} (h : X x j ≠ 0) :
    ∃ i, X.get j i ≠ 0 ∧ x i ≠ 0 := by
  contrapose! h
  have hz : (fun i => X.get j i * x i) = 0 := funext fun i =>
    mul_eq_zero.mpr <| or_iff_not_imp_left.mpr (h i)
  rw [X.run_eq, liftK, liftWith_apply, hz, map_zero]

theorem exists_of_mul_ne {k i} (h : (Y ⊚ X).get k i ≠ 0) :
    ∃ j, Y.get k j ≠ 0 ∧ X.get j i ≠ 0 := by
  rw [MatOp.mul_get] at h
  exact exists_of_ap_ne h

namespace RectFin

theorem ap (h : RectFin X) (x) : FinSupp (X x) :=
  h.rows.subset fun _ hj => (exists_of_ap_ne hj).imp fun _ hh => hh.1

theorem colFin (h : RectFin X) : X.ColFin := fun i =>
  h.rows.subset fun _ hj => ⟨i, hj⟩

theorem dag (h : RectFin X) : RectFin X† :=
  ⟨h.rows.subset fun _ hj => hj.imp fun i hi he => hi (by rw [MatOp.dag_get, he, map_zero]),
   h.cols.subset fun _ hi => hi.imp fun j hj he => hj (by rw [MatOp.dag_get, he, map_zero])⟩

theorem rowFin (h : RectFin X) : X.RowFin := h.dag.colFin

theorem pair_dag (h : RectFin X) (x y) : pair (X x) y = pair x (X† y) := by
  classical
  let s := {i | ∃ j, X.get j i ≠ 0}
  let u := s.indicator x
  have hu : FinSupp u := h.cols.subset (Set.support_indicator_subset ..)
  have : X u = X x := by
    funext j
    by_contra hne
    obtain ⟨i, hj, hi⟩ := exists_of_ap_ne (show X (u - x) j ≠ 0 by
      rw [map_sub]; exact sub_ne_zero.mpr hne)
    exact hi (sub_eq_zero.mpr (Set.indicator_of_mem (show i ∈ s from ⟨j,hj⟩) x))
  rw [← this, MatOp.pair_finSupp hu, pair_def, pair_def]
  congr 1
  funext i
  by_cases hi : X† y i = 0
  · rw [hi, mul_zero, mul_zero]
  · obtain ⟨j, hj, -⟩ := exists_of_ap_ne hi
    have : i ∈ s := ⟨j, fun e => hj (by rw [MatOp.dag_get, e, map_zero])⟩
    rw [show u i = x i from Set.indicator_of_mem this x]

theorem mul_ap (h : RectFin X) (Y : MatOp J K) (x) : (Y ⊚ X) x = Y (X x) := by
  funext k
  rw [MatOp.ap_eq, MatOp.dag_mul, MatOp.mul_col, h.dag.pair_dag,
    MatOp.dag_dag, MatOp.ap_eq Y]

theorem assoc (h : RectFin Y) (Z : MatOp K L) (X : MatOp I J) :
    (Z ⊚ Y) ⊚ X = Z ⊚ Y ⊚ X := by
  refine MatOp.ext fun _ _ => ?_
  rw [MatOp.mul_get, MatOp.mul_get Z, MatOp.mul_col, h.mul_ap]

theorem mul_left (h : RectFin X) (hy : Y.ColFin) : RectFin (Y ⊚ X) where
  cols := h.cols.subset fun _ ⟨_, hk⟩ => (exists_of_mul_ne hk).imp fun _ hj => hj.2
  rows :=
    (h.rows.biUnion (t := fun j => Function.support (Y.col j)) fun _ _ => hy _).subset <| by
      rintro k ⟨i, hi⟩
      obtain ⟨j, hj, hk⟩ := exists_of_mul_ne hi
      exact Set.mem_biUnion (show ∃ i, X.get j i ≠ 0 from ⟨i,hk⟩) hj

theorem mul_right (h : RectFin Y) (hx : X.RowFin) : RectFin (Y ⊚ X) := by
  rw [← MatOp.dag_dag (Y ⊚ X), MatOp.dag_mul]
  exact (h.dag.mul_left hx).dag

end RectFin

section
variable [Period] {p : ℝ} {C : COp Ix.State Ix.State}

theorem ThinCut.pair (h : ThinCut p C) (x y) : pair (C x) y = pair x (C y) := by
  rw [h.finite.pair_dag, h.dag]

theorem ThinCut.cbra (h : ThinCut p C) (x y) : cbra (C x) y = cbra x (C y) := by
  rw [RM.cbra, ← h.bar_ap, h.pair, RM.cbra]

theorem WideCut.pair (h : WideCut p C) (x y) : pair (C x) y = pair x (C y) := by
  rw [h.finite.pair_dag, h.dag]

theorem WideCut.cbra (h : WideCut p C) (x y) : cbra (C x) y = cbra x (C y) := by
  rw [RM.cbra, ← h.bar_ap, h.pair, RM.cbra]

variable [CutAPI]

theorem tray_cbra_left (hp : 1 ≤ p) {y} (hy : traySupport p y) (x) :
    ∑ j, cbra (cut (tray p j) x) y = cbra x y := by
  have h j := (cut_laws (tray_size hp j).1).cbra x y
  simp_rw [h, cbra]
  rw [← pair_sum_right, tray_sum hp hy]

theorem tray_cbra_right (hp : 1 ≤ p) {x} (hx : traySupport p x) (y) :
    ∑ j, cbra x (cut (tray p j) y) = cbra x y := by
  have h j := ((cut_laws (tray_size hp j).1).cbra x y).symm
  simp_rw [h, cbra]
  rw [← pair_sum_left, ← map_sum, tray_sum hp hx]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
