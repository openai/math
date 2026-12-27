module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Analytic coordinates on projective space

We check the explicit normalized homogeneous coordinates give
holomorphic lifts with injective derivative. We also record continuity
of the ratios |zᵢ|²/∑|z|², useful for constructing exhaustions.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Plate CategoryTheory AlgebraicGeometry Filter
open scoped Analytic Topology

variable {ι R S : Type} [CommRing R] [CommRing S]

namespace PS

open Classical in
/-- Normalized tuple on the ith chart; zero outside. -/
def spot (i : ι) (x : Point ι S) : ι → S :=
  if h : x.InChart i then h.normed else 0

variable {i : ι}

section
variable {x : Point ι S}

lemma spot_eq (h : x.InChart i) : spot i x = h.normed := _root_.dite_eq_left h

lemma spot_self (h : x.InChart i) : spot i x i = 1 := by
  rw [spot_eq h, h.self]

lemma coords_spot (h : x.InChart i) : x.Coords (spot i x) := by
  rw [spot_eq h]; exact h.coords

lemma Point.Coords.eq_spot {v} (hv : x.Coords v) (h : x.InChart i) :
    v = v i • spot i x := by
  funext j
  simpa only [spot_self h, mul_one, Pi.smul_apply, smul_eq_mul] using hv.cross (coords_spot h) j i

lemma spot_map (h : x.InChart i) (f : S →+* R) (j) :
    spot i (x.map f) j = f (spot i x j) := by
  rw [spot_eq (h.map f), spot_eq h, h.map_normed]

end

lemma spot_eq_aff {f : R →+* S} (x : (PS R ι).pt f) (i : ι) :
    spot i x = (aff R i).coords (taut R i).z x := by
  funext j
  unfold Sch.AffChart.coords
  by_cases h : Point.InChart x i
  · let v := taut R i
    have hv : Point.InChart v.val i := v.property
    have hx := (aff_contains R i x).mpr h
    let f' := (aff R i).lift hx
    have e : Point.map v.val f' = x := (aff R i).map_lift hx
    have g := spot_map hv f' j
    rw [e, spot_eq hv] at g
    rw [(aff R i).coord_of_contains hx]
    exact g
  · have hx := mt (aff_contains R i x).mp h
    rw [Sch.AffChart.coord, _root_.dite_eq_right hx, spot, _root_.dite_eq_right h]
    rfl

lemma isOpen_inChart (r : R →+* ℂ) (i : ι) :
    IsOpen {x : (PS R ι).pt r | Point.InChart x i} := by
  simp_rw [← aff_contains R i]
  exact (aff R i).isOpen_contains r

variable [Fintype ι] {r : R →+* ℂ} {x : (PS R ι).pt r}

lemma holAt_spot (hx : Point.InChart x i) :
    ((PS R ι).scene r).HolAt (Salon (ι → ℂ)) (spot i) x := by
  have hz := (aff R i).holAt_coords ((aff_contains R i x).mpr hx) (taut R i).z
  exact hz.congr (.of_forall fun y ↦ (spot_eq_aff y i).symm)

lemma injective_dv_spot (hx : Point.InChart x i) :
    Function.Injective (((PS R ι).scene r).dv (spot i) x) := by
  let c := aff R i
  let z := (taut R i).z
  have h := (aff_contains R i x).mpr hx
  have e : spot i = fun y : (PS R ι).pt r => c.coords z y :=
    funext fun y ↦ spot_eq_aff y i
  rw [e, c.dv_coords h]
  suffices h' : Function.Injective (c.dcoords (M := ℂ) h z) from h'
  have coords (v : (PS R ι).Tangent x) :
      Point.Coords v.val (c.coords z v.val) := by
    rw [← spot_eq_aff]
    exact coords_spot ((aff_contains R i _).mp (c.contains_split h v))
  intro v w he
  apply Sch.Split.ext
  have eq : c.coords z v.val = c.coords z w.val := by
    funext j
    exact TrivSqZeroExt.ext
      ((c.fst_coord h _ v).trans (c.fst_coord h _ w).symm)
      (congrFun he j)
  apply (coords v).unique
  rw [eq]
  exact coords w

section Moment
variable {y : Point ι ℂ} {v : ι → ℂ}

/-- Normalized squared coordinate. -/
def ratio (i : ι) (y : Point ι ℂ) : ℝ :=
  (∑ j, ‖spot i y j‖ ^ 2)⁻¹

omit [Fintype ι] in
lemma Point.Coords.inChart_iff_ne_zero (hv : y.Coords v) :
    y.InChart i ↔ v i ≠ 0 :=
  (hv.inChart_iff i).trans isUnit_iff_ne_zero

lemma Point.Coords.sq_pos (hv : y.Coords v) : 0 < ∑ j, ‖v j‖ ^ 2 := by
  obtain ⟨i, hi⟩ := y.exists_inChart
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (hv.inChart_iff_ne_zero.mp hi)) _⟩

lemma inChart_iff_ratio_pos : y.InChart i ↔ 0 < ratio i y := by
  constructor
  · exact fun h ↦ inv_pos.mpr (coords_spot h).sq_pos
  · contrapose!
    intro h
    simp [ratio, spot, h]

lemma Point.Coords.ratio_mul (hv : y.Coords v) (i) :
    ratio i y * (∑ j, ‖v j‖ ^ 2) = ‖v i‖ ^ 2 := by
  by_cases h : y.InChart i
  · let z := v i
    have hpos := (coords_spot h).sq_pos
    calc
      _ = ratio i y * (‖z‖ ^ 2 * ∑ j, ‖spot i y j‖ ^ 2) := by
        conv_lhs => rw [hv.eq_spot h]
        simp [z, mul_pow, Finset.mul_sum]
      _ = _ := by rw [mul_left_comm, ratio, inv_mul_cancel₀ hpos.ne', mul_one]
  · have e : v i = 0 := by_contra fun n ↦ h (hv.inChart_iff_ne_zero.mpr n)
    simp [ratio, spot, h, e]

lemma Point.Coords.ratio_eq (hv : y.Coords v) (i) :
    ratio i y = ‖v i‖ ^ 2 / (∑ j, ‖v j‖ ^ 2) :=
  (eq_div_iff hv.sq_pos.ne').mpr (hv.ratio_mul i)

lemma continuous_ratio (r : R →+* ℂ) (i : ι) :
    Continuous (fun x : (PS R ι).pt r ↦ ratio i x) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨j, hx⟩ := Point.exists_inChart x
  have co : ContinuousAt (fun y : (PS R ι).pt r ↦ spot j y) x := (holAt_spot hx).continuousAt
  have c l : ContinuousAt (fun y : (PS R ι).pt r ↦ ‖spot j y l‖ ^ 2) x :=
    ((continuous_apply l).continuousAt.comp co).norm.pow _
  have ct : ContinuousAt (fun y : (PS R ι).pt r ↦ ∑ l, ‖spot j y l‖ ^ 2) x :=
    tendsto_finsetSum _ fun l _ ↦ c l
  refine ((c i).div ct (coords_spot hx).sq_pos.ne').congr ?_
  filter_upwards [(isOpen_inChart r j).mem_nhds hx] with y hy
  exact ((coords_spot hy).ratio_eq i).symm

lemma log_le_iff (i : ι) (y : Point ι ℂ) (b : ℝ) :
    (y.InChart i ∧ Real.log (∑ j, ‖spot i y j‖ ^ 2) ≤ b) ↔
      Real.exp (-b) ≤ ratio i y := by
  by_cases h : y.InChart i
  · rw [and_iff_right h, Real.log_le_iff_le_exp (coords_spot h).sq_pos,
      Real.exp_neg, ratio, inv_le_inv₀ (Real.exp_pos b) (coords_spot h).sq_pos]
  · exact iff_of_false (fun p ↦ h p.1) (fun e ↦ h
      (inChart_iff_ratio_pos.mpr ((Real.exp_pos _).trans_le e)))

end Moment

end PS

namespace Sch.NatHom

variable {X Y : Sch R}
  [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
  [Smooth Y.scheme.hom] [IsSeparated Y.scheme.hom] [QuasiCompact Y.scheme.hom]
  {r : R →+* ℂ}

lemma injective_D_mono (u : X ⟶ Y) [Mono u] (x : X.pt r) :
    Function.Injective ((X.scene r).D (Y.scene r) (u.app r) x) := by
  rw [u.D_app]
  intro v w h
  change u.tangent x v = u.tangent x w at h
  exact Split.ext ((mono_iff_app u).mp inferInstance _ (congrArg Subtype.val h))

open PS

variable [Fintype ι] (u : X ⟶ PS R ι) {i : ι} {x : X.pt r}

lemma holAt_spot (hx : Point.InChart (u.app r x) i) :
    (X.scene r).HolAt (Salon (ι → ℂ)) (fun y ↦ spot i (u.app r y)) x :=
  (u.hol_app r x).trans (PS.holAt_spot hx)

lemma injective_dv_spot [Mono u] (hx : Point.InChart (u.app r x) i) :
    Function.Injective ((X.scene r).dv (fun y ↦ spot i (u.app r y)) x) := by
  rw [(u.hol_app r x).smooth.dv_trans (PS.holAt_spot hx).smooth]
  exact (PS.injective_dv_spot hx).comp (u.injective_D_mono _)

omit [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom] in
lemma continuous_ratio (r : R →+* ℂ) (i : ι) :
    Continuous (fun y ↦ ratio i (u.app r y)) :=
  (PS.continuous_ratio r i).comp (u.continuous_app r)

omit [Smooth X.scheme.hom] [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom] in
lemma compact_log (r : R →+* ℂ) [CompactSpace (X.pt r)] (i : ι) (b : ℝ) :
    IsCompact {x : X.pt r | Point.InChart (u.app r x) i ∧
      Real.log (∑ j, ‖spot i (u.app r x) j‖ ^ 2) ≤ b} := by
  simp_rw [PS.log_le_iff]
  exact (isClosed_le continuous_const (u.continuous_ratio ..)).isCompact

end Sch.NatHom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
