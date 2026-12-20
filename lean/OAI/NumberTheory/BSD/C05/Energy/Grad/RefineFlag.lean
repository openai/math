module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.RefineCuts
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
public import OAI.NumberTheory.BSD.C05.Flags.GradeFlag
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Flags and support through a refinement

Geometry and scalar energy on refinement. If step boundaries are tight
for an old support, the support transports. Interface for scalar windows,
their use in root grading and in independent cellwise subdivision.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L] {g h : Grading L}

namespace Grading.Refinement

variable (r : Refinement g h)

lemma grade_gradeMap : Grade 1 r.grade where
  nonneg := zero_le_one
  top := r.grade_top
  mono := r.grade_mono
  len_eq x := by rw [len_grade, one_mul]

lemma len_gradeF (x : F g.Gr) : len (r.gradeF x) = len x :=
  (r.grade_gradeMap.len_pushF x).trans (one_mul _)

lemma size_gradeF (x : F g.Gr) : size (r.gradeF x) = size x :=
  (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    ((r.grade_gradeMap.size_pushF_sq x).trans (one_mul _))

lemma le_pair_gradeF (x y : F g.Gr) : pair x y ≤ pair (r.gradeF x) (r.gradeF y) :=
  (one_mul _).symm.trans_le (r.grade_gradeMap.le_pair_pushF x y)

lemma pair_gradeF (x : F g.Gr) {y : F g.Gr} (hy : r.AlignedF y) :
    pair (r.gradeF x) (r.gradeF y) = pair x y :=
  pair_eq_of_len_inf fun s t => by
    rw [cut_gradeF, cut_gradeF, inf_comm, ← (hy t).grade_inf, len_grade, inf_comm]

@[simp] lemma gradeF_gradeF (x : F L) : r.gradeF (g.gradeF x) = h.gradeF x :=
  cut_ext fun t => by rw [cut_gradeF, g.cut_gradeF, grade_grade, h.cut_gradeF]

lemma pair_get_gradeF_indic (x : F g.Gr) {j : h.I} (a : h.Cell j) :
    pair (WProd.get (r.gradeF x) j) (indic a) =
      pair (WProd.get x (r.parent j)) (indic (r.incl j a)) -
      pair (WProd.get x (r.parent j)) (indic (r.incl j ⊥)) := by
  apply pair_ind_sub_of_len_inf
  intro t
  rw [WProd.cut_get, WProd.cut_get, cut_gradeF]
  change len (h.grade ((cut x t) (r.parent j)) j ⊓ a) = _
  rw [h.len_grade_inf_cell, len_Icc, len_Icc, sub_sub_sub_cancel_right]
  rfl

lemma len_get_gradeF (x : F g.Gr) (j : h.I) :
    len (WProd.get (r.gradeF x) j) =
      pair (WProd.get x (r.parent j)) (indic (r.incl j ⊤)) -
      pair (WProd.get x (r.parent j)) (indic (r.incl j ⊥)) := by
  rw [← pair_get_gradeF_indic, indic, ind_top, pair_anchor, one_mul]

lemma alignedF_central (s : g.I → ℝ) : r.AlignedF (LatPi.central s) := by
  intro t j
  rw [LatPi.cut_central]
  split
  · exact .inr ((h.le j).trans (r.hi_le j))
  · exact .inl (r.lo_le j)

lemma gradeF_central (s : g.I → ℝ) :
    r.gradeF (LatPi.central s) = LatPi.central (r.up s) :=
  cut_ext fun t => WProd.ext (w := fun _ => ⟨1,one_pos⟩) fun j => by
    rw [cut_gradeF, LatPi.cut_central, up]
    split
    next ht => exact r.grade_apply_of_top _ _ (by rw [LatPi.cut_central, ite_eq_left ht])
    next ht => exact r.grade_apply_of_bot _ _ (by rw [LatPi.cut_central, ite_eq_right ht])

lemma gradeF_slide (s : g.I → ℝ) (x : F g.Gr) :
    r.gradeF (LatPi.slide s x) = LatPi.slide (r.up s) (r.gradeF x) :=
  cut_ext fun t => WProd.ext (w := fun _ => ⟨1,one_pos⟩) fun j => by
    rw [cut_gradeF, LatPi.cut_slide, cut_gradeF]
    apply Subtype.ext
    rw [grade_apply, LatPi.cut_slide, grade_apply, up]

end Grading.Refinement

/-! ## Subdivision -/

namespace Grading

variable (g) (s : ∀ i, Grading (g.Cell i)) (σ : ∀ i, (s i).I → ℝ)

def joinScores : (g.subdivide s).I → ℝ := fun p => σ p.1 p.2

def pieceFlag : F g.Gr := WProd.join fun i => (s i).flag (σ i)

lemma get_pieceFlag (i : g.I) :
    WProd.get (g.pieceFlag s σ) i = (s i).flag (σ i) := by
  rw [pieceFlag, WProd.get_join]

lemma alignedF_pieceFlag : (g.refineSubdivide s).AlignedF (g.pieceFlag s σ) := by
  intro t p
  rw [← WProd.cut_get, get_pieceFlag]
  exact ((s p.1).alignedF_flag (σ p.1) t).total_lo p.2

lemma gradeF_pieceFlag (hσ : ∀ i, Antitone (σ i)) :
    (g.refineSubdivide s).gradeF (g.pieceFlag s σ) =
      LatPi.central (g.joinScores s σ) := by
  refine cut_ext fun t => WProd.ext (w := fun _ => ⟨1,one_pos⟩) fun p => ?_
  rw [Refinement.cut_gradeF, LatPi.cut_central]
  change (g.subdivide s).grade ((cut (g.pieceFlag s σ) t) p.1) p = _
  rw [← WProd.cut_get, get_pieceFlag, joinScores]
  split
  next ht => exact (g.subdivide s).grade_of_ge ((s p.1).hi_le_cut_flag ht)
  next ht => exact (g.subdivide s).grade_of_le ((s p.1).cut_flag_le_lo (hσ p.1) (not_le.mp ht))

end Grading

namespace Degree

/-! ## Scalar refinement -/

variable (D : Degree L) (r : g.Refinement h)

lemma gradeMap_refine (hg : D.GradingRegular g) (hh : D.GradingRegular h) :
    (D.graded hg).GradeMap (D.graded hh) r.grade where
  toGrade := r.grade_gradeMap
  reg := D.reg_refine r hh
  d_le := D.d_le_refine r hh
  d_top := by rw [d_graded_top, d_graded_top]

variable {hg : D.GradingRegular g} {hh : D.GradingRegular h}

include r in
lemma energy_le_refine (he : (D.graded hh).Finite) :
    (D.graded hg).energy ≤ (D.graded hh).energy :=
  (D.gradeMap_refine r hg hh).energy_le he

lemma simple_refine (hh : D.GradingRegular h) {x : F g.Gr}
    (hx : (D.graded hg).Simple x) :
    (D.graded hh).Simple (r.gradeF x) :=
  (D.gradeMap_refine r hg hh).simple hx

lemma spread_refine {x : F g.Gr} (hx : (D.graded hg).Regular x)
    (ha : r.AlignedF x) :
    (D.graded hh).spread (r.gradeF x) = (D.graded hg).spread x :=
  (D.gradeMap_refine r hg hh).spread_eq (hx.reg.mono fun t ht => D.d_refine r ht (ha t))

/-! ## Support transport -/

/-- A degree occurs as an interval of another via inclusion. Only the
consequences needed for support. -/
structure Child (D : Degree L) {M : Type*} [RankLat M] (E : Degree M) (f : M → L) : Prop where
  reg {x} : E.reg x → D.reg (f x)
  d_eq {x} : E.reg x → E.d x = D.d (f x) - D.d (f ⊥)

lemma Child.supports {D : Degree L} {M : Type*} [RankLat M] {E : Degree M} {f : M → L}
    (hf : D.Child E f) {x : F L} {y : F M} (hx : D.Supports x)
    (hp : ∀ a, pair y (indic a) = pair x (indic (f a)) - pair x (indic (f ⊥)))
    (hl : D.d (f ⊥) = pair x (indic (f ⊥))) (hu : D.d (f ⊤) = pair x (indic (f ⊤))) :
    E.Supports y := by
  rw [supports_iff]
  refine ⟨?_,fun a ha => ?_⟩
  · rw [hf.d_eq E.reg_top, hu, hl, ← hp, indic, ind_top, pair_anchor, one_mul]
  · rw [hf.d_eq ha, hp, hl]
    exact sub_le_sub (hx.d_le (hf.reg ha)) le_rfl

lemma child_grade (hg : D.GradingRegular g) (i : g.I) :
    D.Child (D.cell hg i) Subtype.val where
  reg hx := hx
  d_eq hx := D.d_cell hx

lemma child_refine (hg : D.GradingRegular g) (hh : D.GradingRegular h) (j : h.I) :
    (D.cell hg (r.parent j)).Child (D.cell hh j) (r.incl j) where
  reg hx := hx
  d_eq {x} hx := by
    change D.reg (x : L) at hx
    rw [D.d_cell hx, D.d_cell (x := r.incl j x) hx, D.d_cell (x := r.incl j ⊥) (hh j).1,
      sub_sub_sub_cancel_right]
    rfl

structure TightGrading (D : Degree L) (g : Grading L) : Prop where
  regular : D.GradingRegular g
  lo (i) : D.d (g.lo i) = pair D.probe (indic (g.lo i))
  hi (i) : D.d (g.hi i) = pair D.probe (indic (g.hi i))

lemma TightGrading.supports {D : Degree L} (h : D.TightGrading g) (hD : D.Finite) :
    (D.graded h.regular).Supports (g.gradeF D.probe) := by
  rw [graded, supports_pi]
  intro i
  exact (D.child_grade h.regular i).supports hD.supports
    (g.pair_get_gradeF_indic _) (h.lo i) (h.hi i)

lemma TightGrading.finite {D : Degree L} (h : D.TightGrading g) (hD : D.Finite) :
    (D.graded h.regular).Finite :=
  (h.supports hD).finite

lemma TightGrading.energy_eq {D : Degree L} (h : D.TightGrading g) (hD : D.Finite) :
    (D.graded h.regular).energy = D.energy := by
  refine le_antisymm ?_ (D.energy_le_grade (h.finite hD))
  have he := (h.supports hD).bound.energy_le
  rwa [g.size_gradeF, hD.size_sq, mul_div_cancel_left₀ _ (by norm_num)] at he

lemma TightGrading.probe_eq {D : Degree L} (h : D.TightGrading g) (hD : D.Finite) :
    (D.graded h.regular).probe = g.gradeF D.probe :=
  (D.gradeMap_grade h.regular).probe_eq (h.finite hD) (h.energy_eq hD).le

/-! ## Window interface -/

/-- A tight grading with small residual centered energy (for finite `D`)
and step scores defining a flag. -/
structure Window (D : Degree L) (g : Grading L) (ε : ℝ) : Prop extends D.TightGrading g where
  positive : g.Positive
  anti : Antitone (D.cellMean g)
  near : D.energy < (∑ i, total (g.Cell i) * D.cellMean g i ^ 2) / 2 + ε

lemma simple_flag (hg : D.GradingRegular g) {s : g.I → ℝ} (hs : Antitone s) :
    D.Simple (g.flag s) := by
  rw [← D.simple_grade_iff (hg := hg) (g.alignedF_flag s), g.gradeF_flag hs]
  exact simple_central _ _

lemma obj_flag_cellMean (ha : Antitone (D.cellMean g)) :
    D.obj (g.flag (D.cellMean g)) = (∑ i, total (g.Cell i) * D.cellMean g i ^ 2) / 2 := by
  rw [obj, spread, g.spread_flag D.d_bot ha, g.size_flag_sq ha, Finset.sum_div,
      ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← D.cellMean_mul_total]
    ring

lemma Window.near_flag {D : Degree L} {ε : ℝ} (h : D.Window g ε) :
    D.energy < D.obj (g.flag (D.cellMean g)) + ε := by
  rw [D.obj_flag_cellMean h.anti]
  exact h.near

end Degree

/-! ## Windows in each step of a grading -/
namespace Degree

variable {D : ∀ i, Degree (g.Cell i)} {s : ∀ i, Grading (g.Cell i)}
variable {E : ∀ p, Degree ((g.subdivide s).Cell p)}

/-- Each new step comes from the parent degree as an interval. -/
def IsSubdivision (D : ∀ i, Degree (g.Cell i)) (s : ∀ i, Grading (g.Cell i))
    (E : ∀ p, Degree ((g.subdivide s).Cell p)) : Prop :=
  ∀ p : (g.subdivide s).I, (D p.1).Child (E p) ((g.refineSubdivide s).incl p)

/-- Flag comprising the stepwise mean-flags of subdivisions. -/
def pieceMeans (D : ∀ i, Degree (g.Cell i)) (s : ∀ i, Grading (g.Cell i)) : F g.Gr :=
  g.pieceFlag s fun i => (D i).cellMean (s i)

lemma alignedF_pieceMeans : (g.refineSubdivide s).AlignedF (pieceMeans D s) :=
  g.alignedF_pieceFlag _ _

lemma simple_pieceMeans {δ : ℝ} (hs : ∀ i, (D i).Window (s i) δ) :
    (pi D).Simple (pieceMeans D s) := by
  rw [simple_pi, pieceMeans]
  intro i
  rw [g.get_pieceFlag]
  exact (D i).simple_flag (hs i).regular (hs i).anti

lemma near_pieceMeans (hD : ∀ i, (D i).Finite) {δ ε : ℝ} (hs : ∀ i, (D i).Window (s i) δ)
    (hε : ∑ _ : g.I, δ < ε) :
    (pi D).energy < (pi D).obj (pieceMeans D s) + ε := by
  refine lt_of_le_of_lt ?_ (add_lt_add_of_le_of_lt le_rfl hε)
  rw [energy_pi D hD, obj_pi_simple D (simple_pieceMeans hs), ← Finset.sum_add_distrib, pieceMeans]
  exact Finset.sum_le_sum fun i _ => by
    rw [g.get_pieceFlag]
    exact (hs i).near_flag.le

namespace IsSubdivision
variable (hE : IsSubdivision D s E)
include hE

lemma mean_eq (p : (g.subdivide s).I) : (E p).mean = (D p.1).cellMean (s p.1) p.2 := by
  rw [mean, cellMean, (hE p).d_eq (E p).reg_top, g.total_subdivide]
  rfl

lemma gradeF_pieceMeans {δ : ℝ} (hs : ∀ i, (D i).Window (s i) δ) :
    (g.refineSubdivide s).gradeF (pieceMeans D s) =
      LatPi.central (fun p => (E p).mean) := by
  rw [pieceMeans, g.gradeF_pieceFlag _ _ (fun i => (hs i).anti), funext hE.mean_eq]
  rfl

lemma supports (hD : ∀ i, (D i).Finite) (hs : ∀ i, (D i).TightGrading (s i)) :
    (pi E).Supports ((g.refineSubdivide s).gradeF (pi D).probe) := by
  rw [supports_pi]
  intro p
  refine (hE p).supports (hD p.1).supports ?_ ((hs p.1).lo p.2) ((hs p.1).hi p.2)
  intro a
  rw [(g.refineSubdivide s).pair_get_gradeF_indic, probe_pi D hD, WProd.get_join]
  rfl

lemma bound (hD : ∀ i, (D i).Finite) (hs : ∀ i, (D i).TightGrading (s i)) :
    (pi E).Bound (pi D).energy := by
  have he := (hE.supports hD hs).bound
  rwa [(g.refineSubdivide s).size_gradeF, ((finite_pi D).mpr hD).size_sq,
    mul_div_cancel_left₀ _ (by norm_num)] at he

end IsSubdivision
end Degree

/-! ## Lifting sufficiently slid simple flags -/

open Filter

lemma Grading.eventually_orderedF_slide (g : Grading L) {s : g.I → ℝ} (hs : StrictAnti s)
    {x : F g.Gr} (hx : Simple x) :
    ∀ᶠ t : ℝ in atTop, g.OrderedF (LatPi.slide (t • s) x) := by
  obtain ⟨a,b,h⟩ := hx.capped
  have hi := WProd.inCap_iff.mp h
  have hev : ∀ᶠ t : ℝ in atTop, ∀ i j : g.I, i < j → b + t * s j ≤ a + t * s i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop ((b - a) / (s i - s j))] with t ht hij
    cash only [(div_le_iff₀ (sub_pos.mpr (hs hij))).mp ht]
  filter_upwards [hev] with t ht
  refine g.orderedF_of_separated fun i j hij => ?_
  simp only [LatPi.get_slide, Pi.smul_apply, smul_eq_mul]
  refine ⟨a + t * s i, ?_, le_trans ?_ (anchor_mono (ht i j hij))⟩
  · rw [← shift_anchor]
    exact shift_mono _ (hi i).1
  · rw [← shift_anchor]
    exact shift_mono _ (hi j).2

end OAI.NumberTheory.BSD
