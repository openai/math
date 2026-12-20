module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree
public import OAI.NumberTheory.BSD.C05.Flags.Grading
public import OAI.NumberTheory.BSD.C05.Flags.LatPi
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Tilt
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Scalar energy of graded systems

Transport along monotone maps of cuts preserving rank and increasing regular
degree (`GradeMap`). In particular along grading: energy only increases, and
there is no loss in evaluation at aligned flags.

On products energy is additive. Also: support, centering, central slides.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree

open HeckeWeil.AR ShaFiniteness MeasureTheory Filter

section Maps

variable {L M : Type*} [RankLat L] [RankLat M]
variable {D : Degree L} {E : Degree M} {f : L → M}

/-- A monotone map preserving rank, increasing regular degree, exact at top. -/
structure GradeMap (D : Degree L) (E : Degree M) (f : L → M) : Prop
    extends Grade 1 f where
  reg {x} : D.reg x → E.reg (f x)
  d_le {x} : D.reg x → D.d x ≤ E.d (f x)
  d_top : E.d ⊤ = D.d ⊤

namespace GradeMap

variable (hf : D.GradeMap E f)
include hf

lemma simple {x : F L} (hx : D.Simple x) : E.Simple (pushF f x) :=
  ⟨hx.simple.pushF hf.toGrade.toPush, fun t => by
    rw [hf.toGrade.toPush.cut_pushF]
    exact hf.reg (hx.reg t)⟩

lemma layer_le {x : F L} {t : ℝ} (hx : D.reg (cut x t)) :
    layer D.d x t ≤ layer E.d (pushF f x) t := by
  rw [layer, layer, hf.d_top, hf.toGrade.toPush.cut_pushF]
  exact sub_le_sub (hf.d_le hx) le_rfl

lemma spread_le_regular {x : F L} (hx : D.Regular x) (hy : E.Regular (pushF f x)) :
    D.spread x ≤ E.spread (pushF f x) :=
  integral_mono_ae hx.int hy.int (hx.reg.mono fun _ => hf.layer_le)

lemma spread_le {x : F L} (hx : D.Simple x) : D.spread x ≤ E.spread (pushF f x) :=
  hf.spread_le_regular hx.regular (hf.simple hx).regular

lemma obj_le {x : F L} (hx : D.Simple x) : D.obj x ≤ E.obj (pushF f x) := by
  rw [obj, obj, hf.toGrade.size_pushF_sq, one_mul]
  exact sub_le_sub (hf.spread_le hx) le_rfl

lemma bound {b : ℝ} (hb : E.Bound b) : D.Bound b :=
  fun _ hx => (hf.obj_le hx).trans (hb _ (hf.simple hx))

lemma finite (hE : E.Finite) : D.Finite :=
  (hf.bound hE.bound).finite

lemma energy_le (hE : E.Finite) : D.energy ≤ E.energy :=
  (hf.bound hE.bound).energy_le

lemma call_le (t : ℝ) : D.call t ≤ E.call t := by
  apply Degree.call_le
  intro x hx
  apply le_trans _ (E.le_call (hf.reg hx) t)
  rw [hf.len_eq, one_mul]
  exact sub_le_sub (hf.d_le hx) le_rfl

lemma probe_dist_sq (hE : E.Finite) :
    dist E.probe (pushF f D.probe) ^ 2 ≤ 2 * (E.energy - D.energy) := by
  have hD := hf.finite hE
  obtain ⟨x,hx,hm⟩ := hD.exists_seq
  have hm' := hD.tendsto_probe (.of_forall fun n => (hx n).regular) hm
  have hp := hf.toGrade.toPush.continuous_pushF.continuousAt.tendsto.comp hm'
  refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hp).pow 2)
    ((hm.const_sub E.energy).const_mul 2) fun n => ?_
  simp only [Function.comp_apply]
  cash only [hE.gap (hf.simple (hx n)).regular, hf.obj_le (hx n)]

lemma probe_eq (hE : E.Finite) (he : E.energy ≤ D.energy) :
    E.probe = pushF f D.probe := by
  by_contra h
  cash only [hf.probe_dist_sq hE, he, sq_pos_of_pos (dist_pos.mpr h)]

lemma layer_eq {x : F L} {t : ℝ} (hx : E.d (f (cut x t)) = D.d (cut x t)) :
    layer E.d (pushF f x) t = layer D.d x t := by
  rw [layer, layer, hf.d_top, hf.toGrade.toPush.cut_pushF, hx]

lemma spread_eq {x : F L} (hx : ∀ᵐ t ∂volume, E.d (f (cut x t)) = D.d (cut x t)) :
    E.spread (pushF f x) = D.spread x :=
  integral_congr_ae (hx.mono fun _ => hf.layer_eq)

lemma obj_eq {x : F L} (hx : ∀ᵐ t ∂volume, E.d (f (cut x t)) = D.d (cut x t)) :
    E.obj (pushF f x) = D.obj x := by
  rw [obj, obj, hf.spread_eq hx, hf.toGrade.size_pushF_sq, one_mul]

lemma tilt (x : F L) : (D.tilt x).GradeMap (E.tilt (pushF f x)) f where
  toGrade := hf.toGrade
  reg := hf.reg
  d_le {u} hu := by
    change D.reg u at hu
    rw [D.d_tilt hu, E.d_tilt (hf.reg hu)]
    have hp := hf.toGrade.le_pair_pushF (indic u) x
    rw [one_mul, indic, hf.toGrade.toPush.pushF_ind] at hp
    exact add_le_add (hf.d_le hu) hp
  d_top := by
    rw [D.d_tilt D.reg_top, E.d_tilt E.reg_top, hf.d_top]
    rw [indic, indic, ind_top, ind_top, pair_anchor_left, pair_anchor_left,
      hf.toGrade.len_pushF, one_mul]

end GradeMap

/-! ## Grading as a grade map -/
variable (D) {g : Grading L} {hg : D.GradingRegular g}

lemma gradeMap_grade (hg : D.GradingRegular g) : D.GradeMap (D.graded hg) g.grade :=
 { toGrade := g.grade_grade
   reg := D.reg_grade hg
   d_le := D.d_le_grade hg
   d_top := D.d_graded_top hg }

lemma reg_grade_iff {x : L} (ha : g.Aligned x) :
    (D.graded hg).reg (g.grade x) ↔ D.reg x := by
  refine ⟨fun hx => ?_, D.reg_grade hg⟩
  by_cases h : x = ⊥
  · rw [h]
    exact D.reg_bot
  obtain ⟨i,h₁,h₂⟩ := ha.exists_cell h
  have h' := hx i
  rw [reg_cell, g.grade_apply, inf_eq_right.mpr h₂, sup_eq_right.mpr h₁.le] at h'
  exact h'

lemma d_grade {x : L} (ha : g.Aligned x) :
    (D.graded hg).d (g.grade x) = D.d x := by
  by_cases hx : ¬D.reg x
  · rw [d_eq_zero _ ((D.reg_grade_iff ha).not.mpr hx), D.d_eq_zero hx]
  replace hx := not_not.mp hx
  rw [d_graded _ (D.reg_grade hg hx)]
  calc
    _ = ∑ i, (D.d (g.hi i ⊓ x) - D.d (g.lo i ⊓ x)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [g.grade_apply]
        rcases ha.total_lo i with hk|hk
        · rw [inf_eq_right.mpr (hk.trans (g.le i)), inf_eq_right.mpr hk,
            sup_eq_left.mpr hk, sub_self, sub_self]
        · rw [sup_eq_right.mpr (le_inf (g.le i) hk), inf_eq_left.mpr hk]
    _ = _ := by simpa using g.tele (fun y => D.d (y ⊓ x))

lemma simple_grade (hg : D.GradingRegular g) {x : F L} (hx : D.Simple x) :
    (D.graded hg).Simple (g.gradeF x) :=
  (D.gradeMap_grade hg).simple hx

lemma simple_grade_iff {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).Simple (g.gradeF x) ↔ D.Simple x := by
  refine ⟨fun hx => ⟨?_,fun t => ?_⟩, D.simple_grade hg⟩
  · have he : cut x = g.concat ∘ cut (g.gradeF x) := funext fun t => by
      rw [Function.comp_apply, Grading.gradeF, g.push_grade.cut_pushF, g.concat_grade (ha t)]
    rw [ShaFiniteness.Simple, he, Set.range_comp]
    exact Set.Finite.image _ hx.simple
  · have h := hx.reg t
    rw [Grading.gradeF, g.push_grade.cut_pushF] at h
    exact (D.reg_grade_iff (ha t)).mp h

lemma layer_grade {x : F L} (ha : g.AlignedF x) :
    layer (D.graded hg).d (g.gradeF x) = layer D.d x :=
  funext fun t => (D.gradeMap_grade hg).layer_eq (D.d_grade (ha t))

lemma spread_grade {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).spread (g.gradeF x) = D.spread x :=
  (D.gradeMap_grade hg).spread_eq (.of_forall fun t => D.d_grade (ha t))

lemma obj_grade {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).obj (g.gradeF x) = D.obj x :=
  (D.gradeMap_grade hg).obj_eq (.of_forall fun t => D.d_grade (ha t))

lemma regular_grade_iff {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).Regular (g.gradeF x) ↔ D.Regular x := by
  have he (t : ℝ) : (D.graded hg).reg (cut (g.gradeF x) t) ↔ D.reg (cut x t) := by
    rw [Grading.gradeF, g.push_grade.cut_pushF]
    exact D.reg_grade_iff (ha t)
  constructor
  · rintro ⟨hr,hi⟩
    rw [D.layer_grade ha] at hi
    exact ⟨hr.mono fun t => (he t).mp, hi⟩
  · rintro ⟨hr,hi⟩
    exact ⟨hr.mono fun t => (he t).mpr, by rw [D.layer_grade ha]; exact hi⟩

lemma energy_le_grade (he : (D.graded hg).Finite) : D.energy ≤ (D.graded hg).energy :=
  (D.gradeMap_grade hg).energy_le he

/-! ## Centering -/

@[simp] lemma simple_center {x : F L} : D.center.Simple x ↔ D.Simple x :=
  D.simple_shift

@[simp] lemma regular_center {x : F L} : D.center.Regular x ↔ D.Regular x :=
  D.regular_shift

@[simp] lemma finite_center : D.center.Finite ↔ D.Finite := D.finite_shift

lemma Finite.center {D : Degree L} (h : D.Finite) : D.center.Finite := D.finite_center.mpr h

lemma energy_center (h : D.Finite) :
    D.center.energy = D.energy - total L * D.mean ^ 2 / 2 := by
  rw [center, D.energy_shift h, ← D.total_mul_mean]
  ring

lemma probe_center (h : D.Finite) : D.center.probe = HeckeWeil.AR.shift D.probe (-D.mean) :=
  D.probe_shift h _

end Maps

/-! ## Products -/

section Pi
variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable (D : ∀ i, Degree (M i)) {x : F (LatPi M)}

lemma simple_pi : (pi D).Simple x ↔ ∀ i, (D i).Simple (WProd.get x i) := by
  refine ⟨fun hx i => ⟨WProd.simple_iff.mp hx.simple i,fun t => ?_⟩,
    fun hx => ⟨WProd.simple_iff.mpr (fun i => (hx i).simple),fun t i => ?_⟩⟩
  · rw [WProd.cut_get]
    exact hx.reg t i
  · have he := (hx i).reg t
    rwa [WProd.cut_get] at he

lemma simple_pi_join {y : ∀ i, F (M i)} :
    (pi D).Simple (WProd.join y) ↔ ∀ i, (D i).Simple (y i) := by
  rw [simple_pi, WProd.get_join]

lemma layer_pi {t : ℝ} (hx : (pi D).reg (cut x t)) :
    layer (pi D).d x t = ∑ i, layer (D i).d (WProd.get x i) t := by
  simp only [layer, d_pi D hx, WProd.cut_get, Finset.sum_sub_distrib]
  split
  · rw [d_pi_top]
  · rw [Finset.sum_const_zero]

lemma regular_pi (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).Regular x := by
  have hr : ∀ᵐ t ∂volume, (pi D).reg (cut x t) := by
    simp only [reg_pi, ← WProd.cut_get]
    exact eventually_all.mpr fun i => (hx i).reg
  refine ⟨hr, ?_⟩
  exact (integrable_finsetSum Finset.univ fun i _ => (hx i).int).congr
    (hr.mono fun _ ht => (layer_pi D ht).symm)

lemma spread_pi (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).spread x = ∑ i, (D i).spread (WProd.get x i) := by
  unfold spread ShaFiniteness.spread
  rw [← integral_finsetSum _ (fun i _ => (hx i).int)]
  exact integral_congr_ae ((regular_pi D hx).reg.mono fun _ => layer_pi D)

lemma obj_pi (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).obj x = ∑ i, (D i).obj (WProd.get x i) := by
  simp only [obj, spread_pi D hx]
  rw [LatPi.size_sq_get, Finset.sum_sub_distrib, Finset.sum_div]

lemma spread_pi_simple (hx : (pi D).Simple x) :
    (pi D).spread x = ∑ i, (D i).spread (WProd.get x i) :=
  spread_pi D fun i => ((simple_pi D).mp hx i).regular

lemma obj_pi_simple (hx : (pi D).Simple x) :
    (pi D).obj x = ∑ i, (D i).obj (WProd.get x i) :=
  obj_pi D fun i => ((simple_pi D).mp hx i).regular

lemma supports_pi :
    (pi D).Supports x ↔ ∀ i, (D i).Supports (WProd.get x i) := by
  constructor
  · intro hx i y hy
    classical
    have hs : (pi D).Simple (WProd.join (Pi.single i y)) := by
      rw [simple_pi_join]
      intro j
      by_cases h : j = i
      · subst j
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact (D j).simple_zero
    have hb := hx _ hs
    rw [spread_pi_simple D hs, LatPi.pair_get, WProd.get_join,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Pi.single_eq_same] at hb
    · exact hb
    · intro j _ h
      rw [Pi.single_eq_of_ne h, pair_zero_right]
    · intro j _ h
      rw [Pi.single_eq_of_ne h, spread_zero]
  · intro hx y hy
    rw [spread_pi_simple D hy, LatPi.pair_get]
    exact Finset.sum_le_sum fun i _ => hx i _ ((simple_pi D).mp hy i)

lemma finite_pi : (pi D).Finite ↔ ∀ i, (D i).Finite := by
  refine ⟨fun h i => ((supports_pi D).mp h.supports i).finite, fun h => ?_⟩
  apply Supports.finite (P := WProd.join (fun i => (D i).probe))
  rw [supports_pi, WProd.get_join]
  exact fun i => (h i).supports

lemma probe_pi (h : ∀ i, (D i).Finite) :
    (pi D).probe = WProd.join (fun i => (D i).probe) := by
  have he := (finite_pi D).mpr h
  symm
  apply Supports.eq_probe
  · rw [supports_pi, WProd.get_join]
    exact fun i => (h i).supports
  · rw [← he.size_sq, LatPi.size_sq_get, WProd.get_join, LatPi.size_sq_get (pi D).probe]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(h i).size_sq]
    exact (le_div_iff₀' zero_lt_two).mp
      ((supports_pi D).mp he.supports i).bound.energy_le

lemma energy_pi (h : ∀ i, (D i).Finite) :
    (pi D).energy = ∑ i, (D i).energy := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  rw [← ((finite_pi D).mpr h).size_sq, probe_pi D h, LatPi.size_sq_get,
    WProd.get_join, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).size_sq

lemma tilt_pi (y : F (LatPi M)) :
    (pi D).tilt y = pi (fun i => (D i).tilt (WProd.get y i)) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) ?_
  intro u hu
  change (pi D).reg u at hu
  rw [d_tilt _ hu, d_pi _ hu, LatPi.pair_get, ← Finset.sum_add_distrib]
  rw [d_pi (fun i => (D i).tilt (WProd.get y i)) hu]
  exact Finset.sum_congr rfl fun i _ => by rw [WProd.get_indic, (D i).d_tilt (hu i)]

/-! ## Central slide -/

lemma simple_central (s : ι → ℝ) : (pi D).Simple (LatPi.central s) := by
  rw [simple_pi]
  intro i
  rw [LatPi.get_central]
  exact (D i).simple_anchor _

lemma spread_central (s : ι → ℝ) :
    (pi D).spread (LatPi.central s) = ∑ i, s i * (D i).d ⊤ := by
  rw [spread_pi_simple D (simple_central D s)]
  simp only [LatPi.get_central, spread_anchor]

lemma simple_slide (hx : (pi D).Simple x) (s : ι → ℝ) :
    (pi D).Simple (LatPi.slide s x) :=
  hx.cadd (simple_central D s)

lemma spread_slide (hx : (pi D).Simple x) (s : ι → ℝ) :
    (pi D).spread (LatPi.slide s x) = (pi D).spread x + (pi D).spread (LatPi.central s) := by
  rw [spread_pi_simple D (simple_slide D hx s), spread_pi_simple D hx, spread_central,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LatPi.get_slide, ((simple_pi D).mp hx i).spread_shift]

lemma tilt_central (s : ι → ℝ) :
    (pi D).tilt (LatPi.central s) = pi (fun i => (D i).shift (s i)) := by
  rw [tilt_pi]
  simp only [LatPi.get_central, tilt_anchor]

lemma obj_tilt_central (hx : (pi D).Simple x) (s : ι → ℝ) :
    ((pi D).tilt (LatPi.central s)).obj (LatPi.slide s x) =
      (pi D).obj x + ((pi D).spread (LatPi.central s) +
        size (LatPi.central (M := M) s) ^ 2 / 2) := by
  rw [obj_tilt _ (simple_slide D hx s).regular, obj, obj, spread_slide D hx,
    LatPi.slide, size_sq_cadd, pair_cadd_right]
  ring

lemma energy_tilt_central (h : (pi D).Finite) (s : ι → ℝ) :
    ((pi D).tilt (LatPi.central s)).energy =
      (pi D).energy + ((pi D).spread (LatPi.central s) +
        size (LatPi.central (M := M) s) ^ 2 / 2) := by
  have h' := (finite_pi D).mp h
  rw [tilt_central, energy_pi _ (fun i => (h' i).shift _), energy_pi D h',
    spread_central, LatPi.size_central_sq, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (D i).energy_shift (h' i) _

lemma energy_pi_center (h : (pi D).Finite) :
    (pi (fun i => (D i).center)).energy =
      (pi D).energy - (∑ i, total (M i) * (D i).mean ^ 2) / 2 := by
  have h' := (finite_pi D).mp h
  rw [energy_pi _ (fun i => (h' i).center), energy_pi D h', Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (D i).energy_center (h' i)

end Pi

end OAI.NumberTheory.BSD.Degree
