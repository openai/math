module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Grid
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Triangle lengths for interpolation in two variables
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

namespace Plane
open MeasureTheory

/-- Upper-right triangle of leg b cut by the line X+Y=d. -/
def triangle (d b : ℝ) : Set (Bool → ℝ) :=
  {x | x false ≤ d ∧ x true ≤ b ∧ d ≤ x false + x true}

lemma triangle_area (d) {b} (hb : 0 ≤ b) : volume.real (triangle d b) = b^2 / 2 := by
  let T := triangle d b
  let L := (fun x => xy (2*d-b) b + -x) ⁻¹' T
  have hT : MeasurableSet T := by
    unfold T triangle
    rw [_root_.Set.ofPred_and,_root_.Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le measurable_const (by fun_prop)))
  have e : volume.real L = volume.real T :=
    congrArg ENNReal.toReal
      (((measurePreserving_add_left volume (xy (2*d-b) b)).comp volume.measurePreserving_neg).measure_preimage
        hT.nullMeasurableSet)
  have sqr : L ∪ T = Icc (xy (d-b) 0) (xy d b) := by
    ext
    simp [L,T,triangle,Pi.le_def]
    grind
  have inter : volume (L ∩ T) = 0 := by
    let c : Clip Bool := ⟨xy 1 1, d⟩
    refine measure_mono_null ?_ (Clip.null_wall (h := c)
      (fun h => one_ne_zero (congrFun h false)))
    intro x
    simp [L,T,triangle,c,dot_xy]
    grind
  have fin : volume (L ∪ T) ≠ ⊤ := sqr ▸ isCompact_Icc.measure_ne_top
  have sum := measureReal_union_add_inter hT
    (ne_top_of_le_ne_top fin (measure_mono subset_union_left))
    (ne_top_of_le_ne_top fin (measure_mono subset_union_right))
  rw [sqr, frac.vol_Icc (by simp [Pi.le_def,hb]),
    show volume.real (L ∩ T) = 0 by simp [measureReal_def, inter], e] at sum
  simp at sum
  change volume.real T = _
  linarith

lemma Lens.corner {P : Plane W} {B R} (l : P.Lens B R)
    {T : Subobject W.room} (ht : T ≤ l.frame) {b d}
    (hf : l.chart.Face T (fun x =>
      (x false ≤ d ∧ x true ≤ b) ∧ d ≤ x false + x true))
    (hb : 0 ≤ b)
    (h : triangle d b ⊆ l.chart.domain) :
    size T = b^2 / 2 * P.density := by
  rw [← inf_eq_left.mpr (show T ≤ l.chart.frame from ht),hf.size_eq]
  rw [frac, show Icc 0 _ ∩ _ = triangle d b from Set.ext fun x => by
    constructor
    · rintro ⟨_, _, ⟨ha,hb⟩,hc⟩; exact ⟨ha,hb,hc⟩
    · intro hx; exact ⟨(h hx).1,h hx, ⟨hx.1,hx.2.1⟩,hx.2.2⟩]
  rw [triangle_area _ hb, frac.vol_Icc (l := 0) (fun i => (l.chart.s.a.pos i).le), Fintype.prod_bool]
  simp only [Pi.zero_apply,sub_zero]
  change _ / (P.y.A * P.x.A) * _ = _
  unfold density; ring

lemma Cool.corner {P : Plane W} (h : P.Cool) (s : Center p)
    {b d} (hb : 0 ≤ b) (hbd : b ≤ d) (hx : d ≤ P.x.A) (hy : d + b ≤ P.y.A) :
    dirDist (P.strip s d b) (P.total 1 d) ≤ b^2 / 2 * P.density := by
  let T := P.strip s d b ⊓ P.initial 1 d
  have le : P.strip s d b ≤ P.total 1 d ⊔ T := by
    refine FM.le_iff.mpr fun {f} hf => ?_
    obtain ⟨ht,hi⟩ := P.chop_spec zero_le_one d f
    exact mem_sup.mpr ⟨_,ht,_,
      mem_inf.mpr ⟨Subobject.sub_mem _ hf (h.strip_chop _ _ _ _ hf),hi⟩, by abel⟩
  refine (dirDist_mono le (sup_le le_rfl le_rfl)).trans ((dirDist_sup_le ..).trans ?_)
  rw [dirDist_self, zero_add]
  let l := h.side s
  refine (dirDist_le_size ..).trans_eq
    (l.corner (d := d) (inf_le_left.trans inf_le_right) ?_ hb ?_)
  · exact ((((l.degX d).inf (l.skinny b)).restrict).inf
      ((l.initial (h.homog s) d).congr (by simp)))
  · rintro x ⟨hu, hv, hw⟩
    exact ((h.valid s 0).domain ..).mpr
      ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith⟩

lemma high_half (P : Plane W) (S R : Rod p) {A d}
    (hf : (P.rect S R).chart.Face A (fun x => d ≤ x false + x true))
    (hd : 0 ≤ d) (hx : d ≤ P.x.A) (hy : d ≤ P.y.A) :
    size (P.box d d ⊓ A) = d^2 / 2 * P.density := by
  let l := P.rect S R
  refine l.corner le_top (((l.degX d).inf (l.degY d)).inf hf) hd ?_
  rintro x ⟨hu,hv,hw⟩
  exact (rect_domain x).mpr ⟨⟨by linarith, by linarith⟩,hu.trans hx,hv.trans hy⟩

end Plane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
