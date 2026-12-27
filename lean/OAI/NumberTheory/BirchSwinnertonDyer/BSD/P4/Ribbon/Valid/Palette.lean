module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GuardAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.AddLat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SectorMeasure


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic G Rays Log

namespace Valid
open RankCat MeasureTheory

variable {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) {s : Times}
  {p p' : Nat.Primes} (hp : X.ShortAt p) (hp' : Y.ShortAt p') (k l : ℝ)

private lemma upper (hs : IsSector X.star.face s) :
    rk ((hx.bandPrism hp k l).cut s) ≤ X.brightness C k l * X.beams.real (X.layTime ⁻¹' s) := by
  let f := (hx.bandPrism hp k l).cut s
  let q : _ := (0 : (X.raysBand C p).B k l ⟶ (X.raysBand C p).B k l)
  have e := hx.detect_band hp f q
  rw [rk_zero,zero_add] at e
  refine e.trans (mul_le_mul_of_nonneg_left
    (unsafe_le _ hs (fun _ hy g _ b => ⟨0,?_⟩)) (hx.brightness_nonneg ..))
  exact (hx.bandPrism_trim_empty hy hp _ _ g hs (Set.disjoint_right.mpr b)).trans
    (Limits.comp_zero.symm)

lemma band_volume (hs : IsSector X.star.face s) :
    rk ((hx.bandPrism hp k l).cut s) = X.brightness C k l * X.beams.real (X.layTime ⁻¹' s) := by
  refine (hx.upper hp k l hs).antisymm ?_
  have e := hx.upper hp k l hs.compl
  let P := hx.bandPrism hp k l
  have id : P.cut s ≫ P.cut s = P.cut s := by rw [← P.inter hs hs,Set.inter_self]
  rw [Set.preimage_compl, measureReal_compl (hs.measurableSet.preimage X.measurable_lay),
    mul_sub, ← bWeight_eq hx, weight_eq,
    P.compl hs,P.univ,RankAdd.diff (by simp) id (by simp) (by simp)] at e
  exact (sub_le_sub_iff_left _).mp e

private lemma laidBox (X : Ribbon) (w : ℝ → Set ℝ) :
    X.layTime ⁻¹' X.rootBox w = Set.univ.pi (fun i : X.leaves => w i) := by
  ext x
  constructor
  · intro e i _
    simpa [lay_leaf,lay_root] using e i i.2
  · intro e i hi
    rw [X.lay_leaf _ ⟨i,hi⟩,lay_root,sub_zero]
    exact e ⟨i,hi⟩ trivial

private lemma box_volume {w : ℝ → Set ℝ} (h : ∀ i ∈ X.leaves, (w i).OrdConnected) :
    rk ((hx.bandPrism hp k l).cut (X.rootBox w)) = X.exposure C k l w := by
  rw [band_volume hx hp k l (X.rootBox_shape h).isSector,
    laidBox,
    X.beams_box (fun i => (h i i.2).measurableSet), exposure, ← Finset.prod_attach X.leaves]
  rfl

private lemma slab_volume {i j} (hi : i ∈ X.leaves) (hj : j ∈ X.star.face)
    (ne : i ≠ j) {M : ℝ} (h : ∀ g t, X.star.spoke i g t ≤ M)
    {a b} (le : a ≤ b) :
    rk ((hx.bandPrism hp k l).cut {t | t i - t j ∈ Set.Icc a b}) ≤
      X.flare C k l i * M * (b - a) := by
  rw [band_volume hx hp k l (.Icc (X.mem_leaves.mp hi).1 hj ..), flare,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.beams_slab hi ne le h) (hx.brightness_nonneg ..)

open MeasurableSpace

/- Emitted measure from X on chord coordinates of Z. -/
private def ink (X : Ribbon) (C : Context) (k l : ℝ) (Z : Ribbon) : Measure Z.LeafTimes :=
  ENNReal.ofReal (X.brightness C k l) • X.beams.map (Z.packTime ∘ X.layTime)

private lemma finite_ink (X : Ribbon) (C : Context) (k l : ℝ) (Z : Ribbon) :
    IsFiniteMeasure (ink X C k l Z) := by
  constructor
  rw [ink,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)

private lemma ink_eq {Z : Ribbon} (d : Z.star.face ⊆ X.star.face)
    (hs : IsSector Z.star.face s) :
    ink X C k l Z (Z.layTime ⁻¹' s) =
      ENNReal.ofReal (rk ((hx.bandPrism hp k l).cut s)) := by
  rw [ink,Measure.smul_apply,smul_eq_mul,Measure.map_apply
    (Z.measurable_pack.comp X.measurable_lay) (hs.measurableSet.preimage Z.measurable_lay),
    band_volume hx hp k l (hs.mono d), ENNReal.ofReal_mul (hx.brightness_nonneg ..),
    ofReal_measureReal]
  rw [show (Z.packTime ∘ X.layTime) ⁻¹' (Z.layTime ⁻¹' s) = X.layTime ⁻¹' s from
    Set.ext fun _ => hs.congr_mem (fun _ hi _ hj => Z.lay_sub _ hi hj)]

private lemma ext_box (μ ν : Measure X.LeafTimes) [IsFiniteMeasure μ]
    (h : ∀ w : ℝ → Set ℝ, (∀ i ∈ X.leaves, (w i).OrdConnected) →
      μ (X.layTime ⁻¹' X.rootBox w) = ν (X.layTime ⁻¹' X.rootBox w)) :
    μ = ν := by
  have span : IsCountablySpanning (Set.range (Set.Iic (α:=ℝ))) := by
    refine ⟨fun n => Set.Iic n,fun _ => Set.mem_range_self _,Set.eq_univ_of_forall (fun x => ?_)⟩
    obtain ⟨n,l⟩ := exists_nat_gt x
    exact Set.mem_iUnion.mpr ⟨n,l.le⟩
  refine ext_of_generate_finite _
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Iic ℝ).symm) (fun _ => span)).symm
    (IsPiSystem.pi (fun _ => isPiSystem_Iic)) ?_ ?_
  · rintro _ ⟨w,m,rfl⟩
    simpa [laidBox] using h (fun i => if b : i ∈ X.leaves then w ⟨i,b⟩ else ∅) (fun i b => by
      obtain ⟨_,e⟩ := m ⟨i,b⟩ trivial; rw [dite_eq_left b, ← e]; infer_instance)
  · simpa using h _ (fun _ _ => Set.ordConnected_univ)

lemma photometric (C : Context) : Rays.Photometric C where
  over := by
    intro _ hx p hp k l s
    exact ((hx.prism_guarded s).strict (.finite p) (by simp) (hx.prism_strict hp s)).app
      ((hx.prism_strict hp s).refl k) ((hx.prism_strict hp s).refl l)
  box := by
    intro _ hx p hp k l _ m
    exact box_volume hx hp k l m
  slab := by
    intro _ hx p hp k l _ _ hi hj ne _ m _ _ le
    exact slab_volume hx hp k l hi hj ne m le
  compare := by
    intro X Y hx hy p p' hp hp' k l k' l' d c hc b s hs
    have e : ink Y C k' l' X = ENNReal.ofReal c • ink X C k l X := by
      let := finite_ink Y C k' l' X
      apply ext_box
      intro w m
      have a := (X.rootBox_shape m).isSector
      rw [Measure.smul_apply,smul_eq_mul,ink_eq hy hp' _ _ d a,
        ink_eq hx hp _ _ Finset.Subset.rfl a,b w m,mul_comm _ c,ENNReal.ofReal_mul hc]
    rw [mul_comm]
    apply (ENNReal.ofReal_eq_ofReal_iff (rk_nonneg _) (mul_nonneg hc (rk_nonneg _))).mp
    rw [ENNReal.ofReal_mul hc,← ink_eq hy hp' _ _ d hs,
      ← ink_eq hx hp _ _ Finset.Subset.rfl hs,e,Measure.smul_apply,smul_eq_mul]

end Valid
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
