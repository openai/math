module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
public import Mathlib.MeasureTheory.Constructions.Pi
public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-!
# Representatives of space integrals

`RepOn.spaceIntegral`: if the raw functions are continuous with support of
at most polynomial radius, we can take their ordinary (Lebesgue) integrals
as a representative. `spaceIntegral_represents_v` is a variant with raw functions
on Euclidean space rather than with the maximum norm.

Proof: slice with classical Fubini, represent the inner integrals by
induction on dimension, identify the outer integral with a `ci`.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public section
namespace SpatialIntegral

open Set Filter _root_.MeasureTheory

variable {d : ℕ}

section real

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {g : (Fin (d+1) → ℝ) → B}

private theorem fubini_cons (hc : Continuous g)
    {r s : ℝ} (hs : ∀ x, r < ‖x‖ → g x = 0) (h : r < s) (hp : 0 ≤ s) :
    IntervalIntegrable (fun t ↦ ∫ x, g (Fin.cons t x)) volume (-s) s ∧
    ((∫ t in -s..s, ∫ x, g (Fin.cons t x)) = ∫ x, g x) := by
  have hb : BoundedSupport g := ⟨_, hs⟩
  have hi : Integrable g :=
    hc.integrable_of_hasCompactSupport hb.isBounded.isCompact_closure
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove _ _).symm
  have ee (p) : e p = Fin.cons p.1 p.2 := by
    simp [e, Fin.consEquiv]
  have he' := (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  constructor
  · apply Integrable.intervalIntegrable
    simpa only [Function.comp_apply, ee] using he'.integral_prod_left
  · rw [intervalIntegral.integral_of_le (neg_le_self hp),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← he.integral_comp' g]
      simpa only [Function.comp_apply, ee] using (integral_prod _ he').symm
    · intro t ht
      have ht' : s ≤ ‖t‖ := by
        rw [Real.norm_eq_abs]
        exact le_of_not_gt fun h' ↦ ht ⟨(abs_lt.mp h').1, (abs_lt.mp h').2.le⟩
      have hz (x) : g (Fin.cons t x) = 0 := by
        apply hs
        rw [norm_fin_cons]
        exact h.trans_le (ht'.trans (le_max_left ..))
      simp [hz]

end real

variable [Scale] {Y : Type} {F : ℕ → Type} [Model Y F]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F]
variable {f : AsymptoticVector d → Y} {g : ∀ i, (Fin d → ℝ) → F i} {r : RepresentativeSequence ℝ}

theorem RepOn.spaceable (hg : RepOn g f univ)
    (hr : PolyGrowth r) (hs : Ev i, ∀ x, r i < ‖x‖ → g i x = 0) :
    Spaceable f := by
  obtain ⟨R, hR⟩ := (poly_iff_represents (X := 𝓡)).mp hr
  refine ⟨⟨g, hg⟩, ‖R‖, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_represents x
  apply (hg trivial ha).eq
  apply Represents.zero.congr
  have hu : Ev i, ¬‖a i‖ ≤ r i :=
    Ultrafilter.eventually_not.mpr fun h ↦ hx.not_ge (ha.norm_le_of_ev hR h)
  filter_upwards [hs, hu] with i hi hi'
  exact (hi _ (lt_of_not_ge hi')).symm

variable [∀ i, CompleteSpace (F i)]

theorem Rep.fin_cons {t : RepresentativeSequence ℝ} {a : 𝓡}
    {x : RepresentativeSequence (Fin d → ℝ)} {b : AsymptoticVector d}
    (ht : Represents t a) (hx : Represents x b) :
    Represents (fun i ↦ Fin.cons (t i) (x i)) (Fin.cons a b : AsymptoticVector (d+1)) := by
  intro j
  cases j using Fin.cases <;> simp [*, hx _]

theorem RepOn.spaceIntegral (hg : RepOn g f univ)
    (hr : PolyGrowth r) (hs : Ev i, ∀ x, r i < ‖x‖ → g i x = 0)
    (hc : Ev i, Continuous (g i)) :
    Represents (fun i ↦ ∫ x, g i x) (spaceIntegral f) := by
  induction d with
  | zero =>
    obtain ⟨s, h⟩ := (RepOn.spaceable hg hr hs).eventually_eq.exists
    rw [h, cubeIntegral]
    exact (hg trivial Represents.zero).congr (Eventually.of_forall fun i ↦ by
      rw [volume_pi, Measure.pi_of_empty _ 0, integral_dirac])
  | succ d ih =>
    obtain ⟨R, hR⟩ := (poly_iff_represents (X := 𝓡)).mp hr
    obtain ⟨s, h, hp, hlt⟩ := ((RepOn.spaceable hg hr hs).eventually_cons.and
      ((eventually_gt_atTop 0).and (eventually_gt_atTop R))).exists
    obtain ⟨S, hS⟩ := exists_represents s
    have hslice : RepOn (fun i t ↦ ∫ x, g i (Fin.cons t x))
        (fun t ↦ SpatialIntegral.spaceIntegral (fun x ↦ f (Fin.cons t x))) (uIcc (-s) s) := by
      intro a t _ ht
      refine ih (fun _ _ _ hx ↦ hg trivial (Rep.fin_cons ht hx)) ?_ ?_
      · filter_upwards [hs] with i hs x hx
        apply hs
        rw [norm_fin_cons]
        exact hx.trans_le (le_max_right ..)
      · filter_upwards [hc] with i hc
        exact hc.comp (by fun_prop)
    have hf := (hc.and (hs.and ((hR.lt hS hlt).and (Represents.zero.lt hS hp)))).mono
      fun i h ↦ fubini_cons h.1 h.2.1 h.2.2.1 h.2.2.2.le
    rw [h]
    exact (hslice.intervalIntegral_of_integrable hS.neg hS
      (hf.mono fun _ h ↦ h.1)).congr (hf.mono fun _ h ↦ h.2)

/-- Euclidean version. -/
theorem spaceIntegral_represents_v {f : AsymptoticVector d → Y}
    {g : ∀ i, V d → F i} {r : RepresentativeSequence ℝ}
    (hg : ∀ x z, VRep x z → Represents (fun i ↦ g i (x i)) (f z))
    (hr : PolyGrowth r) (hs : Ev i, ∀ x, r i < ‖x‖ → g i x = 0)
    (hc : Ev i, Continuous (g i)) :
    Represents (fun i ↦ ∫ x, g i x) (spaceIntegral f) := by
  have hu : RepOn (fun i x ↦ g i (.toLp _ x)) f Set.univ := fun _ _ _ hx ↦ hg _ _ hx
  apply Represents.congr (RepOn.spaceIntegral hu hr ?_ (hc.mono fun i h ↦ h.comp (by fun_prop)))
  · exact Eventually.of_forall fun i ↦
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm.integral_comp' (g i)
  · refine hs.mono fun i h x hx ↦ h _ (hx.trans_le ?_)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ PiLp.norm_apply_le (.toLp 2 x) j

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
