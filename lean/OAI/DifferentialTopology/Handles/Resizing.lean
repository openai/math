module

public import OAI.DifferentialTopology.Handles.FramedSurgery
public import OAI.DifferentialTopology.Diffeomorphisms

namespace OAI

@[expose] public section

/-! Resizing. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {n m : ℕ} {k h : I → ℕ} {s t : ℝ}

def rescaleNormal (s : ℝ) (z : attachingChartDomain n m) : attachingChartDomain n m := (z.1, s • z.2)

lemma rescaleNormal_mul (t s) (z : attachingChartDomain n m) :
    rescaleNormal (t*s) z = rescaleNormal t (rescaleNormal s z) := by simp [rescaleNormal, mul_smul]
@[simp] lemma rescaleNormal_one (z : attachingChartDomain n m) : rescaleNormal 1 z = z := by simp [rescaleNormal]

lemma rescaleNormal_inv {s} (d : s ≠ 0) (z : attachingChartDomain n m) :
    rescaleNormal s⁻¹ (rescaleNormal s z) = z := by simp [← rescaleNormal_mul, d]

lemma rescaleNormal_rev {s} (d : s ≠ 0) (z : attachingChartDomain n m) :
    rescaleNormal s (rescaleNormal s⁻¹ z) = z := by simp [← rescaleNormal_mul, d]

@[simp] lemma rescaleNormal_radialCoordinates (s : ℝ) (x : unitEuclideanSphere n) (y : unitEuclideanSphere m) (t : ℝ) :
    rescaleNormal s (radialCoordinates x y t) = radialCoordinates x y (s*t) := by simp [rescaleNormal, radialCoordinates, mul_smul]

lemma rescaleNormal_size (p : 0 ≤ s) (z : attachingChartDomain n m) :
    ‖(rescaleNormal s z).2‖ = s * ‖z.2‖ := by simp [rescaleNormal, norm_smul, abs_of_nonneg p]

lemma smooth_rescaleNormal (s : ℝ) {z : attachingChartDomain n m} :
    SmoothAt (fun p : ℝ × attachingChartDomain n m => rescaleNormal p.1 p.2) (s, z) := by unfold rescaleNormal; fun_prop

lemma rescaleNormal_diffeo (n m : ℕ) (d : s ≠ 0) : IsDiffeomorphism
    (rescaleNormal (n := n) (m := m) s) := by
  refine ⟨fun x => InverseGerms.localDiffeoAt (g := rescaleNormal s⁻¹) ⟨⟨?_,?_,?_⟩,?_⟩,
     ⟨LeftInverse.injective (rescaleNormal_inv d), RightInverse.surjective (rescaleNormal_rev d)⟩⟩
  · exact (smooth_rescaleNormal s).right
  · exact (smooth_rescaleNormal s⁻¹).right
  all_goals apply Eventually.of_forall
  · exact rescaleNormal_inv d
  exact rescaleNormal_rev d

lemma rescaleNormal_small (r : s ∈ Ioc (0 : ℝ) 1) {z : attachingChartDomain n m}
    (w : ‖z.2‖ ≤ 1) : ‖(rescaleNormal s z).2‖ ≤ 1 := by
  rw [rescaleNormal_size r.1.le]
  exact (mul_le_of_le_one_right r.1.le w).trans r.2

lemma inverseScale_mem_unitDisk (r : 0 < s) {z : attachingChartDomain n m}
    (w : ‖z.2‖ ≤ s) : ‖(rescaleNormal s⁻¹ z).2‖ ≤ 1 := by
  rw [rescaleNormal_size (inv_pos.mpr r).le]
  exact (mul_le_mul_of_nonneg_left w (inv_pos.mpr r).le).trans_eq (inv_mul_cancel₀ r.ne')

variable {X Y : Type}
def resized (s : ℝ) (f : AttachingMaps k h X) : AttachingMaps k h X :=
  fun i => f i ∘ rescaleNormal s

lemma resized_mul (s t) (f : AttachingMaps k h X) :
    resized s (resized t f) = resized (t*s) f := by
  funext i x; rw [resized, resized, resized, comp_apply, comp_apply, comp_apply, rescaleNormal_mul]

@[simp] lemma resized_one (f : AttachingMaps k h X) : resized 1 f = f := by
  funext i x; simp [resized]

@[simp] lemma resized_radialCoordinates (s t) (f : AttachingMaps k h X) (i) (x y) :
    resized s f i (radialCoordinates x y t) = f i (radialCoordinates x y (s*t)) := by simp [resized]

@[simp] lemma resized_coreSphere (s) (f : AttachingMaps k h X) : coreSphere (resized s f) = coreSphere f := by
  funext i z; simp [coreSphere, rescaleNormal, resized]

@[simp] lemma resized_coreImages (s) (f : AttachingMaps k h X) : coreImages (resized s f) = coreImages f := by
  simp only [coreImages, resized_coreSphere]

@[simp] lemma resized_openExterior (s) (f : AttachingMaps k h X) : openExterior (resized s f) = openExterior f := by
  simp [openExterior]

variable [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] {R : ℝ}
 {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

/-- Attaching charts defined out to radius R. -/
structure ExtendedAttachingMaps (f : AttachingMaps k h X) (R : ℝ) : Prop where
  diffeoOn : ∀ i, DiffeoOn (f i) {z | ‖z.2‖ ≤ R}
  disjointImages : ∀ {i j : I}
    {z : attachingChartDomain (k i) (h i)} {w : attachingChartDomain (k j) (h j)}, ‖z.2‖ ≤ R → ‖w.2‖ ≤ R →
       f i z = f j w → i = j

lemma AdmissibleAttachingMaps.extended_one (a : AdmissibleAttachingMaps f) :
    ExtendedAttachingMaps f 1 := ⟨a.closedAttachingDomain_diffeoOn, a.index_eq⟩

lemma ExtendedAttachingMaps.admissibleAttachments (a : ExtendedAttachingMaps f 1) :
    AdmissibleAttachingMaps f := by
  refine ⟨fun i => (a.diffeoOn i).localDiffeoAt,?_⟩
  rintro ⟨i, z⟩ ⟨j, w⟩ e
  change f i (attachingCoordinates z) = f j (attachingCoordinates w) at e
  obtain rfl := a.disjointImages (attachingCoordinates_closedAttachingDomain z) (attachingCoordinates_closedAttachingDomain w) e
  obtain rfl := (continuousInjection_attachingCoordinates _ _).injective ((a.diffeoOn _).injOn (attachingCoordinates_closedAttachingDomain z) (attachingCoordinates_closedAttachingDomain w) e)
  rfl

lemma ExtendedAttachingMaps.resize (a : ExtendedAttachingMaps f R) (d : s ∈ Ioc (0 : ℝ) R) :
    AdmissibleAttachingMaps (resized s f) := by
  have t : ∀ i : I, MapsTo (rescaleNormal s) (closedAttachingDomain (k i) (h i)) {z | ‖z.2‖ ≤ R} := by
    intro i z w
    rw [mem_ofPred, rescaleNormal_size d.1.le]
    exact (mul_le_of_le_one_right d.1.le w).trans d.2
  exact ExtendedAttachingMaps.admissibleAttachments ⟨fun i => ((rescaleNormal_diffeo _ _ d.1.ne').diffeoOn _).join (a.diffeoOn _) (t i),
     fun u v => a.disjointImages (t _ u) (t _ v)⟩

lemma resize_extendedAttachingMaps (a : AdmissibleAttachingMaps (resized s f)) (p : 0 < s) :
    ExtendedAttachingMaps f s := by
  rw [show f = resized s⁻¹ (resized s f) by rw [resized_mul, mul_inv_cancel₀ p.ne', resized_one]]
  exact ⟨fun i => ((rescaleNormal_diffeo _ _ (inv_ne_zero p.ne')).diffeoOn _).join (a.closedAttachingDomain_diffeoOn i)
    (fun _ m => inverseScale_mem_unitDisk p m), fun u v => a.index_eq (inverseScale_mem_unitDisk p u) (inverseScale_mem_unitDisk p v)⟩

lemma AdmissibleAttachingMaps.resize (a : AdmissibleAttachingMaps f) (r : s ∈ Ioc (0 : ℝ) 1) :
    AdmissibleAttachingMaps (resized s f) := a.extended_one.resize r

lemma AdmissibleAttachingMaps.admissible_near_one [Finite I] (a : AdmissibleAttachingMaps f) :
    ∀ᶠ s in 𝓝 (1:ℝ), AdmissibleAttachingMaps (resized s f) := by
  have ex : ∀ᶠ s in 𝓝 (1:ℝ), ∀ i, DiffeoOn (resized s f i) (closedAttachingDomain (k i) (h i)) := by
    rw [eventually_all]
    intro i
    obtain ⟨U, o, d, w⟩ := (a.closedAttachingDomain_diffeoOn i).extends_to_open (compact_closedAttachingDomain _ _)
    have : ∀ᶠ s in 𝓝 (1:ℝ), ∀ z ∈ closedAttachingDomain (k i) (h i), rescaleNormal s z ∈ U := by
      apply (compact_closedAttachingDomain _ _).eventually_uniform_on_compact
      intro x m
      exact (smooth_rescaleNormal 1).continuousAt.eventually (o.mem_nhds (by simpa using d m))
    filter_upwards [this, eventually_ne_nhds one_ne_zero] with s hs ss using
      ((rescaleNormal_diffeo _ _ ss).diffeoOn _).join w (hs · ·)
  have dx : ∀ᶠ s in 𝓝 (1:ℝ), ∀ i j,
      ∀ z ∈ closedAttachingDomain (k i) (h i) ×ˢ closedAttachingDomain (k j) (h j),
        resized s f i z.1 = resized s f j z.2 → i = j := by
    simp only [eventually_all (ι := I)]
    intro i j
    apply ((compact_closedAttachingDomain _ _).prod (compact_closedAttachingDomain _ _)).eventually_uniform_on_compact
    rintro ⟨z, w⟩ ⟨sz, sw⟩
    by_cases d : i = j
    · exact Eventually.of_forall (fun _ _ => d)
    suffices e : ∀ᶠ p : ℝ × attachingChartDomain (k i) (h i) × attachingChartDomain (k j) (h j) in
        𝓝 (1, z, w), resized p.1 f i p.2.1 ≠ resized p.1 f j p.2.2 from
      e.mono (fun _ b r => (b r).elim)
    by_contra p
    apply d
    apply a.index_eq sz sw
    push Not at p
    refine tendsto_nhds_unique_of_frequently_eq ?_ ?_ p
    · apply ((a.closedAttachingDomain_diffeoOn i).smoothAt _ sz).continuousAt.tendsto.comp
      conv_rhs => rw [← rescaleNormal_one (z, w).1]
      apply ContinuousAt.tendsto
      unfold rescaleNormal; fun_prop
    · apply ((a.closedAttachingDomain_diffeoOn j).smoothAt _ sw).continuousAt.tendsto.comp
      conv_rhs => rw [← rescaleNormal_one (z, w).2]
      apply ContinuousAt.tendsto
      unfold rescaleNormal; fun_prop
  filter_upwards [ex, dx] with s w t using
    ExtendedAttachingMaps.admissibleAttachments ⟨w, fun {i j z y} u v => t i j (z, y) ⟨u, v⟩⟩

lemma AdmissibleAttachingMaps.exists_extension [Finite I] (a : AdmissibleAttachingMaps f) :
    ∃ s > 1, ExtendedAttachingMaps f s := by
  obtain ⟨s, e, d⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)).and
    (a.admissible_near_one.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, e, resize_extendedAttachingMaps d (lt_trans zero_lt_one e)⟩

lemma FramedSurgery.resize (a : FramedSurgery f g c) (p : s ∈ Ioc (0 : ℝ) 1) :
    FramedSurgery (resized s f) (resized s g) c :=
  ⟨a.sourceAdmissible.resize p, a.targetAdmissible.resize p, by simpa using a.diffeoOn, by simpa using a.exteriorImage, by
    intro i x y r t
    rw [resized_radialCoordinates, resized_radialCoordinates]
    exact a.switchesRadialCoordinates i x y
      ⟨mul_pos p.1 t.1, (mul_le_of_le_one_right p.1.le t.2).trans p.2⟩⟩

end DifferentialTopology.Handles

end

end

end OAI
