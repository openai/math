module

public import OAI.DifferentialTopology.Handles.FramingGerms
public import OAI.DifferentialTopology.Handles.MeridianDisks

namespace OAI

@[expose] public section

/-! Annuli and radii. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Slice v=0 over P. -/
def zeroSlice (P : Set ℂ) : Set complexTwoSpace := P ×ˢ {0}
lemma isCompact_zeroSlice {P : Set ℂ} (k : IsCompact P) : IsCompact (zeroSlice P) :=
 k.prod isCompact_singleton

def unitCircleSet : Set ℂ := sphere 0 1
lemma isCompact_unitCircleSet : IsCompact unitCircleSet := isCompact_sphere _ _
@[simp] lemma mem_unitCircleSet {x} : x ∈ unitCircleSet ↔ ‖x‖= 1 := mem_sphere_zero_iff_norm
lemma zeroSlice_unitCircleSet :
    zeroSlice unitCircleSet = attachingCircle := by ext; simp [zeroSlice, attachingCircle_iff]

variable {r s : ℝ} {z : ℂ}

def closedUnitAnnulus (r : ℝ) : Set ℂ := {z | r ≤‖z‖ ∧ ‖z‖ ≤ 1}
def closedDisk (r : ℝ) : Set ℂ := closedBall 0 r

@[simp] lemma closedDisk_mem : z ∈ closedDisk r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff
lemma isCompact_closedDisk (r) : IsCompact (closedDisk r) := isCompact_closedBall ..
lemma closedAnnulus_subset_disk (r) : closedUnitAnnulus r ⊆ closedUnitDisk := fun _ w => mem_closedUnitDisk_iff.mpr w.2
lemma isCompact_closedAnnulus (r) : IsCompact (closedUnitAnnulus r) :=
    isCompact_closedUnitDisk.of_isClosed_subset
 ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
 (closedAnnulus_subset_disk r)

lemma zeroSlice_mono {S T} (h : S ⊆ T) : zeroSlice S ⊆ zeroSlice T := prod_mono h le_rfl
lemma closedAnnulus_mono (h : r ≤ s) : closedUnitAnnulus s ⊆ closedUnitAnnulus r := fun _ m => ⟨h.trans m.1, m.2⟩
lemma unitCircleSet_closedAnnulus (h : r ≤ 1) :
    unitCircleSet ⊆ closedUnitAnnulus r := by intro _ s; rw[mem_unitCircleSet] at s; exact ⟨s ▸ h, s.le⟩

lemma eventually_on_closedAnnulus
   {P:ℂ→Prop}(h:∀x∈unitCircleSet, ∀ᶠz in 𝓝[closedUnitDisk] x,P z):
   ∀ᶠr:ℝ in 𝓝 1,∀z∈closedUnitAnnulus r,P z:=by
 obtain ⟨a, e, c⟩ := Metric.eventually_nhds_iff.mp <|
    isCompact_closedUnitDisk.eventually_forall_fiber continuous_norm.continuousOn
        (fun z _ s => h z (mem_unitCircleSet.mpr s))
 filter_upwards [lt_mem_nhds <| sub_lt_self (1 : ℝ) e] with r i z w
 exact c (show dist ‖z‖ 1 < a by rw[Real.dist_eq, abs_lt]; constructor <;>linarith [w.1, w.2])
       z (mem_closedUnitDisk_iff.mpr w.2) rfl

lemma eventually_zeroSlice_subset
   {U:Set complexTwoSpace} (h:U∈𝓝ˢ attachingCircle):∀ᶠr:ℝ in 𝓝 1,zeroSlice (closedUnitAnnulus r)⊆U:=by
   filter_upwards [eventually_on_closedAnnulus (P := fun z => (z, 0) ∈ U)
     (fun _ m => (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
        (mem_nhdsSet_iff_forall.mp h _ (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp m, rfl⟩)))]
   rintro _ f ⟨x, _⟩ ⟨i, rfl⟩
   exact f x i

def radialScaling (r:ℝ) : complexTwoSpace→L[ℝ] complexTwoSpace:=(r • (1:ℂ→L[ℝ] ℂ)).prodMap 1
lemma radialScaling_eq (u : complexTwoSpace) : radialScaling r u = (r • u.1, u.2) := rfl

lemma radialScaling_iso (a : r ≠ 0) : (radialScaling r).IsInvertible := iso_inj fun _ _ e =>
 let h := congrArg Prod.snd e
 let k := congrArg Prod.fst e
 Prod.ext (smul_right_injective ℂ a k) h
lemma radialScaling_linv (a : r ≠ 0) (u : complexTwoSpace) : radialScaling r⁻¹
    (radialScaling r u) = u := Prod.ext (inv_smul_smul₀ a _) rfl
lemma radialScaling_rinv (a : r ≠ 0) (u : complexTwoSpace) : radialScaling r
    (radialScaling r⁻¹ u) = u := Prod.ext (smul_inv_smul₀ a _) rfl

lemma radialScaling_localDiffeoAt (a:r≠0)(u:complexTwoSpace):LocalDiffeoAt
    (radialScaling r) u:=LocalDiffeoAt.of_iso (by fun_prop)
    (by rw[ContinuousLinearMap.ext (differential_apply_lin (radialScaling r) u)]; exact radialScaling_iso a)

def scaledCircle (r : ℝ) : unitCircle → complexTwoSpace := radialScaling r ∘ circleInPlane
@[simp] lemma scaledCircle_one : scaledCircle 1 = circleInPlane := funext fun _ => Prod.ext (one_smul ℝ _) rfl
lemma scaledCircle_zeroSlice {t : ℝ} (m : t ∈ Icc r 1) (a : 0 ≤ t) (x : unitCircle) :
    scaledCircle t x ∈ zeroSlice (closedUnitAnnulus r) := by
 refine ⟨?_, rfl⟩
 have e :‖t • x.val‖= t := by rw[norm_smul, unitSphere.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg a]
 exact ⟨m.1.trans e.ge, e.le.trans m.2⟩

open AffineMap in
lemma homotopic_scaledCircles {a b : ℝ} {U : Set complexTwoSpace} {K : Set ℝ}
  (c : Convex ℝ K) (i : a ∈ K) (j : b ∈ K) (m :∀ t ∈ K, ∀ x, scaledCircle t x ∈ U) :
  HomotopicOn (scaledCircle a) (scaledCircle b) univ U := by
 apply HomotopicOn.intro (fun z => scaledCircle (lineMap a b z.1) z.2)
 · unfold scaledCircle
   change ContinuousOn (fun z : ℝ × unitCircle => (lineMap a b z.1 • z.2.val, (0 : ℂ))) _
   fun_prop
 · exact fun _ w => m _ (c.mapsTo_lineMap i j w.1) _
 · intro _ _; simp
 intro _ _; simp

lemma HasNullFrameLoop.nullFrameLoop_after_scaling {f : ambientSelfMap} (v : HasNullFrameLoop f)
   (a : 0<r) (i : r ≤ 1) (h :∀ x ∈ zeroSlice (closedUnitAnnulus r), LocalDiffeoAt f x) :
   HasNullFrameLoop (f ∘ radialScaling r) := by
 have s := homotopic_scaledCircles (convex_Icc r (1 : ℝ)) ⟨le_rfl, i⟩ ⟨i, le_rfl⟩
    (fun _ m x => scaledCircle_zeroSlice m (a.le.trans m.1) x)
 have t := s.join (h := differential f)
    (fun x m => (h x m).smoothAt.differential_smooth.continuousAt.continuousWithinAt)
    (S := isomorphismLocus complexTwoSpace complexTwoSpace) (fun x m => (h x m).iso)
 rw[scaledCircle_one] at t
 have e: differential (f∘radialScaling r) ∘ circleInPlane=fun x=>differential f (scaledCircle r x) ∘L radialScaling r:=by
   funext x
   erw[Function.comp_apply, differential_comp (radialScaling_localDiffeoAt a.ne' _).smoothAt
      (h _ (s.maps <|mem_univ x)).smoothAt, ContinuousLinearMap.ext (differential_apply_lin (radialScaling r) _)]
   rfl
 rw [HasNullFrameLoop, e]
 exact (t.null v).composeLinearMap (NullhomotopicIn.take (radialScaling_iso a.ne'))

end DifferentialTopology.Handles

end

end

end OAI
