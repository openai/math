module

public import OAI.DifferentialTopology.Handles.Annuli
public import OAI.DifferentialTopology.Handles.RelativeTransversality
public import Mathlib.LinearAlgebra.Complex.Determinant

/-! Completion of a framed disk relative to an annular collar. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma detSign_conj : detSign Complex.conjCLE.toContinuousLinearMap = -1 := by
 apply detSign_minus
 change Complex.conjAe.toLinearEquiv.toLinearMap.det < 0
 simp
lemma exists_plane_isomorphism_of_sign (x:ℤˣ):∃M: ℂ →L[ℝ] ℂ, M.IsInvertible ∧ detSign M=x:=by
 rcases Int.units_eq_one_or x with e|e
 · exact ⟨_, iso_one _, by rw[detSign_one, e]⟩
 exact ⟨_, ContinuousLinearMap.isInvertible_equiv, e ▸ detSign_conj⟩

variable {f : ambientSelfMap} {V : Set complexTwoSpace}
structure FramedDisk (f : ambientSelfMap) (V : Set complexTwoSpace) : Prop where
 localDiffeoAt :∀ z ∈ zeroSlice closedUnitDisk, LocalDiffeoAt f z
 image :∀ z,‖z‖<1 → diskMap f z ∈ V

lemma FramedDisk.thickening (a : FramedDisk f V) {x} (h : x ∈ closedUnitDisk) : ThickeningAt f
    (diskMap f) x :=
  ⟨a.localDiffeoAt _ ⟨h, rfl⟩,.rfl⟩
lemma FramedDisk.nullFrameLoop (a : FramedDisk f V) : HasNullFrameLoop f :=
 null_differential (U := zeroSlice closedUnitDisk)
    ((NullhomotopicIn.join (p := fun t : ℂ => (t, 0))
      ((NullhomotopicIn.to closedUnitDisk_homotopicOn.swap (mem_closedUnitDisk_iff.mpr <| by simp)).front
         (p := Subtype.val) continuous_subtype_val.continuousOn (J := univ) (fun _ _ => circle_mem_closedDisk _))
      (by fun_prop) (fun _ w => ⟨w, rfl⟩))) a.localDiffeoAt

lemma exists_thickening_with_sign {f : ℂ → complexTwoSpace}
    (a :∀ x ∈ closedUnitDisk, ImmersionAt f x) {p : ℂ} (u : p ∈ closedUnitDisk) (s : ℤˣ) :
 ∃ d : ambientSelfMap, (∀ x ∈ closedUnitDisk, ThickeningAt d f x) ∧ detSign (differential d (p, 0)) = s := by
 obtain ⟨d, i⟩ := exists_thickening_of_immersion a
 obtain ⟨m, h, b⟩ := exists_plane_isomorphism_of_sign (s * detSign (differential d (p, 0)))
 let w := changeNormalFrame d (fun _ => m)
 have z :∀ x ∈ closedUnitDisk, ThickeningAt w f x := fun x e => (i x e).tilt (by fun_prop) h
 refine ⟨_, z,?_⟩
 have pv := orientationSign_frameTransition (.std complexTwoSpace) (.std complexTwoSpace) (z p u) (i p u)
 erw [orientationSign_flat (z p u).localDiffeoAt, orientationSign_flat (i p u).localDiffeoAt, (i p u).frameTransition_changeNormalFrame _, b,
     mul_left_comm, Int.units_mul_self, mul_one] at pv
 exact pv

lemma exists_framed_disk_in (o : IsOpen V)
    (m : DiffeoOn f attachingCircle) (q : HasNullFrameLoop f)
    (p : TrivialBoundaryTransport V (f ∘ circleInPlane)) :
   ∃g,f=ᶠ[𝓝ˢ attachingCircle]g ∧ (∀z∈zeroSlice closedUnitDisk,LocalDiffeoAt g z ∧ g z∈V):=by
 obtain ⟨d, a⟩ := p.exists_spanningDisk
 have dck {x : ℂ} (u : x ∈ unitCircleSet) : (x, (0 : ℂ)) ∈ attachingCircle := zeroSlice_unitCircleSet ▸ (show _ ∈ zeroSlice unitCircleSet from ⟨u, rfl⟩)
 have i : GenericImmersion (diskMap f) unitCircleSet V :=
   ⟨fun _ x => (show ThickeningAt f (diskMap f) _ from
        ⟨m.localDiffeoAt _ (zeroSlice_unitCircleSet ▸ (show _ ∈ zeroSlice unitCircleSet from ⟨x, rfl⟩)),.rfl⟩).immersionAt,
    fun x u y v k _ h => False.elim (k <| Prod.mk.inj (m.injOn (dck u) (dck v) h)|>.1)⟩
 have v : EqOn (diskMap f) d (unitCircleSet ∩ closedUnitDisk) := fun x w => (congrFun a.boundary_eq ⟨x, w.1⟩).symm
 obtain ⟨j, ⟨b, c⟩, r⟩ := ((frequently_genericImmersion isCompact_closedUnitDisk isCompact_unitCircleSet a.continuousOn localDim_complex i v).and_eventually
     (compactOpenNhds_open isCompact_closedUnitDisk (.refl _) o a.mapsTo)).exists
 obtain ⟨t, h, z⟩ := exists_thickening_with_sign c.immersionAt (circle_mem_closedDisk 1) (detSign (differential f (circleInPlane 1)))
 have l : FramedDisk t V := ⟨fun x w => by rcases x with ⟨u, v⟩; rcases w with ⟨y, rfl⟩; exact (h _ y).localDiffeoAt,
    fun u e => by rw [diskMap, (h _ (mem_closedUnitDisk_iff.mpr e.le)).apply_zero]; exact r (mem_closedUnitDisk_iff.mpr e.le)⟩

 have g :∀ z ∈ zeroSlice closedUnitDisk, t z ∈ V := by
   rintro ⟨x, _⟩ ⟨u, rfl⟩
   exact (h x u).apply_zero ▸ r u
 have n : attachingCircle ⊆ zeroSlice closedUnitDisk := zeroSlice_unitCircleSet ▸ zeroSlice_mono (fun _ i => mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp i).le)
 have s : EqOn f t attachingCircle := by
   rintro _ ⟨x, rfl⟩
   exact ((h _ (circle_mem_closedDisk x)).apply_zero.trans (b.eqOn x.prop)).symm
 obtain ⟨e, y, _, w⟩ := (HasNullFrameLoop.ambientIsotopy_of_frame_condition m (fun _ m => l.localDiffeoAt _ (n m)) q l.nullFrameLoop
    (o.mem_nhdsSet.mpr <| Set.mapsTo_iff_image_subset.symm.mpr fun _ m => s m ▸ g _ (n m))
    s z.symm).swap
 exact ⟨_, w.symm, fun x u => ⟨(l.localDiffeoAt _ u).join (y.localDiffeoAt _), y.mapsTo_support (g x u)⟩⟩

variable {r : ℝ}
lemma localDiffeoAt_rescaled (f : ambientSelfMap) (a : 0<r)
    (h :∀ x ∈ zeroSlice closedUnitDisk, LocalDiffeoAt f x ∧ f x ∈ V) :
    ∀ x ∈ zeroSlice (closedDisk r), LocalDiffeoAt (f ∘ radialScaling r⁻¹) x ∧ (f ∘ radialScaling r⁻¹) x ∈ V := by
 rintro ⟨x, _⟩ ⟨i, rfl⟩
 have w : r⁻¹ • x ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr a)]
    simpa [a.ne'] using mul_le_mul_of_nonneg_left (closedDisk_mem.mp i) (inv_pos.mpr a).le)
 have j : radialScaling r⁻¹ (x, 0) ∈ zeroSlice closedUnitDisk := ⟨w, rfl⟩
 exact ⟨(radialScaling_localDiffeoAt (inv_ne_zero a.ne') _).join (h _ j).1, (h _ j).2⟩

/-- Fill with the prescribed framing, keeping collar. -/
lemma framedDisk_fill
   (o : IsOpen V) (a : 0<r) (p : r ≤ 1)
   (m : DiffeoOn f (zeroSlice (closedUnitAnnulus r))) (q : HasNullFrameLoop f)
   (w :∀ x ∈ closedUnitAnnulus r,‖x‖<1 → diskMap f x ∈ V)
   (t : TrivialBoundaryTransport V (f ∘ scaledCircle r)) :
   ∃g,FramedDisk g V ∧ f=ᶠ[𝓝ˢ (zeroSlice (closedUnitAnnulus r))] g:=by
 have h : MapsTo (radialScaling r) attachingCircle (zeroSlice (closedUnitAnnulus r)) := by
    rintro _ ⟨x, rfl⟩; exact scaledCircle_zeroSlice ⟨le_rfl, p⟩ a.le _

 have b : DiffeoOn (radialScaling r) attachingCircle := ⟨fun _ _ => radialScaling_localDiffeoAt a.ne' _, (radialScaling_iso a.ne').injective.injOn⟩
 obtain ⟨d, i, s⟩ := exists_framed_disk_in o (b.join m h) (q.nullFrameLoop_after_scaling a p m.localDiffeoAt) t
 have j :
    ∀x∈zeroSlice (closedUnitAnnulus r) ∩ zeroSlice (closedDisk r), f=ᶠ[𝓝 x] d ∘ radialScaling r⁻¹:=by
   rintro z ⟨u, v⟩
   have l : radialScaling r⁻¹ z ∈ attachingCircle := attachingCircle_iff.mpr <|
     ⟨(by simp [radialScaling_eq, abs_of_pos a,
          le_antisymm (closedDisk_mem.mp v.1) u.1.1, a.ne']), v.2⟩
   filter_upwards[(radialScaling r⁻¹).continuous.continuousAt.eventually (i.filter_mono (nhds_le_nhdsSet l))]
      with x e using by simpa only [Function.comp_apply, radialScaling_rinv a.ne'] using e
 obtain ⟨g, x, y⟩ := glue_germs (isCompact_zeroSlice (isCompact_closedAnnulus _)) (isCompact_zeroSlice (isCompact_closedDisk _)) j
 have z :∀ v ∈ zeroSlice closedUnitDisk, LocalDiffeoAt g v ∧ (‖v.1‖<1 → g v ∈ V) := by
   rintro ⟨z, _⟩ ⟨u, rfl⟩
   rcases le_total r ‖z‖ with e|e

   · have r1 : z ∈ closedUnitAnnulus r := ⟨e, mem_closedUnitDisk_iff.mp u⟩
     have r2 : (z, 0) ∈ zeroSlice (closedUnitAnnulus r) := ⟨r1, rfl⟩
     have g1 := x.filter_mono <|nhds_le_nhdsSet r2
     exact ⟨(m.localDiffeoAt _ r2).congrNear g1, fun v => g1.eq_of_nhds ▸ w z r1 v⟩
   have r1 : (z, 0) ∈ zeroSlice (closedDisk r) := ⟨closedDisk_mem.mpr e, rfl⟩
   have g2 := y.filter_mono <|nhds_le_nhdsSet r1
   have r2 := localDiffeoAt_rescaled d a s _ r1
   exact ⟨r2.1.congrNear g2, fun _ => g2.eq_of_nhds ▸ r2.2⟩
 exact ⟨g, ⟨fun y w => (z y w).1, fun t u => (z (t, 0) ⟨mem_closedUnitDisk_iff.mpr u.le, rfl⟩).2 u⟩, x.symm⟩

end DifferentialTopology.Handles

end

end

end OAI
