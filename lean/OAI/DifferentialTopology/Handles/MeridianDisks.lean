module

public import OAI.DifferentialTopology.Handles.RelativeTransversality
public import OAI.DifferentialTopology.Handles.FreeLoops
public import OAI.DifferentialTopology.Handles.PunctureLoops

/-! Disk fillings imply trivial transport along meridians. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

variable {V U K : Set X}
def parametrizeCircle : timeParameter → unitCircle := fun t => circleParam t.val
def circlePath (a : unitCircle → X) : timeParameter → X := a ∘ parametrizeCircle

@[simp] lemma parametrizeCircle_zero : parametrizeCircle 0 = 1 := circleParam_zero
@[simp] lemma parametrizeCircle_one : parametrizeCircle 1 = 1 := circleParam_one
@[fun_prop] lemma continuous_parametrizeCircle : Continuous parametrizeCircle :=
 (continuous_iff_continuousAt.mpr fun x => (smoothAt_circleParam x).continuousAt).comp continuous_subtype_val

theorem parametrizeCircle_surj : Surjective parametrizeCircle := fun w =>
 let ⟨x, h, k⟩ := circleParam_Ico 0 w; ⟨⟨x, h.1, by simpa using h.2.le⟩, k⟩

structure TrivialBoundaryTransport (V : Set X) (a : unitCircle → X) :
    Prop extends ContinuousInto a V where
 trivialTransport : TrivialForAllTransports V (circlePath a)

variable {a b : unitCircle → X}

lemma ContinuousInto.continuousInto_circlePath (h : ContinuousInto a V) : ContinuousInto
    (circlePath a) V := h.precomp continuous_parametrizeCircle

lemma TrivialBoundaryTransport.mono (d : TrivialBoundaryTransport V a) (u : V ⊆ U) :
    TrivialBoundaryTransport U a :=
   ⟨d.toContinuousInto.mono u, fun _ h => d.trivialTransport _ (h.restrict u)⟩

def restrictedFamily (d : ℂ → X) : unitCircle → X := d ∘ Subtype.val

structure SpanningDisk (V : Set X) (a : unitCircle → X) (d : ℂ → X) : Prop where
 continuousOn : ContinuousOn d closedUnitDisk
 mapsTo : MapsTo d closedUnitDisk V
 boundary_eq : restrictedFamily d = a

lemma circle_mem_closedDisk (t : unitCircle) : t.val ∈ closedUnitDisk :=
    mem_closedUnitDisk_iff.mpr (unitSphere.unit t).le

lemma continuousInto_disk_boundary {f : ℂ → X}
  (c : ContinuousOn f closedUnitDisk) (m : MapsTo f closedUnitDisk V) : ContinuousInto (restrictedFamily f) V :=
 ⟨c.comp_continuous continuous_subtype_val circle_mem_closedDisk, fun t => m (circle_mem_closedDisk t)⟩

lemma TrivialBoundaryTransport.of_homotopic
  (q : HomotopicOn a b univ V) (t : TrivialBoundaryTransport V b) : TrivialBoundaryTransport V a := by
 refine ⟨⟨continuousOn_univ.mp q.cont, fun z => q.maps trivial⟩,?_⟩
 intro G _ H h
 obtain ⟨_, _, y⟩ := Quiver.conjugate_of_homotopy h q (p := parametrizeCircle) ⟨continuous_parametrizeCircle, fun _ => trivial⟩ (by simp)
 exact y.trans (by rw [show b ∘ parametrizeCircle = circlePath b from rfl, t.trivialTransport _ h]; simp)

lemma trivialBoundaryTransport_const {x : X} (m : x ∈ V) : TrivialBoundaryTransport V (fun _ => x) :=
 ⟨ContinuousInto.const m, fun _ h => h.const x m⟩

lemma TrivialBoundaryTransport.of_disk_restriction {d : ℂ → X}
  (m : MapsTo d closedUnitDisk V) (c : ContinuousOn d closedUnitDisk) : TrivialBoundaryTransport V (restrictedFamily d) :=
 TrivialBoundaryTransport.of_homotopic (((closedUnitDisk_homotopicOn.swap.join c m).front continuous_subtype_val.continuousOn
      (fun t _ => circle_mem_closedDisk t)))
   (trivialBoundaryTransport_const (m (mem_closedUnitDisk_iff.mpr <| by simp)))

lemma TrivialBoundaryTransport.exists_spanningDisk
    (h : TrivialBoundaryTransport V a) :∃ d, SpanningDisk V a d := by
 classical
 let f : X → V := fun x : X => if i : x ∈ V then ⟨x, i⟩ else ⟨a 1, h.mapsInto _⟩
 have v : ContinuousOn f V := IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (continuousOn_id.congr fun x t => by simp[f, t])
 let t : unitEuclideanSphere 2 → V := f ∘ a ∘ sphereIsometry circleIsometry.symm
 have k : t ∘ planeCircleParam = f ∘ circlePath a :=
    funext fun u => congr_arg (f ∘ a) (sphereIsometry_symm circleIsometry _)
 have s : TrivialForAllTransports univ (t ∘ planeCircleParam) := by
   rw[k]; exact fun _ b => h.trivialTransport _ (b.pullback v (mapsTo_univ ..))
 obtain ⟨g, c, w⟩ := s.hasDiskExtension
    ((h.toContinuousInto.comp v (mapsTo_univ ..)).continuous.comp
        (continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).continuousAt))

 let r : ℂ → unitEuclideanDisk 2 := fun z => if p : z ∈ closedUnitDisk then
    ⟨circleIsometry z, mem_closedBall_zero_iff.mpr (le_of_eq_of_le (circleIsometry.norm_map z) (mem_closedUnitDisk_iff.mp p))⟩ else 0
 have u : ContinuousOn r closedUnitDisk := IsEmbedding.subtypeVal.continuousOn_iff.mpr
    (circleIsometry.continuous.continuousOn.congr fun z i => by simp only [r, dite_eq_left i, comp_apply])
 refine ⟨_, (continuous_subtype_val.comp c).comp_continuousOn u,
    fun z _ => (g (r z)).prop,?_⟩
 funext z; have e := congr_fun w (sphereIsometry circleIsometry z)
 simp only [comp_apply, t, sphereIsometry_symm] at e
 change (g (r z.val)).val = _
 rw[show r z.val = sphereToDisk (sphereIsometry circleIsometry z) by unfold r; rw[dite_eq_left (circle_mem_closedDisk z)]; rfl, e]
 simp [f, h.mapsInto z]

lemma SpanningDisk.trivialBoundaryTransport {g} (x : SpanningDisk V a g) :
    TrivialBoundaryTransport V a :=
    x.boundary_eq ▸ TrivialBoundaryTransport.of_disk_restriction x.mapsTo x.continuousOn

lemma TrivialBoundaryTransport.exists_compact_support (d : TrivialBoundaryTransport V a) :∃ K :
    Set X, IsCompact K ∧ K ⊆ V ∧ TrivialBoundaryTransport K a := by
 obtain ⟨f, x⟩ := d.exists_spanningDisk
 exact ⟨_, isCompact_closedUnitDisk.image_of_continuousOn x.continuousOn, image_subset_iff.mpr x.mapsTo,
     x.boundary_eq ▸ TrivialBoundaryTransport.of_disk_restriction (V := f '' closedUnitDisk) (fun _ i => mem_image_of_mem _ i) x.continuousOn⟩

lemma TrivialBoundaryTransport.map {Y : Type}[TopologicalSpace Y] {f : X → Y} {L : Set Y}
    (d : TrivialBoundaryTransport V a)
  (c : ContinuousOn f V) (m : MapsTo f V L) : TrivialBoundaryTransport L (f ∘ a) :=
  ⟨d.toContinuousInto.comp c m, fun _ g => d.trivialTransport _ (g.pullback c m)⟩

end DifferentialTopology.Handles

end

end

end OAI
