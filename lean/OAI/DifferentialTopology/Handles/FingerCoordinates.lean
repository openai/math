module

public import OAI.DifferentialTopology.Handles.Commutators

/-! Local coordinates for a finger move on two sheets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

section
def fixedCoordinates (p : fingerCoordinates) : coordinatePlane×coordinatePlane :=
    ((p.2.1.1, p.2.2), (p.1, p.2.1.2))

def displacedCoordinates (c : normalThreeSpace → ℝ) (p : fingerCoordinates) :
    coordinatePlane×coordinatePlane := ((p.2.1.1, p.2.1.2), (p.1-c p.2, p.2.2))

lemma fixedCoordinates_iff {p : fingerCoordinates} : (fixedCoordinates p).2 = 0 ↔ p ∈ fixedPanel :=
  ⟨fun e => ⟨congr_arg Prod.fst e, congr_arg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩

lemma displacedCoordinates_iff {c : normalThreeSpace → ℝ} {p : fingerCoordinates} :
    (displacedCoordinates c p).2 = 0 ↔ p ∈ displacedPanel c :=
  ⟨fun e => ⟨sub_eq_zero.mp (congr_arg Prod.fst e), congr_arg Prod.snd e⟩,
    fun e => Prod.ext (sub_eq_zero.mpr e.1) e.2⟩

variable (p : fingerCoordinates)
lemma fixedCoordinates_localDiffeoAt : LocalDiffeoAt fixedCoordinates p :=
  let q := fun z : coordinatePlane×coordinatePlane => (z.2.1, ((z.1.1, z.2.2), z.1.2))
  InverseGerms.localDiffeoAt (g := q)
   ⟨⟨by unfold fixedCoordinates; fun_prop, by unfold q; fun_prop,
     .of_forall fun _ => rfl⟩,.of_forall fun _ => rfl⟩

lemma displacedCoordinates_localDiffeoAt {c : normalThreeSpace → ℝ} (a : SmoothAt c p.2) :
    LocalDiffeoAt (displacedCoordinates c) p := by
  let q := fun z : coordinatePlane×coordinatePlane => (z.2.1+c (z.1, z.2.2), (z.1, z.2.2))
  have : SmoothAt c ((displacedCoordinates c p).1, (displacedCoordinates c p).2.2) := a
  exact InverseGerms.localDiffeoAt (g := q)
   ⟨⟨by unfold displacedCoordinates; fun_prop, by unfold q; fun_prop,
     .of_forall fun _ => by simp[comp_apply, displacedCoordinates, q]⟩,
     .of_forall fun _ => by simp[comp_apply, displacedCoordinates, q]⟩

/-- Choice of the local arrangement of two sheets. -/
structure EndpointCoordinates (d : fingerCoordinates → coordinatePlane×coordinatePlane)
    (Z : Set fingerCoordinates) (e : ℝ) : Prop where
 localDiffeoAt : LocalDiffeoAt d (e, 0)
 plane_iff :∀ p, (d p).2 = 0 ↔ p ∈ Z
 endpoint_iff :∀ t : ℝ, (t, 0) ∈ Z ↔ t = e

lemma fixedCoordinates_endpointCoordinates : EndpointCoordinates fixedCoordinates fixedPanel 0 :=
 ⟨fixedCoordinates_localDiffeoAt _, fun _ => fixedCoordinates_iff, by simp[fixedPanel]⟩

lemma displacedCoordinates_endpointCoordinates : EndpointCoordinates
    (displacedCoordinates (fun _ => 1)) movingPanel 1 :=
 ⟨displacedCoordinates_localDiffeoAt _ (by fun_prop), fun _ => displacedCoordinates_iff,
   by simp [movingPanel]⟩

end

structure EndpointChart (U A : Set X) (g : fingerCoordinates → X) (e : ℝ)
    (Z : Set fingerCoordinates) : Prop where
 localDiffeoAt : LocalDiffeoAt g (e, 0)
 center_mem : g (e, 0) ∈ A
 localModel:∀ᶠp in 𝓝 (e,0), g p∉U ↔ p∈Z
 endpoint_iff :∀ t : ℝ, (t, 0) ∈ Z ↔ t = e

variable {d : fingerCoordinates → coordinatePlane×coordinatePlane} {Z : Set fingerCoordinates} {e : ℝ} {U A : Set X} {x : X}

lemma IsProductPatch.exists_endpointChart (m : IsProductPatch U A)
   (i : x ∈ A) (j : x ∉ U) (p : EndpointCoordinates d Z e) :
   ∃ g, EndpointChart U A g e Z ∧ g (e, 0) = x := by
 obtain ⟨B, C, f, n, rfl⟩ := m
 obtain ⟨⟨z, w⟩, t, rfl⟩ := i
 have u := p.endpoint_iff e
 obtain rfl : w = 0 := (n.zeroSection_iff _ t).mp j
 let x₀ : fingerCoordinates := (e, 0)
 let s := fun y : coordinatePlane×coordinatePlane => ((z-(d x₀).1)+y.1, y.2)
 let M := s ∘ d
 let g := f ∘ M
 have y : M x₀ = (z, 0) := Prod.ext (sub_add_cancel ..) ((p.plane_iff _).2 (u.2 rfl))

 have a : LocalDiffeoAt M x₀ := p.localDiffeoAt.join
    (InverseGerms.localDiffeoAt (g := fun y : coordinatePlane×coordinatePlane => (-(z-(d x₀).1)+y.1, y.2))
     ⟨⟨by unfold s; fun_prop, by fun_prop,
       .of_forall fun _ => by simp only[comp_apply, s, neg_add_cancel_left, id_eq]⟩,
       .of_forall fun _ => by simp only[comp_apply, s, add_neg_cancel_left, id_eq]⟩)
 have b : M x₀ ∈ B ×ˢ C := y.symm ▸ t
 refine ⟨g, ⟨a.join (n.diffeoOn.localDiffeoAt _ b), mem_image_of_mem f b,?_, p.endpoint_iff⟩,
    congr_arg f y⟩
 exact (a.smoothAt.continuousAt.eventually ((n.openBase.prod n.openFiber).eventually_mem b)).mono
     fun _ j => (n.zeroSection_iff _ j).trans (p.plane_iff _)

variable {g h : fingerCoordinates → X}
def arcParam (g : fingerCoordinates → X) : ℝ → X := fun t => g (t, 0)

lemma EndpointChart.thickening (a : EndpointChart U A g e Z) : ThickeningAt g (arcParam g) e :=
  ⟨a.localDiffeoAt,.refl ..⟩

lemma EndpointChart.eventually_outside_iff_endpoint (a : EndpointChart U A g e Z) :
 ∀ᶠt in 𝓝 e, arcParam g t∉U↔t=e:=
 ((show ContinuousAt (fun t : ℝ => (t, (0 : normalThreeSpace))) e from by fun_prop).eventually a.localModel).mono
   fun _ i => i.trans (a.endpoint_iff _)

lemma EndpointChart.of_eventuallyEq (a:EndpointChart U A g e Z)(y:h=ᶠ[𝓝 (e,0)]g):
    EndpointChart U A h e Z :=
 ⟨a.localDiffeoAt.congrNear y, y.self_of_nhds.symm ▸ a.center_mem, (a.localModel.and y).mono
   fun _ ⟨i, c⟩ => c.symm ▸ i, a.endpoint_iff⟩

def negateOperator : normalThreeSpace→L[ℝ] normalThreeSpace:=(-1:ℝ)•1
lemma negateOperator_neg : negateOperator.det<0 := by
 change (LinearMap.det ((-1:ℝ) • 1:normalThreeSpace →ₗ[ℝ] normalThreeSpace))<0
 norm_num [LinearMap.det_smul, normalThreeSpace, coordinatePlane]

lemma EndpointChart.tilt_terminal_chart
    {M:normalThreeSpace→L[ℝ] normalThreeSpace}(a:EndpointChart U A g 1 movingPanel)
 (i : M ∈ ({1, negateOperator} : Set _)) :
 EndpointChart U A (changeNormalFrame g (fun _ => M)) 1 movingPanel := by
  rcases i with rfl|i
  · simpa [changeNormalFrame]
  obtain rfl : M = negateOperator := i
  have t := a.thickening.tilt (M := fun _ => negateOperator) (by fun_prop) (iso_det.mpr negateOperator_neg.ne)
  refine ⟨t.localDiffeoAt, by rw[t.apply_zero]; exact a.center_mem,?_, a.endpoint_iff⟩
  have n : Tendsto (fun v : fingerCoordinates => (v.1, negateOperator v.2)) (𝓝 (1, 0)) (𝓝 (1, 0)) :=
     by simpa using (show Continuous (fun v : fingerCoordinates => (v.1, negateOperator v.2)) from by fun_prop).tendsto (1, 0)
  exact (n.eventually a.localModel).mono fun _ r =>
     r.trans (by simp[movingPanel, negateOperator])

end DifferentialTopology.Handles

end

end

end OAI
