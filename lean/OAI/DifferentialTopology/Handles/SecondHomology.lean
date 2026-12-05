module

public import OAI.AlgebraicTopology.AugmentedSingular.PuncturedEuclidean
public import OAI.DifferentialTopology.Handles.DiskCriterion

namespace OAI

@[expose] public section

/-! Push-forward on reduced H₂. Integer coefficients. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
open AlgebraicTopology AlgebraicTopology.AugmentedComplex AlgebraicTopology.AugmentedSingular
namespace DifferentialTopology.Handles

variable {X Y Z : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]

abbrev reducedH₂ (X : Type) [TopologicalSpace X] := (chain ℤ X).H 3

open Classical in
def inducedMapH₂ (f : X → Y) : reducedH₂ X →ₗ[ℤ] reducedH₂ Y :=
 if v : Continuous f then
   (mapChains (k := ℤ) (⟨f, v⟩ : C(X, Y))).homologyMap 3
 else 0

variable {f g : X → Y} {d : Y → Z}

lemma inducedMapH₂_act (v : Continuous f) : inducedMapH₂ f =
   (mapChains (k := ℤ) (⟨f, v⟩ : C(X, Y))).homologyMap 3 := dite_eq_left v

lemma inducedMapH₂_comp (v : Continuous f) (w : Continuous d) (x : reducedH₂ X) :
   inducedMapH₂ d (inducedMapH₂ f x) = inducedMapH₂ (d ∘ f) x := by
 rw [inducedMapH₂_act v, inducedMapH₂_act w, inducedMapH₂_act (w.comp v)]
 let i := LinearMap.congr_fun (Hom.homologyMap_comp (n := 3)
   (mapChains (k := ℤ) ⟨f, v⟩) (mapChains ⟨d, w⟩)).symm x
 rw [map_comp] at i
 exact i

@[simp] lemma inducedMapH₂_id (x : reducedH₂ X) :
   inducedMapH₂ (id : X → X) x = x := by
 rw [inducedMapH₂_act continuous_id]
 erw [AlgebraicTopology.AugmentedSingular.map_id, Hom.homologyMap_id]
 rfl

lemma inducedMapH₂_homotopicOn
   (e : HomotopicOn f g univ univ) :
   inducedMapH₂ f = inducedMapH₂ g := by
 have v := e.cont
 have u := e.swap.cont
 obtain ⟨a, w⟩ := e
 rw [continuousOn_univ] at v u
 rw [inducedMapH₂_act v, inducedMapH₂_act u]
 apply map_eq_of_homotopic (f := ⟨f, v⟩) (g := ⟨g, u⟩)
 exact ⟨{ toFun := fun z => a (z.1.val, z.2)
          continuous_toFun := w.continuousOn.comp_continuous
             (f := fun z : timeParameter × X => (z.1.val, z.2)) (by fun_prop) (fun z => ⟨z.1.prop, trivial⟩)
          map_zero_left := fun _ => w.initial trivial
          map_one_left := fun _ => w.final trivial }⟩

lemma inducedMapH₂_const (y : Y) :
    inducedMapH₂ (fun _ : X => y) = 0 := by
 apply LinearMap.ext; intro x
 let : Subsingleton (reducedH₂ Unit) := vanishes_iff.mp Suspension.vanishes_unit
 exact (inducedMapH₂_comp (X := X) (continuous_const (y := ()))
      (continuous_const (y := y)) x).symm.trans (by rw [LinearMap.zero_apply, Subsingleton.elim (inducedMapH₂ (fun _ => ()) x) 0, map_zero])

abbrev twoSphere := unitEuclideanSphere 3

def puncturedSpaceEquiv : ContinuousMap.HomotopyEquiv (Punct (0 : euclidean 3)) twoSphere := by
 letI := unitEuclideanSphere_ne (n := 3) (by decide)
 let T := Punct (0 : euclidean 3)
 have v : Continuous (fun x : T => radialDirection x.val) :=
   continuous_iff_continuousAt.mpr fun x =>
    (SmoothAt.radialDirection_smoothAt (x.prop : x.val ≠ 0)).continuousAt.comp continuous_subtype_val.continuousAt
 let r (z : timeParameter × T) := (1-z.1.val) + z.1.val * ‖z.2.val‖
 let g (z : timeParameter × T) : T :=
   ⟨r z • (radialDirection z.2.val).val,
     smul_ne_zero (show r z > 0 from by
       have l := norm_pos_iff.mpr (z.2.prop : z.2.val ≠ 0)
       unfold r
       by_cases w : z.1.val = 0
       · simp [w]
       exact add_pos_of_nonneg_of_pos (by simpa using z.1.prop.2)
            (mul_pos (lt_of_le_of_ne z.1.prop.1 (Ne.symm w)) l)
     ).ne' (unitSphere.ne _)⟩
 refine ⟨⟨_, v⟩, ⟨fun x => ⟨x.val, unitSphere.ne x⟩, by fun_prop⟩,
    ⟨{toFun := g, continuous_toFun :=?_, map_zero_left :=?_, map_one_left :=?_}⟩,?_⟩
 · unfold g
   refine Continuous.subtype_mk ((show Continuous r from by unfold r T Punct; fun_prop).smul
       (continuous_subtype_val.comp (v.comp continuous_snd))) _
 · intro x; simp [g, r]
 · intro x; apply Subtype.ext; simp [g, r, scale_radialDirection]
 · apply Eq.mp _ (ContinuousMap.Homotopic.refl (ContinuousMap.id twoSphere))
   congr
   exact (ContinuousMap.ext (fun x => (radialDirection_at x))).symm

def sphereHomologyEquiv : reducedH₂ twoSphere ≃ₗ[ℤ] ℤ := by
 let q := Suspension.puncturedHomeomorph
   (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph
   (show _ from map_zero ((EuclideanSpace.equiv (Fin 3) ℝ).symm))
 exact Classical.choice ((rankOneAt_iff_of_homotopyEquiv (q.toHomotopyEquiv.trans puncturedSpaceEquiv)).mp Suspension.concentrated_at_origin).rank_one

def sphereGenerator : reducedH₂ twoSphere := sphereHomologyEquiv.symm 1
@[simp] lemma sphereHomologyEquiv_one : sphereHomologyEquiv sphereGenerator = 1 := sphereHomologyEquiv.apply_symm_apply 1

lemma sphereHomologyEquiv_all (x : reducedH₂ twoSphere) :
    sphereHomologyEquiv x • sphereGenerator = x :=
 sphereHomologyEquiv.injective <| by simp

def sphereClass (f : twoSphere → X) : reducedH₂ X := inducedMapH₂ f sphereGenerator
def degree (f : twoSphere → twoSphere) : ℤ := sphereHomologyEquiv (sphereClass f)

lemma sphereClass_all (f : twoSphere → X) (x : reducedH₂ twoSphere) :
    inducedMapH₂ f x = sphereHomologyEquiv x • sphereClass f := by
 unfold sphereClass; rw [← LinearMap.map_smul, sphereHomologyEquiv_all]

lemma sphereClass_join {c : twoSphere → X} (u : Continuous c) (v : Continuous f) :
    inducedMapH₂ f (sphereClass c) = sphereClass (f ∘ c) := inducedMapH₂_comp u v sphereGenerator

lemma sphereClass_degree (g : twoSphere → twoSphere) :
    sphereClass g = degree g • sphereGenerator := (sphereHomologyEquiv_all _).symm

lemma sphereClass_pre {c : twoSphere → twoSphere} {f : twoSphere → X} (u : Continuous f)
    (v : Continuous c) :
   sphereClass (f ∘ c) = degree c • sphereClass f := (sphereClass_join v u).symm.trans (sphereClass_all _ _)

lemma degree_id : degree id = 1 := by rw [degree, sphereClass, inducedMapH₂_id, sphereHomologyEquiv_one]

lemma sphereClass_zero (x : X) : sphereClass
    (fun _ => x) = 0 := by rw [sphereClass, inducedMapH₂_const, LinearMap.zero_apply]

lemma sphereClass_fills {g : twoSphere → X} (w : HasDiskExtension g) : sphereClass g = 0 := by
 obtain ⟨x, u⟩ := w.trivialTransport
 rw [sphereClass, inducedMapH₂_homotopicOn u, inducedMapH₂_const, LinearMap.zero_apply]

end DifferentialTopology.Handles

end

end

end OAI
