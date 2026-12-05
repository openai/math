module

public import OAI.DifferentialTopology.PerturbTwoMaps

/-! Generic perturbations avoiding triple coincidences. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z W S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

variable (f : S×X → W) (g : S×Y → W) (h : S×Z → W)
    (s : S) (x : X) (y : Y) (z : Z)

/-- Arbitrary movement of the first of three, fixing other two. -/
def ParameterSubmersion : Prop :=∀ v ∈ tangentSpace (f (s, x)),
    ∃ q,
       differential (fun t => f (t, x)) s q = v ∧
       differential (fun t => g (t, y)) s q = 0 ∧
       differential (fun t => h (t, z)) s q = 0

def firstPair (p : S×X×Y×Z) := (f (p.1, p.2.1), g (p.1, p.2.2.1))

def secondPair (p : S×X×Y×Z) := (g (p.1, p.2.2.1), h (p.1, p.2.2.2))

lemma tangentProjection_applied (x : X×Y) (v : Ambient (X×Y)) : tangentProjection x v =
    (tangentProjection x.1 v.1, tangentProjection x.2 v.2) := by rw [tangentProjection_split]; rfl

variable {f g h s x y z}

lemma transverse_triple_family
    (a : SmoothAt f (s, x)) (b : SmoothAt g (s, y)) (d : SmoothAt h (s, z))
    (c : TransverseAt (fun u => g (s, u)) (fun v => h (s, v)) y z)
    (n : ParameterSubmersion f g h s x y z)
    (e : f (s, x) = g (s, y)) :
    TransverseCoincidence (firstPair f g) (secondPair g h) (s, x, y, z) := by
 refine ⟨Prod.ext e c.sameImage, by unfold firstPair; fun_prop, by unfold secondPair; fun_prop,?_⟩
 rintro ⟨v, w⟩ m
 obtain ⟨V, D⟩ := tangentSpace_split.mp m
 obtain ⟨u, t, i⟩ := c.spansTangent w D
 obtain ⟨q, j, k, l⟩ := n _ (add_mem V (e.symm ▸ c.smoothLeft.differential_mem_tangentSpace u))
 use (q, 0, u, t)
 unfold firstPair secondPair
 simp only [differentialProc]
 simp only [differential_apply_sum a, differential_apply_sum b, differential_apply_sum d, tangentProjection_applied, tangentProjection_tangentProjection]
 rw [tangentProjection_applied (x, y, z)]
 simp only [tangentProjection_applied (y, z)]
 simp [a.left.differential_project, b.left.differential_project, b.right.differential_project, d.left.differential_project, d.right.differential_project, j, k, l, i]

lemma triple_point_exclusion (f : S×X → W) (g : S×Y → W) (h : S×Z → W) :
    ∀ᶠs in genericParameters S,∀x:X,∀y:Y,∀z:Z,
        SmoothAt f (s, x) → SmoothAt g (s, y) → SmoothAt h (s, z) →
        TransverseAt (fun u => g (s, u)) (fun v => h (s, v)) y z →
        ParameterSubmersion f g h s x y z →
        localDim x+localDim y+localDim z < 2*localDim (f (s, x)) →
        f (s, x) ≠ g (s, y) := by
 filter_upwards[transverseCoincidence_strict (firstPair (Z := Z) f g) (secondPair g h)] with s A x y z a b d c n m e
 apply A (x, y, z) _ (transverse_triple_family a b d c n e)
 change localDim (x, y, z)<localDim (f (s, x), g (s, y))
 simpa only [localDim_split, two_mul,←e,←add_assoc] using m

variable {n:X→S→L[ℝ] Ambient W} (f:X→W)(d:PerturbationFamily n)(b:X→ℝ)
include d in
lemma genericParameters_triples :
    ∀ᶠs in genericParameters S,∀x y z:X,
      RegularPerturbation f n b s x → RegularPerturbation f n b s y → RegularPerturbation f n b s z →
      localDim x+localDim y+localDim z < 2*localDim (perturbedMap f n b s x) →
      b x ≠ 0 → x ≠ y → x ≠ z →
      TransverseAt (perturbedMap f n b s) (perturbedMap f n b s) y z →
      perturbedMap f n b s x ≠ perturbedMap f n b s y := by
 let p := perturbation f n b
 filter_upwards[triple_point_exclusion p p p] with s A x y z i j k h r u v c
 apply A _ _ _ i.smoothAt j.smoothAt k.smoothAt c _ h
 intro w m
 obtain ⟨q, t, e, l⟩ := i.exists_direction_at_three_points d r m y z
 exact ⟨q, t, j.trivialTransport (e u), k.trivialTransport (l v)⟩

include d in
lemma genericParameters_triple_transverse (g : Z → W) :
    ∀ᶠs in genericParameters S,∀x y:X,∀z:Z,
      RegularPerturbation f n b s x → RegularPerturbation f n b s y →
      localDim x+localDim y+localDim z < 2*localDim (perturbedMap f n b s x) →
      b x ≠ 0 → x ≠ y →
      TransverseAt (perturbedMap f n b s) g y z →
      perturbedMap f n b s x ≠ perturbedMap f n b s y := by
 let p := perturbation f n b
 filter_upwards[triple_point_exclusion p p (g ∘ Prod.snd)] with s A x y z i j h r u c
 apply A _ _ _ i.smoothAt j.smoothAt ((SmoothAt.snd _).thenComp c.smoothRight) c _ h
 intro w m
 obtain ⟨q, t, e, _⟩ := i.exists_direction_at_three_points d r m y x
 exact ⟨q, t, j.trivialTransport (e u), differential_apply_const s (g z) q⟩

end DifferentialTopology

end

end

end OAI
