module

public import OAI.Analysis.Nonarchimedean.IsometricRingEquiv
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Extension of contractive ring homomorphisms

Extensions across completions and dense subrings. Also instances of
`IsUltrametricDist` and `NormOneClass` for completions.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nonarchimedean.ContractiveHom
open UniformSpace

instance {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsUltrametricDist (Completion X) where
  dist_triangle_max x y z := by
    induction x, y, z using Completion.induction_on₃ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y z => simpa only [Completion.dist_eq] using IsUltrametricDist.dist_triangle_max x y z

instance {R : Type*} [SeminormedRing R] [NormOneClass R] :
    NormOneClass (Completion R) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

instance {R : Type*} [SeminormedRing R] [NormOneLeOne R] :
    NormOneLeOne (Completion R) where
  norm_one_le := by rw [← Completion.coe_one, Completion.norm_coe]; exact norm_one_le

variable {R S T : Type*} [SeminormedRing R] [SeminormedRing S] [NormedRing T]

theorem ext_of_denseRange (i : R →+*₁ S) (hi : DenseRange i)
    {f g : S →+*₁ T} (h : ∀ x, f (i x) = g (i x)) : f = g :=
  DFunLike.coe_injective (hi.equalizer f.continuous g.continuous (funext h))

/-- Canonical homomorphism to the completion. -/
def toCompletion (R : Type*) [SeminormedRing R] : R →+*₁ Completion R :=
  ⟨Completion.coeRingHom, fun x => (Completion.norm_coe x).le⟩

@[simp] theorem toCompletion_apply (x : R) : toCompletion R x = x := rfl

theorem isometry_toCompletion : Isometry (toCompletion R) :=
  Isometry.of_dist_eq Completion.dist_eq

theorem denseRange_toCompletion : DenseRange (toCompletion R) :=
  Completion.denseRange_coe

theorem completion_ext {f g : Completion R →+*₁ T} (h : ∀ x : R, f x = g x) : f = g :=
  ext_of_denseRange (toCompletion R) denseRange_toCompletion h

variable [CompleteSpace T]

/-- Extension to the completion. -/
def extension (f : R →+*₁ T) : Completion R →+*₁ T := by
  let g := Completion.extensionHom f.toRingHom f.continuous
  have hg : LipschitzWith 1 g := f.lipschitz.completion_extension
  exact ⟨g, fun x => by simpa using hg.dist_le_mul x 0⟩

@[simp] theorem extension_coe (f : R →+*₁ T) (x : R) : f.extension x = f x :=
  Completion.extension_coe f.lipschitz.uniformContinuous x

theorem isometry_extension {f : R →+*₁ T} (hf : Isometry f) : Isometry f.extension :=
  hf.completion_extension

/-- Homomorphism on completions. -/
def completion (f : R →+*₁ S) : Completion R →+*₁ Completion S :=
  ((toCompletion S).comp f).extension

@[simp] theorem completion_coe (f : R →+*₁ S) (x : R) : f.completion x = f x :=
  extension_coe ((toCompletion S).comp f) x

theorem isometry_completion {f : R →+*₁ S} (hf : Isometry f) : Isometry f.completion :=
  isometry_extension (f := (toCompletion S).comp f) (isometry_toCompletion.comp hf)

theorem denseRange_completion {f : R →+*₁ S} (hf : DenseRange f) : DenseRange f.completion := by
  apply DenseRange.of_comp (g := toCompletion R)
  have h : f.completion ∘ toCompletion R = toCompletion S ∘ f :=
    funext f.completion_coe
  rw [h]
  exact denseRange_toCompletion.comp hf (toCompletion S).continuous

/-- Equivalence on completions induced by an isometric homomorphism with dense range. -/
def completionEquiv (i : R →+*₁ S) (hi : Isometry i) (hd : DenseRange i) :
    Completion R ≃+*₁ Completion S := by
  have hm := isometry_completion hi
  have hs : Function.Surjective i.completion := by
    intro y
    have h := denseRange_completion hd y
    rw [hm.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h
  exact .ofBijective i.completion ⟨hm.injective, hs⟩ hm

@[simp] theorem coe_completionEquiv (i : R →+*₁ S) (hi hd) :
    ⇑(i.completionEquiv hi hd) = i.completion := rfl

/-- Extension along an isometric homomorphism with dense range. -/
def extendOfDense (f : R →+*₁ T) (i : R →+*₁ S) (hi : Isometry i) (hd : DenseRange i) : S →+*₁ T :=
  f.extension.comp (((i.completionEquiv hi hd).symm.hom).comp (toCompletion S))

@[simp] theorem extendOfDense_apply (f : R →+*₁ T) (i : R →+*₁ S) (hi hd) (x : R) :
    f.extendOfDense i hi hd (i x) = f x := by
  have h : (i.completionEquiv hi hd).symm (i x) = x :=
    congrArg (i.completionEquiv hi hd).symm (i.completion_coe x).symm |>.trans
      ((i.completionEquiv hi hd).symm_apply_apply (x : Completion R))
  exact (congrArg f.extension h).trans (f.extension_coe x)

end OAI.Analysis.Nonarchimedean.ContractiveHom
