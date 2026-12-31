module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge

/-!
# Hopf angles on the zoom sphere

For the reflecting argument. We include the formula in a sheared angle
convention as well, to collect a left fiber innermost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

/-- Hopf angles, with quaternion matrix first column
$(\cos(θ/2)e^{iα},\sin(θ/2)e^{iβ})^T$. -/
@[expose] def kHopfPair (θ α β : K) : KS3 :=
  ⟨arr4 (-(K.cos (θ/2) * α.sin)) (-(K.sin (θ/2) * β.sin))
    (K.sin (θ/2) * β.cos) (K.cos (θ/2) * α.cos), by
    rw [dotProduct, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3]
    linear_combination K.cos (θ/2) ^ 2 * K.sin_sq_add_cos_sq α +
      K.sin (θ/2) ^ 2 * K.sin_sq_add_cos_sq β + K.sin_sq_add_cos_sq (θ/2)⟩

@[expose] def kHopf (θ φ α : K) : KS3 := kHopfPair θ α (φ - α)

lemma kHopf_val (θ φ α : K) :
    (kHopf θ φ α).1 = arr4 (-(K.cos (θ/2) * α.sin)) (-(K.sin (θ/2) * K.sin (φ-α)))
      (K.sin (θ/2) * K.cos (φ-α)) (K.cos (θ/2) * α.cos) := rfl

end

local macro "∀RepsCart " B:ident ", " t:term : term =>
  `(∀ {$B : Type} [AddCommGroup $B] [Module K $B] [Prices $B] [Arcs $B] [Cart $B]
      {raw : Type} [Reps $B raw] [AddCommGroup raw] [Module ℝ raw] [RepsCart $B raw], $t)

class KHopfTheory : Prop where
  kProb_hopfPair [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, Lifts f →
    integralZ kProb3 f =
      ∫ᶻ θ in 0..K.pi, (K.sin θ / 2) • (2 * K.pi)⁻¹ •
      ∫ᶻ α in 0..2 * K.pi, (2 * K.pi)⁻¹ • ∫ᶻ β in 0..2 * K.pi, f (kHopfPair θ α β)

  kProb_hopf [Zoom] : ∀RepsCart B, ∀ {f : KS3 → B}, Lifts f →
    integralZ kProb3 f =
      ∫ᶻ θ in 0..K.pi, (K.sin θ / 2) • (2 * K.pi)⁻¹ •
      ∫ᶻ φ in 0..2 * K.pi, (2 * K.pi)⁻¹ • ∫ᶻ α in 0..2 * K.pi, f (kHopf θ φ α)

export KHopfTheory (kProb_hopfPair kProb_hopf)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
