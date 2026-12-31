module

public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.AddCharacter
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Whittaker character

For a continuous additive character ψ, `ψ.whit` is its composite with the sum of the
superdiagonal entries on upper unitriangular matrices, as a complex-valued character.
`ψ.IsWhittaker W` expresses the usual covariance of W. Shared by local
(archimedean and nonarchimedean) and global GL representation theory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddCharacter

open MGL
open scoped ComplexConjugate

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R]
variable (ψ : AddCharacter R)

/-- Whittaker character on the upper unitriangular subgroup. -/
def whit : unip n R →* ℂ where
  toFun u := ψ (simpleSum u.1)
  map_one' := by simp
  map_mul' u v := by simp [simpleSum_mul u.2 v.2]

lemma whit_apply (u : unip n R) :
    ψ.whit u = ψ (simpleSum u.1) := rfl

@[simp]
lemma norm_whit (u : unip n R) : ‖ψ.whit u‖ = 1 := by
  rw [whit_apply]
  exact Circle.norm_coe _

lemma whit_ne_zero (u : unip n R) : ψ.whit u ≠ 0 :=
  norm_ne_zero_iff.mp <| by rw [norm_whit]; exact one_ne_zero

@[simp]
lemma whit_one (u : unip n R) : (1 : AddCharacter R).whit u = 1 := by
  simp [whit_apply]

lemma whit_mul (φ : AddCharacter R) (u : unip n R) :
    (ψ * φ).whit u = ψ.whit u * φ.whit u := by
  simp [whit_apply]


@[simp]
lemma whit_inv (u : unip n R) : ψ⁻¹.whit u = (ψ.whit u)⁻¹ := by
  simp [whit_apply]

lemma conj_whit (u : unip n R) : conj (ψ.whit u) = (ψ.whit u)⁻¹ := by
  rw [whit_apply, ← Circle.coe_inv_eq_conj]
  simp

@[fun_prop]
lemma continuous_whit [IsTopologicalRing R] : Continuous (ψ.whit (n := n)) := by
  change Continuous fun u : unip n R => (ψ (simpleSum u.1) : ℂ)
  suffices Continuous (fun u : unip n R => simpleSum u.1) by fun_prop
  unfold simpleSum
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
  split
  · fun_prop
  · exact continuous_const

/-- Whittaker transformation law for a function. -/
def IsWhittaker (W : MGL n R → ℂ) : Prop :=
  ∀ (u : unip n R) (g : MGL n R), W (u.1 * g) = ψ.whit u * W g

namespace IsWhittaker

variable {ψ} {W W' : MGL n R → ℂ}

lemma eq (h : ψ.IsWhittaker W) {u : MGL n R} (hu : u ∈ unip n R) (g : MGL n R) :
    W (u * g) = ψ (simpleSum u) * W g := h ⟨_,hu⟩ g

lemma norm (h : ψ.IsWhittaker W) (u : unip n R) (g : MGL n R) :
    ‖W (u.1 * g)‖ = ‖W g‖ := by
  rw [h, norm_mul, norm_whit, one_mul]

lemma zero : ψ.IsWhittaker (0 : MGL n R → ℂ) := by
  intro _ _
  simp only [Pi.zero_apply, mul_zero]

lemma add (h : ψ.IsWhittaker W) (h' : ψ.IsWhittaker W') :
    ψ.IsWhittaker (W + W') := by
  intro u g
  simp only [Pi.add_apply, h u g, h' u g, mul_add]

lemma smul (h : ψ.IsWhittaker W) (c : ℂ) : ψ.IsWhittaker (c • W) := by
  intro u g
  simp only [Pi.smul_apply, smul_eq_mul, h u g]
  rw [mul_left_comm]

lemma right (h : ψ.IsWhittaker W) (g : MGL n R) :
    ψ.IsWhittaker (fun x => W (x * g)) := by
  intro u x
  dsimp only
  rw [mul_assoc, h]

lemma «conj» (h : ψ.IsWhittaker W) : ψ⁻¹.IsWhittaker (fun x => conj (W x)) := by
  intro u x
  dsimp only
  rw [h, map_mul, conj_whit, whit_inv]

lemma mul_inv (h : ψ.IsWhittaker W) (h' : ψ⁻¹.IsWhittaker W')
    (u : unip n R) (g : MGL n R) :
    W (u.1 * g) * W' (u.1 * g) = W g * W' g := by
  rw [h, h', whit_inv, mul_mul_mul_comm, mul_inv_cancel₀ (whit_ne_zero _ _), one_mul]

end IsWhittaker
end OAI.NumberTheory.Langlands.AddCharacter
