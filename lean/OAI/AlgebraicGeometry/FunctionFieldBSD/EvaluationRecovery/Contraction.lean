module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warp
public import Mathlib.Data.Matrix.Mul
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-! Contract a graph tensor everywhere except in one slot. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

variable {k S J ι : Type} [Field k]
  [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι] {n q : ℕ}

abbrev Rest (i : J) := {j // j ≠ i}

variable (i : J)

lemma prod_rest {R : Type} [CommMonoid R] (f : J → R) :
    ∏ j, f j = f i * ∏ j : Rest i, f j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype _ (by simp) _

variable (v : J → ι → Jet k S n)

def handle (a : ι) (j : J) : ι → Jet k S n :=
  if j = i then Pi.single a 1 else v j

def contract : ((J → ι) → Jet k S n) →ₗ[Jet k S n] (ι → Jet k S n) where
  toFun x a := (fun b => ∏ j, handle i v a j (b j)) ⬝ᵥ x
  map_add' := by intro x y; funext; simp only [Pi.add_apply, dotProduct_add]
  map_smul' := by intro a x; funext; simp only [Pi.smul_apply, dotProduct_smul, RingHom.id_apply]

lemma contract_vertical {x} (hx : x ∈ vertical) (hv : ∀ j, v j ∈ vertical) :
    contract i v x ∈ vertical := by
  intro a
  refine Jet.Bound.sum fun b _ => (hx b).mul_left ?_
  have atj (j) : (handle i v a j (b j)).Vert 0 := by
    unfold handle
    split
    · rw [Pi.single_apply]
      split
      · exact Jet.Bound.one
      · exact Jet.Bound.zero
    · exact hv j _
  simpa using Jet.Bound.prod (s := Finset.univ) (fun j _ => atj j)

variable (G : Warp J q)

/-- All slots except the head are untwisted. -/
def Plain (G : Warp J q) (i : J) : Prop := ∀ j, j ≠ i → G.twist j = false

open OAI.NumberTheory.Transcendence.MatrixApprox in
lemma contract_graph (plain : G.Plain i) (x) :
    contract i v (G.graph x) =
      (∏ j : Rest i, v j ⬝ᵥ x j) • (G.act i ∘ x i) := by
  funext a
  change piKVec (handle i v a) ⬝ᵥ piKVec (fun j => G.act j ∘ x j) =
    (∏ j : Rest i, v j ⬝ᵥ x j) * (G.act i (x i a))
  rw [piKVec_dotProduct, prod_rest i, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp [handle, j.property, act, plain j j.property]
  · simp [handle]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp
