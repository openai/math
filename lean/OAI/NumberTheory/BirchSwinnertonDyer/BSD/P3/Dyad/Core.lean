module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Flip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame

/-!
# Structural laws of dyadic determinant and torsion

See also `Algebra` for consequences, including pivot formula; and
`Continuity`.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Dyad
open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

open Paired

section Determinant

variable {X Y Z : Ban 𝕜 P}

theorem L_comp {f g : X ⟶ X} [IsIso f] [IsIso g]
    (hf : Fast (f - 𝟙 _)) (hg : Fast (g - 𝟙 _)) :
    L (f ≫ g) = L f + L g := by
  exact Internal.L_comp hf.tame hg.tame

theorem L_conj (f : X ⟶ X)
    (u : X ⟶ Y) [IsIso u] :
    L (inv u ≫ f ≫ u) = L f := by
  exact Internal.L_conj f u

theorem L_nilpotent {f : X ⟶ X} (hf : Fast (f - 𝟙 _))
    (h : IsNilpotent (show End X from f - 𝟙 _)) : L f = 0 := by
  exact Internal.L_nilpotent hf.tame h

theorem L_map (s : BinSum X Y)
    {f : X ⟶ X} {g : Y ⟶ Y} [IsIso f] [IsIso g]
    (hf : Fast (f - 𝟙 _)) (hg : Fast (g - 𝟙 _)) :
    L (s.map s f g) = L f + L g := by
  exact Internal.L_map s hf.tame hg.tame

@[simp]
theorem L_id (X : Ban 𝕜 P) : L (𝟙 X) = 0 := by
  simpa using L_comp (Fast.refl (𝟙 X)) (Fast.refl (𝟙 X))

end Determinant

variable {X Y Z : Pair (Ban 𝕜 P) (ZMod 2)} {R : ZMod 2 → Ban 𝕜 P}

@[simp] theorem τ_reference (R : ZMod 2 → Ban 𝕜 P) : τ (reference R) = 0 := by
  exact Internal.τ_reference R

theorem τ_iso (e : X ≅ Y) : τ X = τ Y := by
  exact Internal.τ_iso e

@[simp] theorem τ_flip (X : Pair (Ban 𝕜 P) (ZMod 2)) : τ X.flip = -τ X := by
  exact Internal.τ_flip X

theorem τ_triangular
    (s : ∀ i, SumFrame (X.R i) (Z.R i) (Y.R i))
    (hs : Paired.Inter X.blocks Y.blocks (fun i => (s i).inl))
    (ht : Paired.Inter Y.blocks Z.blocks (fun i => (s i).snd))
    (hf : FastPair Y) (hx : Acyclic X) (hz : Acyclic Z) :
    τ Y = τ X + τ Z := by
  exact Internal.τ_triangular s hs ht hf.tame hx hz

theorem τ_change {x y : Blocks R} {hx : IsDiff x} {hy : IsDiff y}
    (s : Sums R)
    (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, IsIso (u i))
    (hu' : ∀ i, Fast (u i - 𝟙 _))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1))
    (hf : FastPair (Pair.mk R x hx))
    (h : Acyclic (Pair.mk R x hx)) :
    τ (Pair.mk R y hy) - τ (Pair.mk R x hx) = L (u 0) - L (u 1) := by
  exact Internal.τ_change (hx := hx) (hy := hy) s u hu (fun i => (hu' i).tame) e hf.tame h

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
