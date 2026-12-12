import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import OAI.Geometry.ExoticSphere.ExteriorBasis

/-!
A framed torus neighborhood is modeled on two circles and a complex normal plane. Opposite normal
offsets in four disjoint charts produce pairs of parallel tori with prescribed multiplicities.
-/

/-!
## The model for the product caps

`ℂ` for the oriented model of the real plane (radial normal disk).
-/

namespace OAI.Geometry.Manifold.TorusModel

open OAI.AlgebraicTopology.GroupoidVanKampen Set unitInterval _root_.Manifold TopologicalSpace
open scoped ContDiff
noncomputable section

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev E₄ := (Euclidean 1 × Euclidean 1) × ℂ

abbrev CornerSpace₄ := ModelProd (ModelProd (Euclidean 1) (Euclidean 1)) ℂ

abbrev I₂ := (𝓡 1).prod (𝓡 1)

abbrev I₄ := I₂.prod (modelWithCornersSelf ℝ ℂ)

abbrev Torus := Circle × Circle

abbrev Tube := Torus × ℂ

theorem finrank_E₄ : Module.finrank ℝ E₄ = 4 := by
  simp [E₄, Euclidean, Module.finrank_prod, Complex.finrank_real_complex]

theorem boundaryless_I₄ : I₄.Boundaryless := inferInstance

namespace Tube

/-- The positive once-around path on the unit circle. -/
def positiveCircleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

end Tube
end

end OAI.Geometry.Manifold.TorusModel

/-! ## Framed embedded *parallel pairs* -/

namespace OAI.Geometry.Manifold.TorusModel

open Set _root_.Manifold _root_.Topology TopologicalSpace
open scoped ContDiff

noncomputable section
variable (X : Type*) [TopologicalSpace X] [ChartedSpace CornerSpace₄ X]

structure TubeChart where
  embedding : Tube → X
  isLocalDiffeomorph : IsLocalDiffeomorph I₄ I₄ ∞ embedding
  isOpenEmbedding : IsOpenEmbedding embedding

structure FramedTorus where
  chart : TubeChart X
  normalCoord : ℂ
  positive : Bool

/-- Only torus-only input-free fillings (not quotient). -/
@[ext]
structure TorusConfiguration where
  filling : Finset (FramedTorus X)
  pairwiseDisjoint : PairwiseDisjoint (filling : Set (FramedTorus X)) (fun x => range (fun w : Torus => x.chart.embedding (w, x.normalCoord)))

variable {X}
namespace FramedTorus
variable (T : FramedTorus X)

def map : Torus → X := fun w => T.chart.embedding (w, T.normalCoord)

def supp : Set X := range T.map

theorem nonempty : T.supp.Nonempty := ⟨T.map (1, 1), mem_range_self _⟩

end FramedTorus

/-- Work in any four disjoint open tubes. -/
structure MarkedTubes (X : Type*) [TopologicalSpace X] [ChartedSpace CornerSpace₄ X] where
  tube : Fin 4 → TubeChart X
  pairwiseDisjoint : Pairwise fun i j => Disjoint (range (tube i).embedding) (range (tube j).embedding)

namespace MarkedTubes
variable (T : MarkedTubes X)

/-- Arbitrary separated parallel layers along the first normal axis, all at radius <1. Use them
in pairs. -/
def offset (j : ℕ) : ℝ := 1 / (j + 2 : ℝ)

private theorem offset_pos (j) : 0 < offset j := by unfold offset; positivity

private theorem offset_injective : Function.Injective offset := by
  intro a b h
  simp only [offset, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h; exact h

def heights (u : ℕ × Bool) : ℝ := if u.2 then offset u.1 else -(offset u.1)

lemma heights_injective : Function.Injective heights := by
  rintro ⟨a, _|_⟩ ⟨b, _|_⟩ h <;> simp [heights] at h
  · rw [offset_injective h]
  · exfalso; linarith [offset_pos b, offset_pos a]
  · exfalso; linarith [offset_pos b, offset_pos a]
  · rw [offset_injective h]

def slice (i : Fin 4) (z : ℂ) (pos : Bool) : FramedTorus X := ⟨T.tube i, z, pos⟩

def parallel (i) (u : ℕ × Bool) := T.slice i (Complex.ofReal (heights u)) u.2

lemma support_slice_subset (i z p) : (T.slice i z p).supp ⊆ range (T.tube i).embedding := by
  rintro x ⟨x, rfl⟩; exact mem_range_self (x, z)

lemma disjoint {i j z z' b b'} (h : i ≠ j ∨ z ≠ z') :
    Disjoint (T.slice i z b).supp (T.slice j z' b').supp := by
  by_cases e : i = j
  · subst j
    apply disjoint_left.mpr
    rintro x ⟨w, rfl⟩ ⟨w', eq⟩
    have he : z = z' :=
      congrArg Prod.snd ((T.tube i).isOpenEmbedding.injective (show (T.tube i).embedding (w, z) =
            (T.tube i).embedding (w', z') from eq.symm))
    simp_all
  exact Disjoint.mono (T.support_slice_subset ..) (T.support_slice_subset ..) (T.pairwiseDisjoint e)

abbrev Multiplicities := Fin 4 → ℕ

abbrev LayerIndex (a : Multiplicities) := Σ i, (Fin (a i) × Bool)

def layers (a : Multiplicities) (k : LayerIndex a) := T.parallel k.1 (k.2.1, k.2.2)

theorem pairwiseDisjoint_layers {a} :
    Pairwise fun k k' => Disjoint (T.layers a k).supp (T.layers a k').supp := by
  rintro ⟨i, r, b⟩ ⟨j, s, b'⟩ h
  by_cases e : i = j
  · subst j
    refine T.disjoint (Or.inr (?_ : (Complex.ofReal _) ≠ (Complex.ofReal _)))
    intro eq; obtain eq := heights_injective (Complex.ofReal_injective eq)
    have f : r = s := Fin.ext (congrArg Prod.fst eq)
    obtain rfl : b = b' := congrArg Prod.snd eq
    subst f; contradiction
  exact T.disjoint (Or.inl e)

def layerEmbedding (a) : LayerIndex a ↪ FramedTorus X where
  toFun := T.layers a
  inj' i j h := by
    by_contra he
    have h' := T.pairwiseDisjoint_layers he
    dsimp only at h'; rw [h, disjoint_self] at h'
    exact (T.layers a j).nonempty.ne_empty h'

def parallelPairs (a : Multiplicities) : TorusConfiguration X where
  filling := Finset.univ.map (T.layerEmbedding a)
  pairwiseDisjoint := by
    classical
    intro x hx y hy h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    apply T.pairwiseDisjoint_layers
    intro e; subst j; contradiction

end MarkedTubes

end

end OAI.Geometry.Manifold.TorusModel
