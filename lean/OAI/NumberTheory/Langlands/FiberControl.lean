module

public import OAI.NumberTheory.Langlands.EntropyGate
public import OAI.NumberTheory.Langlands.LabelScale
import OAI.NumberTheory.Langlands.UltraBasic

/-! # Which controlled permutations? -/

public section

namespace OAI.NumberTheory.Langlands
open EN Lab

variable {K : LabelKit} {A B C : Lab K}

/-- Another interpretation of a permutation controlled by `f`:
an internal fiber gate which is constant on fibers of `f`.
(Internal families of gates indexed by the *codomain* of `f`
are covered by `Control` directly.) -/
lemma fiber_factor (f : Map A B) (e : FiberGate A C C)
    (he : ∀ x y, f x = f y → e.fiber x = e.fiber y)
    (hf : ∃ g : Map B A, ∀ x, f (g (f x)) = f x) :
    ∃ d : FiberGate B C C, (d.pull f).gate = e.gate := by
  obtain ⟨g,hg⟩ := hf
  refine ⟨e.pull g, ?_⟩
  ext x
  change (_, e.fiber (g (f x.1)) x.2) = _
  rw [he _ _ (hg _)]
  rfl

lemma finiteKit_inv {A B : Lab finiteKit} (f : Map A B) :
    ∃ g : Map B A, ∀ x, f (g (f x)) = f x :=
  ⟨⟨Function.invFun f,trivial⟩, fun _ => Function.invFun_eq ⟨_,rfl⟩⟩

lemma LabScale.map_inv {I : Type} (s : LabScale I) {A B : Lab s.kit} (f : Map A B) :
    ∃ g : Map B A, ∀ x, f (g (f x)) = f x := by
  choose g h using fun i => finiteKit_inv (f.seq i)
  refine ⟨Map.ultra _ _ g, ?_⟩
  rintro x
  obtain ⟨y,rfl⟩ := A.surjective_cls x
  simp [f.apply_cls,Map.ultra_cls,h]

end OAI.NumberTheory.Langlands
