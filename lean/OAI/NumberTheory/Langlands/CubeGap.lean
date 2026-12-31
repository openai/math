module

public import OAI.NumberTheory.Langlands.Cube.Ac
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Koszul layer gaps

For an edge diagram with two subobjects at every vertex, a raw object whose
vanishing tests exactness at layer `k` of the would-be Koszul complex on the
ratios. Defined even before the ratios are known to make sense, even if arrows
do not commute. Used to ask yearwise cost estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C]

/-- Defect of the inclusion `S ≤ T`. -/
def Sb.defect {X : C} (S T : Sb X) : C :=
  (T.proj.push S).obj

namespace Cube

variable {n : ℕ} (X : Vtx n → C)
variable (e : ∀ s t, Edge s t → Mor (X s) (X t))
variable (S T : ∀ s, Sb (X s))

def layerCut (k : ℕ) : Sb (bipro fun s : Layer n k => X s) :=
  Sb.prodPi fun s => S s

def demand (k : ℕ) :=
  layerCut X S k ⊓ (diff X e k).pull (layerCut X T (k+1))

def supply : (k : ℕ) → Sb (bipro fun s : Layer n k => X s)
  | 0 => layerCut X T 0
  | k+1 => layerCut X T (k+1) ⊔ (diff X e k).push (layerCut X S k)

/-- Exactness defect of layer k for S modulo T. -/
def gap (k : ℕ) : C :=
  (demand X e S T k).defect (supply X e S T k)

end Cube

end OAI.NumberTheory.Langlands
