module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore

/-!
Sparse decomposition of concrete finite product complexes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex

open _root_.CategoryTheory CategoryTheory SharedCat

universe u v
variable {R : Type v} [Ring R] {I : Type u} [Finite I]
    (X : I → CochainComplex (ModuleCat.{u} R) ℤ)

def parts : Parts X (piComplex X) :=
  Parts.ofMono (ι X) (π X) (ι_π X) (ι_π_ne X) .finite (fun _ _ => hom_ext)

@[simp] lemma parts_ι (i) : (parts X).ι i = ι X i := rfl

@[simp] lemma parts_π (i) : (parts X).π i = π X i := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex
