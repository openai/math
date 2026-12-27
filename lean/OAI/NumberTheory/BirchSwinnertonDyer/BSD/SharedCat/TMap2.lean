module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

/-- Two-input twist map. -/
structure TMap₂ (T U V : Type*) [AddCommGroup T] [Preorder T]
    [AddCommGroup U] [Preorder U] [AddCommGroup V] [Preorder V] where
  toFun : T → U → V
  lin₁ : T →+o V
  lin₂ : U →+o V
  add₁ (x y z) : toFun (x + y) z = toFun x z + lin₁ y
  add₂ (x y z) : toFun x (y + z) = toFun x y + lin₂ z

namespace TMap₂

variable {T U V : Type*}
variable [AddCommGroup T] [Preorder T] [AddCommGroup U] [Preorder U]
variable [AddCommGroup V] [Preorder V]

instance : CoeFun (TMap₂ T U V) (fun _ => T → U → V) := ⟨toFun⟩

variable (τ : TMap₂ T U V)

def left (x : T) : TMap U V := ⟨τ x, τ.lin₂, τ.add₂ x⟩
def right (y : U) : TMap T V := ⟨fun x => τ x y, τ.lin₁, fun x z => τ.add₁ x z y⟩

@[simp] lemma left_apply (x y) : τ.left x y = τ x y := rfl
@[simp] lemma right_apply (y x) : τ.right y x = τ x y := rfl
@[simp] lemma left_lin (x) : (τ.left x).lin = τ.lin₂ := rfl
@[simp] lemma right_lin (y) : (τ.right y).lin = τ.lin₁ := rfl

@[ext] lemma ext {τ σ : TMap₂ T U V} (h : ∀ x y, τ x y = σ x y) : τ = σ := by
  have ht : τ.toFun = σ.toFun := funext fun x => funext (h x)
  have h₁ : τ.lin₁ = σ.lin₁ := congrArg TMap.lin
    (TMap.ext (f := τ.right 0) (f' := σ.right 0) (fun x => h x 0))
  have h₂ : τ.lin₂ = σ.lin₂ := congrArg TMap.lin
    (TMap.ext (f := τ.left 0) (f' := σ.left 0) (h 0))
  cases τ; cases σ; congr

def flip : TMap₂ U T V :=
  ⟨fun y x => τ x y, τ.lin₂, τ.lin₁, fun y z x => τ.add₂ x y z, fun z x y => τ.add₁ x y z⟩

@[simp] lemma flip_apply (y x) : τ.flip y x = τ x y := rfl
@[simp] lemma flip_lin₁ : τ.flip.lin₁ = τ.lin₂ := rfl
@[simp] lemma flip_lin₂ : τ.flip.lin₂ = τ.lin₁ := rfl
@[simp] lemma flip_left (y) : τ.flip.left y = τ.right y := rfl
@[simp] lemma flip_right (x) : τ.flip.right x = τ.left x := rfl

lemma monotone [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V]
    {x x'} (h : x ≤ x') {y y'} (k : y ≤ y') : τ x y ≤ τ x' y' :=
  ((τ.right y).monotone h).trans ((τ.left x').monotone k)

end TMap₂
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
