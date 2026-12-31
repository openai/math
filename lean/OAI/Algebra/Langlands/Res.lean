module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.RingHom

@[expose] public section

namespace OAI.Algebra.Langlands

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- Restrict scalars along an explicit ring hom. -/
def Res (_ : A →+* B) (M : Type*) := M

namespace Res

variable {f : A →+* B} {M N : Type*} [AddCommGroup M] [Module B M]

instance : AddCommGroup (Res f M) := inferInstanceAs (AddCommGroup M)
instance : Module A (Res f M) := Module.compHom M f

/-- Identity map. -/
def val : Res f M →ₛₗ[f] M where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ext {m n : Res f M} (h : val m = val n) : m = n := h

variable (f) in
/-- Identity map. -/
def of : M →+ Res f M where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma val_of (m : M) : val (of f m) = m := rfl
@[simp] lemma of_val (m : Res f M) : of f (val m) = m := rfl

/-- Restrict a semilinear map in a commuting square. -/
def map [AddCommGroup N] [Module D N]
    {g : A →+* C} {i : B →+* D} {j : C →+* D}
    (w : i.comp f = j.comp g)
    (F : M →ₛₗ[i] N) : Res f M →ₛₗ[g] Res j N where
  toFun x := of _ (F (val x))
  map_add' _ _ := by simp
  map_smul' r x := by
    apply ext
    have e : i (f r) = j (g r) := DFunLike.congr_fun w r
    simp [e]

/-- Restrict target. -/
def lift [AddCommGroup N] [Module A N] (F : N →ₛₗ[f] M) :
    N →ₗ[A] Res f M where
  toFun x := of _ (F x)
  map_add' _ _ := by simp
  map_smul' _ _ := by apply ext; simp

@[simp] lemma val_lift [AddCommGroup N] [Module A N] (F : N →ₛₗ[f] M) (n : N) :
    val (lift F n) = F n := rfl

@[simp] lemma val_map [AddCommGroup N] [Module D N]
    {g : A →+* C} {i : B →+* D} {j : C →+* D}
    (w : i.comp f = j.comp g)
    (F : M →ₛₗ[i] N) (m : Res f M) :
    val (map w F m) = F (val m) := rfl

end Res
end OAI.Algebra.Langlands
