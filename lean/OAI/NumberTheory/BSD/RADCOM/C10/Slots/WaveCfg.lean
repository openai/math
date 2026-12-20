module
public import Mathlib.Algebra.Group.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

inductive WaveCfg (Z : Type*) (U : Type*)
  | blank
  | V (u : U) (z : Z)
  | H (u : U)

namespace WaveCfg

variable {Z U Z' U' : Type*}

instance : Zero (WaveCfg Z U) := ⟨blank⟩
instance : Inhabited (WaveCfg Z U) := ⟨0⟩

@[simp] theorem zero_eq : (0 : WaveCfg Z U) = blank := rfl

@[simp] def IsV : WaveCfg Z U → Prop
  | blank | V .. => True
  | H .. => False

@[simp] def IsH : WaveCfg Z U → Prop
  | blank | H .. => True
  | V .. => False

@[simp] def effect [Zero U] (t : U → Z → U) : WaveCfg Z U → U
  | blank => 0
  | V u z => t u z
  | H u => u

@[simp] def map (f : Z → Z') (g : U → U') : WaveCfg Z U → WaveCfg Z' U'
  | blank => blank
  | V u z => V (g u) (f z)
  | H u => H (g u)

@[simp] theorem isV_map (f : Z → Z') (g : U → U') (x) :
    (map f g x).IsV ↔ x.IsV := by
  cases x <;> rfl

@[simp] theorem isH_map (f : Z → Z') (g : U → U') (x) :
    (map f g x).IsH ↔ x.IsH := by
  cases x <;> rfl

@[simp] theorem map_id (x : WaveCfg Z U) : map id id x = x := by
  cases x <;> rfl

theorem map_map {Z'' U'' : Type*}
    (f : Z → Z') (g : U → U') (f' : Z' → Z'') (g' : U' → U'') (x) :
    map f' g' (map f g x) = map (f' ∘ f) (g' ∘ g) x := by
  cases x <;> rfl

end WaveCfg

end OAI.NumberTheory.BSD.RADCOM
