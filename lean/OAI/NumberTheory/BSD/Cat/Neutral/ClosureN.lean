module

public import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.SimpleUnit
import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Neutrality of the unit; tensor closure on cuts

Simplicity of the generic unit already gives neutrality of the unit
without any slope law hypothesis.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable (A : AC) [A.Tensor]

theorem neutral_unit : A.unit.Neutral := by
  refine A.unit.neutral_iff.mpr ⟨Bundle.mass_unit, fun X => ?_⟩
  have : X = ⊥ ∨ X = ⊤ := A.G.unit_cut X
  rcases this with rfl|rfl <;> simp

namespace Bundle

variable {A} [A.Ntensor]

theorem Neutral.pack {n : ℕ} {B : Fin n → A.Bundle} (h : ∀ i, (B i).Neutral) :
    (Bundle.pack B).Neutral := by
  induction n with
  | zero =>
    exact A.neutral_unit.viaIso (packFoldIso fun i => (B i).obj)
  | succ n ih =>
    refine ((h 0).tens (ih (B := fun i => B i.succ) (fun i => h _))).viaIso ?_
    exact ((Obj.Iso.refl _).tens (packFoldIso fun i => (B i.succ).obj).symm).trans
      (packFoldIso fun i => (B i).obj)

theorem Neutral.tensor {ι : Type*} [Finite ι] {B : ι → A.Bundle}
    (h : ∀ i, (B i).Neutral) : (Bundle.tensor B).Neutral :=
  Neutral.pack (fun _ => h _)

variable {B D : A.Bundle} {X : B.Cut} {Y : D.Cut}

theorem Clear.tens (h : B.Clear X) (k : D.Clear Y) :
    (B ⊗ᵦ D).Clear (X ⊗ₛ Y) :=
  ((B.incl X h.good).tens (D.incl Y k.good)).clear_range
    (h.sub.tens k.sub) (h.neutral.tens k.neutral)

theorem Clear.cross (h : B.Clear X) (k : D.Clear Y) :
    (B ⊗ᵦ D).Clear (X.cross Y) :=
  (h.tens k.neutral.clear_top).sup (h.neutral.clear_top.tens k)

end Bundle
end OAI.NumberTheory.BSD.AC
