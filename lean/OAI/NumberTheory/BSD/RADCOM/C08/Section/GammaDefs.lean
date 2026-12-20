module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.InputDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {G : QGroup} (T : Kernel W G) (R : Rotor W G)

structure Pass (A : W.C.Ob) (X U : W.G.Cut) : Prop where
  le : U ≤ (W.η.ob (T.obj * A)).full
  leak (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap U (W.cyl T.obj A (T.ker P) (R.action.tr A X y)) ≤ T.ρ * P.mass * ε

/-- Sections (`X` a core cut). -/
def Γ (A : W.C.Ob) (X : W.G.Cut) : W.G.Cut :=
  have : Nonempty W.G.Cut := ⟨⊥⟩
  Classical.epsilon fun V => ∀ U, U ≤ V ↔ T.Pass R A X U

@[expose] def masked (A : W.C.Ob) (X : W.G.Cut) (M : Profile G) : W.G.Cut :=
  T.Γ R A X ⊓ T.ker M * (W.η.ob A).full

theorem Γ_eq_of_greatest {A X V} (h : ∀ U, U ≤ V ↔ T.Pass R A X U) :
    T.Γ R A X = V := by
  have e : ∀ U, U ≤ T.Γ R A X ↔ T.Pass R A X U :=
    Classical.epsilon_spec (show ∃ V, ∀ U, U ≤ V ↔ T.Pass R A X U from ⟨V, h⟩)
  exact le_antisymm ((h _).mpr ((e _).mp le_rfl)) ((e _).mpr ((h _).mp le_rfl))

end OAI.NumberTheory.BSD.RADCOM.Kernel
