module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart

/-!
# Nominal scenes for square families

Paper 9, sw-slopes S1–3. Additional structure on a section lattice for external
coefficient supports. The action is by renaming external wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {D : DivSys}

/-- External renaming action. -/
class Scene (F : Fam D) where
  ren : Sym →* F.Aut

variable (F : Fam D) [Scene F]

abbrev Fam.ren : Sym →* F.Aut := Scene.ren

instance : MulAction Sym F where
  smul g x := (F.ren g) x
  one_smul x := by
    change (F.ren 1) x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change (F.ren (g*h)) x = _
    rw [map_mul]
    rfl

/-- Small families in a concrete frame have local support. -/
def Fam.Focused : Prop :=
  ∀ ⦃x : F⦄, F.Small x → ∃ s, Local s ∧ Supports s x

variable (g : Sym) (x y : F)

theorem smul_eq_ren : g • x = (F.ren g) x := rfl

@[simp] theorem smul_scalar (d) : g • F.scalar d = F.scalar d :=
  (F.ren g).scalar d

@[simp] theorem smul_cut (p) : g • F.cut p x = F.cut p (g • x) :=
  (F.ren g).cut p x

@[simp] theorem ell_smul (w) : F.ell w (g • x) (g • y) = F.ell w x y :=
  (F.ren g).ell w x y

end OAI.NumberTheory.Langlands.BlochKato.Section
