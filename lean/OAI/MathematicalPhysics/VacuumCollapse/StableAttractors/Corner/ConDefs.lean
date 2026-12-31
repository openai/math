module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere

/-!
# Conormal bounds at the focus (V, K)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev Pt := X 4
abbrev W := Pt → ℂ

/-- Spatial radius. -/
def rad (x : Pt) : ℝ := len (X.tail x)

/-- Angular part of spatial coordinates. -/
def dir (x : Pt) : X 3 := ang (X.tail x)

/-- Cost for conormal derivative bounds: time unscaled. -/
def cost (x : Pt) (i : Fin 4) : ℝ := if i = 0 then 1 else (rad x)⁻¹

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform conormal bounds in a domain, at any fixed derivative order. -/
def CN (G : Gauge) (s : ℋ (Set Pt)) (w : ℋ (Pt → ℝ)) (u : ℋ (Pt → F)) : Prop :=
  ∀ x : ℋ Pt, Ev (x ∈ s) → G.Sym ⊤ u x (cost x) (w x)

/-- Uniform bounds without scaling derivatives. -/
def CB (G : Gauge) (s : ℋ (Set Pt)) (w : ℋ (Pt → ℝ)) (u : ℋ (Pt → F)) : Prop :=
  ∀ x : ℋ Pt, Ev (x ∈ s) → G.Sym ⊤ u x (fun _ => 1) (w x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
