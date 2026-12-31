module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp

/-!
# Basic admissibility in each chamber

Equipment valid for writing a reduced system, with outflow zones
(where radius acts as a time coordinate). The Studio predicates
don't impose regularity or periodicity of the metric itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set EAlg
open scoped ENat

local notation "G" => Ten ℝ

def Outflow (g : V 4 → Mat 4 4) (I : Set ℝ) : Prop :=
  ∀ z, rad (sp z) ∈ I →
    (Cone.ofSlice (g z)).temporal (grad (fun y => rad (sp y)) z)

/-- Shrinking chamber. Includes possible detuning. -/
structure StudioI (s : Scene) (d : He.Damp) (h : ℝ) (u : Ground G) (k : ℕ∞) (P : ℝ) :
    Prop where
  setup : s.setup.RightI k P
  paint : s.paint.Smooth k
  periodic : s.Periodic P
  timed : ∃ pad > 0, s.Timed pad
  recv : footprint s.paint.recv ⊆ {z | rad (sp z) < 0.120}
  damp : d.Good P
  pad : tsupport d.pad ∩ cube ⊆ {x | rad x < 0.120}
  freq : h = 0 ∨ 1 ≤ h
  good : ∀ t x, x ∈ ki → Reduced.Good (u t x)
  out : Outflow (met u) (Icc 0.112 0.133)

/-- Expanding chamber (system `east.expand ξ`). -/
structure StudioE (east : Setup) (ξ : Slots ℝ) (r : ℝ) (v : Ground G) (k : ℕ∞) (P : ℝ) :
    Prop where
  setup : east.RightE k P
  valid : east.Valid P ξ
  radius : r ∈ Icc 0.193 0.202
  good : ∀ t x, x ∈ ke r → Reduced.Good (v t x)
  rim : Outflow (met v) (Icc 0.123 0.140)
  edge : Outflow (met v) (Icc 0.182 r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
