module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.Cabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Award

/-!
# The cabinet: chamber and sky variation

We complete the cabinet checklist with the geometry conditions for optic
probe rights (`Open`). We specify a backdrop family of angular fields,
the momentum port, and how we present the geometry for calls on
many skies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]
variable {σ β ρ : Type} (b : Cabinet)

/-- Cabinet qualifications. -/
structure Open : Prop extends b.Stock where
  deserves : b.terrain.Deserves b.m b.toll

theorem Open.silent {b : Cabinet} (h : b.Open) : b.silent.Open :=
  ⟨h.toStock.silent, h.deserves⟩

/-- Generators for angular background. -/
inductive Seed : (Sky → OH) → Prop
  | chi (l) : l ∈ b.cells → ∀ i, Seed (fun a z => ((b.lobby a).glass l).χ i z)
  | inv (l) : l ∈ b.cells → ∀ i, Seed (fun a z => ((b.lobby a).glass l).I i z)

/-- Angular background. -/
def back : Set (Sky → OH) := {f | Counter.Pool {g | b.Seed g} f}

/-- Momentum port at the geometry-charge rates. -/
def port : Avg.Port :=
  {z | Price (-(b.y.x * c 70)) z.2 ∧ Low (b.y.x * c 70) z.2}

/-- How broad we request our angular background. -/
def wA : ℝ := b.y.x * c 72

theorem back_silent : b.silent.back = b.back := by
  have eq : {g | b.silent.Seed g} = {g | b.Seed g} := by
    ext
    constructor <;> rintro (⟨l,h,i⟩ | ⟨l,h,i⟩)
    · exact .chi (b := b) _ h i
    · exact .inv (b := b) _ h i
    · exact .chi (b := b.silent) _ h i
    · exact .inv (b := b.silent) _ h i
  rw [back, back, eq]

/-! ## Variation -/

variable (π : Seat β ρ → Sky)

/-- Adjusted terrain. -/
def land : Crown.Terrain b.plan β ρ where
  scene _ := {
    leaflet := b.scene.leaflet
    lobby i := b.lobby (π i)
    aux l := {
      port := (b.scene.aux l).port
      tiled := (b.scene.aux l).tiled
      mast i := (b.scene.aux l).mast ((),π i) } }
  guest j k v := b.terrain.guest j () (π (k,v))

/-- The ground coefficients use only adjusted base fields. -/
def chem (f : DSL.Ground β ρ) : Prop :=
  ∃ g, b.A g ∧ f = fun i z => g () (π (i,z.1),z.2)

/-- The angular background after adjustment. -/
def ether : Lucid.Ether β ρ :=
  fun f => ∃ g ∈ b.back, f = fun i z => g (π (i,z.1)) z.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet
