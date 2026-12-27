module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Light
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Avoid

/-!
# Trace and integration
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}



theorem integral_of_sums (f : Y ⟶ B) (e : B.space.pt v)
    (hy : Y.Dim 1) (hb : B.Dim 1)
    (conn : ConnectedSpace (B.space.pt v)) (compact : CompactSpace (B.space.pt v))
    (ht : Tendsto (f.hom.app v) (cocompact _) (𝓝 e))
    (α : (Y.space.scene v).Form) (β η : (B.space.scene v).Form)
    (αdeg : (Y.space.scene v).Deg 1 α)
    (βdeg : (B.space.scene v).Deg 1 β)
    (ηdeg : (B.space.scene v).Deg 1 η)
    (αgood : ∀ x, (Y.space.scene v).Good α x)
    (βgood : ∀ x, (B.space.scene v).Good β x)
    (ηgood : ∀ x, (B.space.scene v).Good η x)
    (αclosed : (Y.space.scene v).d α = 0)
    (βclosed : (B.space.scene v).d β = 0)
    (ηclosed : (B.space.scene v).d η = 0)
    (ηzero : ∀ᶠ x in 𝓝 e, η x = 0)
    (sums : ∀ᶠ b : B.space.pt v in cofinite,
      Sums f b (fun x t => Blade.read (α x) t) (fun t => Blade.read (β b) t)) :
    (Y.space.scene v).integral
        (α * (Y.space.scene v).pull (B.space.scene v) (f.hom.app v) η) =
      (B.space.scene v).integral (β * η) := by
  let S := {b : B.space.pt v | Light f b ∧
    Sums f b (fun x t => Blade.read (α x) t) (fun t => Blade.read (β b) t)}
  have hs : Sᶜ.Finite := (eventually_light f hy hb conn).and sums
  have bij (x) (h : f.hom.app v x ∈ S) :
      Function.Bijective ((Y.space.scene v).D (B.space.scene v) (f.hom.app v) x) := by
    rw [f.hom.D_app]; exact h.1 x rfl
  let G : Cell.Gate (Y.space.scene v) (B.space.scene v) (f.hom.app v) :=
    { S := S
      finite := fun h => h.1.finite_type
      bij := by
        rintro y h ⟨x, rfl⟩
        exact bij x h }
  have hf := f.hom.hol_app v
  refine G.integral _ _ hf.smooth ht αdeg βdeg ηdeg αgood βgood ηgood αclosed βclosed
    ηclosed ηzero hs (fun x h => (hf x).preservesAt (bij x h))
    (fun y h => G.push_eq_of_sums h αdeg βdeg (fun t w e => h.2 t w ?_))
  intro x
  have := e x
  rw [f.hom.DTo_app x.property] at this
  exact this

end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
