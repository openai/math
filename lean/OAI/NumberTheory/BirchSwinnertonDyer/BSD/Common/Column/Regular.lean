module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column

/-!
# Column on regular arrays

For the Tate representation. On arrays (covariant), projection gives the space
of maps from `τ`. We track also the absolute Galois action (`Γ`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Column

open scoped RepNotation

variable {k G T ι V Y : Type*} [Field k] [Group G] [Fintype G]
variable [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]
variable [AddCommGroup Y] [Module k Y]
variable [Fintype ι] {τ : Representation k G T}
variable (c : Column τ ι)
variable (e : Module.End k V)

def restrict (x : ι → G → V) : T →ₗ[k] LinearMap.range e :=
  e.rangeRestrict ∘ₗ c.sum x

def charts : (T →ₗ[k] LinearMap.range e) →ₗ[k] (ι → G → V) where
  toFun y i g := y (τ g (c.gen i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_charts (he : IsIdempotentElem e) (y : T →ₗ[k] LinearMap.range e) :
    c.restrict e (c.charts e y) = y := by
  refine LinearMap.ext fun t => Subtype.ext ?_
  let f := (LinearMap.range e).subtype ∘ₗ y
  change e (c.sum (fun i g => f (τ g (c.gen i))) t) = _
  rw [c.sample]
  exact (LinearMap.IsIdempotentElem.mem_range_iff he).mp (y t).property

theorem charts_restrict (x : ι → G → V) (i : ι) :
    c.charts e (c.restrict e x) i = c.sum (fun j g h => e (x j (h * g))) (c.gen i) := by
  funext h
  let pr : (G → V) →ₗ[k] V := LinearMap.proj h
  change e (c.sum x (τ h (c.gen i))) = pr (c.sum (fun j g h => e (x j (h * g))) _)
  rw [c.sum_act, c.map_sum, c.map_sum pr]
  rfl

variable {Γ : Type*} [Group Γ]

def regular (he : IsIdempotentElem e)
    (m : Module.End k Y) (a : Y ≃ₗ[k] (ι → G → V))
    (hm : ∀ y i, a (m y) i = c.sum (fun j g h => e (a y j (h * g))) (c.gen i))
    (q : Γ →* G) (ρ : Representation k Γ V) (σ : Representation k Γ Y)
    (ha : ∀ γ y i h, a (σ γ y) i h = ρ γ (a y i ((q γ)⁻¹ * h)))
    (hρ : ∀ γ x, e (ρ γ x) = ρ γ (e x))
    (hσ : ∀ γ y, m (σ γ y) = σ γ (m y)) :
    rangeRep σ m hσ ≃ᵣ (τ.pull q).linHom (rangeRep ρ e hρ) :=
  .ofLinearEquiv
    (splitRange (fun y => c.restrict e (a y)) (a.symm.toLinearMap ∘ₗ c.charts e)
      (by intro; simp [restrict_charts _ _ he])
      (by
        intro y
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
        funext i
        rw [hm, charts_restrict]))
    (fun γ y => LinearMap.ext fun t => Subtype.ext (by
      change e (c.sum (a (σ γ y)) t) = ρ γ (e (c.sum (a y) (τ (q γ⁻¹) t)))
      rw [map_inv, c.sum_act, ← hρ, c.map_sum (ρ γ)]
      rw [show a (σ γ y) = _ from funext fun i => funext (ha γ y i)]))

end Column
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
