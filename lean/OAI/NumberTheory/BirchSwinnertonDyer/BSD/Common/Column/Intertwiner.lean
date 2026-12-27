module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column

/-!
# Column trick on representations

In a module, the column projector retains the intertwiner space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Column

open scoped RepNotation

variable {k G T ι V Y : Type*} [Field k] [Group G] [Fintype G]
variable [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]
variable [AddCommGroup Y] [Module k Y]
variable [Fintype ι] {τ : Representation k G T}
variable (c : Column τ ι)
variable (e : Module.End k V) (he : IsIdempotentElem e)
variable (σ : Representation k G V) (hσ : ∀ g x, e (σ g x) = σ g (e x))

def onto (x : ι → V) : τ →ᵣ rangeRep σ e hσ :=
  ⟨e.rangeRestrict ∘ₗ c.sum (fun i g => σ g (x i)), fun g => LinearMap.ext fun t =>
    Subtype.ext (by
      change e (c.sum _ (τ g t)) = σ g (e (c.sum _ t))
      rw [← hσ, c.sum_act, c.map_sum (σ g)]
      simp only [map_mul, Module.End.mul_apply])⟩

def fromHom : (τ →ᵣ rangeRep σ e hσ) →ₗ[k] (ι → V) where
  toFun y i := y (c.gen i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include he in
theorem onto_fromHom (y : τ →ᵣ rangeRep σ e hσ) :
    c.onto e σ hσ (c.fromHom e σ hσ y) = y := by
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun t => Subtype.ext ?_
  let f := (LinearMap.range e).subtype ∘ₗ y.toLinearMap
  change e (c.sum (fun i g => σ g (f (c.gen i))) t) = f t
  have hf (g : G) (t : T) : f (τ g t) = σ g (f t) :=
    congrArg Subtype.val (y.isIntertwining _ _ g t)
  simp_rw [← hf]
  rw [c.sample]
  exact (LinearMap.IsIdempotentElem.mem_range_iff he).mp (y t).property

/-- If `m` has column action in coordinates `a`, its image is the intertwiner space. -/
def intertwiner (he : IsIdempotentElem e)
    (m : Module.End k Y) (a : Y ≃ₗ[k] (ι → V))
    (hm : ∀ y i, a (m y) i = c.sum (fun j g => e (σ g (a y j))) (c.gen i)) :
    LinearMap.range m ≃ₗ[k] (τ →ᵣ rangeRep σ e hσ) :=
  splitRange (fun y => c.onto e σ hσ (a y)) (a.symm.toLinearMap ∘ₗ c.fromHom e σ hσ)
    (by intro; simp [onto_fromHom _ _ he])
    (by
      intro y
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
      funext i
      rw [hm, ← c.map_sum]
      rfl)

end Column
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
