module
public import Mathlib.Order.Filter.Tendsto

/-! # A filter for uniform estimates -/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity
open Filter

variable {ι α β : Type*}

/-- Filter on pairs `(i,x)` for statements "asymptotically in `i`, uniformly in `x ∈ s i`". -/
def wide (l : Filter ι) (s : ι → Set α) : Filter (ι × α) :=
  comap Prod.fst l ⊓ 𝓟 {z | z.2 ∈ s z.1}

variable {l : Filter ι} {s : ι → Set α}

theorem eventually_wide {P : ι × α → Prop} :
    (∀ᶠ z in wide l s, P z) ↔ ∀ᶠ i in l, ∀ x ∈ s i, P (i, x) := by
  rw [wide, eventually_inf_principal, eventually_comap]
  refine ⟨fun h => h.mono fun i hi x => hi (i,x) rfl, fun h => h.mono ?_⟩
  rintro _ hi ⟨i,x⟩ rfl
  exact hi x

theorem wide_fst : Tendsto Prod.fst (wide l s) l :=
  tendsto_iff_comap.mpr inf_le_left

theorem wide_mem : ∀ᶠ z in wide l s, z.2 ∈ s z.1 :=
  eventually_wide.mpr (Eventually.of_forall fun _ _ h => h)

theorem tendsto_wide {k : Filter β} {f : β → ι × α} :
    Tendsto f k (wide l s) ↔ Tendsto (fun x => (f x).1) k l ∧
      ∀ᶠ x in k, (f x).2 ∈ s (f x).1 := by
  rw [wide, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity
