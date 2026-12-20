module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankCone

/-!
# Untyped representation of lattice limits

For lattice-valued families typed on a lower interval a.e.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*}
variable {L : ι → Type*} {M : Type*}

section
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)]
variable [ValLat M] [OrderBot M]

/-- Interface for limits in upper-bounded regions of a lattice. The family of sources
`s` may be an arbitrary varying host (e.g., `X.full` in untyped `Sheet`). The relation
`R` need not be surjective onto the target region. -/
structure ValCone (l : Filter ι) (s : ∀ i, L i) (t : M)
    (R : (∀ i, L i) → M → Prop) (r : ι → ℝ := fun _ => 1) : Prop where
  bot : R ⊥ ⊥
  top : R s t
  src {xs x} : R xs x → ∀ᶠ i in l, xs i ≤ s i
  tgt {xs x} : R xs x → x ≤ t
  sup {xs x ys y} : R xs x → R ys y → R (xs ⊔ ys) (x ⊔ y)
  inf {xs x ys y} : R xs x → R ys y → R (xs ⊓ ys) (x ⊓ y)
  exists_rep {xs} : (∀ᶠ i in l, xs i ≤ s i) → ∃ x, R xs x
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  tendsto_len {xs x} : R xs x → Tendsto (fun i => r i * len (xs i)) l (𝓝 (len x))

end

namespace RankCone
variable [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)] [RankLat M]
variable {l : Filter ι} {r : ι → ℝ}
variable (c : RankCone l L M r)

/-- Representation as relation. -/
def Rep (xs : ∀ i, L i) (x : M) : Prop := c.lim xs = x

theorem valCone : ValCone l ⊤ ⊤ c.Rep r where
  bot := c.lim_bot
  top := c.lim_top
  src _ := .of_forall fun _ => le_top
  tgt _ := le_top
  sup := by rintro xs _ ys _ rfl rfl; exact c.lim_sup xs ys
  inf := by rintro xs _ ys _ rfl rfl; exact c.lim_inf xs ys
  exists_rep _ := ⟨_, rfl⟩
  nonneg := c.nonneg
  tendsto_len := by rintro xs _ rfl; exact c.tendsto_len xs

end RankCone

end OAI.NumberTheory.BSD.RADCOM
