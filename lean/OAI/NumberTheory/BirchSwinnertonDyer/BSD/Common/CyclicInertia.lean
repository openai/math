module

public import Mathlib.RepresentationTheory.Invariants

/-!
# The normalizer acting on the inertia invariants

Basic definition, used to take characteristic polynomials of Frobenius
on invariants even when global inertia is not normal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V) (I : Subgroup G)

/-- The submodule fixed by a subgroup. -/
abbrev inertiaSpace : Submodule k V :=
  Representation.invariants (ρ.comp I.subtype)

theorem mem_inertiaSpace {x : V} :
    x ∈ inertiaSpace ρ I ↔ ∀ i ∈ I, ρ i x = x :=
  ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

/-- Action of the normalizer of inertia on the inertia invariants. -/
def inertiaRep : Representation k (Subgroup.normalizer (I : Set G)) (inertiaSpace ρ I) :=
  Representation.subrepresentation
    (ρ.comp (Subgroup.normalizer (I : Set G)).subtype) _
    (by
      rintro ⟨g, hg⟩ x hx ⟨i, hi⟩
      change ρ i (ρ g x) = _
      have hi' := (Subgroup.mem_normalizer_iff''.mp hg i).mp hi
      have hv := (mem_inertiaSpace ρ I).mp hx _ hi'
      simpa using congr(ρ g $hv))

@[simp] theorem inertiaRep_apply (g : Subgroup.normalizer (I : Set G)) (x : inertiaSpace ρ I) :
    (inertiaRep ρ I g x : V) = ρ g x := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
