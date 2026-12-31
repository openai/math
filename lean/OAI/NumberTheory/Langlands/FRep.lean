module

public import OAI.NumberTheory.Langlands.FRep.Action
public import OAI.NumberTheory.Langlands.PeriodRings

/-!
# Period spaces, admissibility predicates and filtration

`X` denotes an E-linear representation of a group G with a map
`i : G →* Gp p` to the absolute Galois group of ℚ_p (in applications
an open embedding). We use ordinary Qp-linear, not completed, tensors.
The coefficient field need not be finite over ℚ_p for these definitions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

section

variable (i : G →* Gp p)

/-- The fixed field of the image of `i`. -/
def fixedBase : IntermediateField ℚ_[p] (QpBar p) :=
  IntermediateField.fixedField i.range

abbrev BdRPlus.rep : Representation ℚ_[p] G (BdRPlus p) :=
  (Representation.ofDistribMulAction ℚ_[p] (Gp p) (BdRPlus p)).comp i

abbrev BdR.rep : Representation ℚ_[p] G (BdR p) :=
  (Representation.ofDistribMulAction ℚ_[p] (Gp p) (BdR p)).comp i

abbrev BCris.rep : Representation ℚ_[p] G (BCris p) :=
  (Representation.ofDistribMulAction ℚ_[p] (Gp p) (BCris p)).comp i

abbrev BSt.rep : Representation ℚ_[p] G (BSt p) :=
  (Representation.ofDistribMulAction ℚ_[p] (Gp p) (BSt p)).comp i

end

namespace FRep

variable {E : Type} [Field E] [Algebra ℚ_[p] E]
variable (X : FRep E G) (i : G →* Gp p)

/-- The period space for de Rham periods. -/
abbrev DdR := X.periods (BdR.rep i)

/-- The period space for crystalline periods. -/
abbrev DCris := X.periods (BCris.rep i)

/-- The period space for semistable periods. -/
abbrev DSt := X.periods (BSt.rep i)

/-- Admissibility for de Rham periods. -/
def DRAdmissible : Prop := X.Admissible (BdR.rep i)

/-- Admissibility for crystalline periods. -/
def CrisAdmissible : Prop := X.Admissible (BCris.rep i)

/-- Admissibility for semistable periods. -/
def StAdmissible : Prop := X.Admissible (BSt.rep i)

/-- Potential semistability, i.e. admissibility on some open subgroup. -/
def PotStAdmissible [TopologicalSpace G] : Prop :=
  ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (X.comp H.subtype).StAdmissible (i.comp H.subtype)

end FRep

/-- The `n`th filtration lattice of BdR. -/
def BdR.fil (p : ℕ) [Fact p.Prime] (n : ℤ) : Submodule ℚ_[p] (BdR p) :=
  ((LinearMap.mul ℚ_[p] (BdR p) (BdR.t p ^ n)).comp
    (IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p)).toLinearMap).range

section

variable (k E X : Type) [Field k] [Field E] [Algebra k E] [AddCommGroup X] [Module E X]

/-- The simultaneous eigenspace in a period tensor. -/
def PT.fiber {R A : Type} [CommRing A] [Algebra k A]
    (c : R → A) (τ : R → E) : Submodule E (PT k E X A) where
  carrier := {x | ∀ r : R, PT.rmul k E X (c r) x = (τ r) • x}
  zero_mem' _ := by rw [map_zero, smul_zero]
  add_mem' hx hy r := by rw [map_add, hx r, hy r, smul_add]
  smul_mem' e _ hx r := by rw [map_smul, hx r, smul_comm]

end

section

variable (p : ℕ) [Fact p.Prime] (E X : Type) [Field E] [Algebra ℚ_[p] E]
variable [AddCommGroup X] [Module E X]

/-- Filtration lattice on period tensor. -/
def PT.fil (n : ℤ) : Submodule E (PT ℚ_[p] E X (BdR p)) :=
  (PT.map LinearMap.id (BdR.fil p n).subtype).range

end

namespace FRep

variable {E : Type} [Field E] [Algebra ℚ_[p] E]
variable (X : FRep E G) (i : G →* Gp p)

/-- The de Rham filtration, as a subspace of the period tensor.
For the filtration as a submodule of `DdR` itself, take a comap. -/
def DdRFil (n : ℤ) := X.DdR i ⊓ PT.fil p E X n

/-- Component of `DdR` at an embedding. -/
def DdRFiber (τ : fixedBase i →ₐ[ℚ_[p]] E) :=
  X.DdR i ⊓ PT.fiber ℚ_[p] E X (fun a : fixedBase i => algebraMap (QpBar p) (BdR p) a) τ

end FRep
end OAI.NumberTheory.Langlands
