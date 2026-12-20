module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ValProper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Place

/-!
# Test common zeros at rational points

On a proper space over a local ring, a set of sections of lines is
base-point-free iff so on points over the algebraic closure of the residue
field. This will also apply to infinite products. Here "proper" is the
valuative property.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open IsLocalRing Space

variable {A : Type} [CommRing A] {X : Space A} [X.ValProper]

omit [X.ValProper] in
private theorem zero_test {R S : LR A} {x : X R} (f : R →ₐ[A] S)
    {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) :
    s (X.mapOne f x) = 0 ↔ f (s x) = 0 := by
  rw [Space.mapOne, Line.mem_sects_grid.mp hs]
  exact Units.mul_right_eq_zero _

section Local

variable [IsLocalRing A]
variable (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] [IsLocalHom (algebraMap A k)]

/-- Any point specializes to a residue point in that every line section
non-unit on the point vanishes at the residue point. -/
theorem Space.exists_section_specialization {R : LR A} (x : X R) :
    ∃ y : X (LR.of A k), ∀ (L : Line X) (s : X.Fn), s ∈ L.sects →
      ¬ IsUnit (s x) → s y = 0 := by
  let r : R →ₐ[A] ResidueField R := Ideal.Quotient.mkₐ _ _
  let z : X (LR.of A (ResidueField R)) := X.mapOne r x
  obtain ⟨V,i,p,hi,hp⟩ :=
    Place.exists_place (algebraMap A (ResidueField R)) (algebraMap A k)
  let := i.toAlgebra
  let f : V →ₐ[A] ResidueField R := ⟨V.subtype, hi⟩
  let g : V →ₐ[A] k := ⟨p, hp⟩
  obtain ⟨u,e⟩ := (ValProper.bijective (X := X) V f fun _ => rfl).2 z
  refine ⟨X.mapOne g u, ?_⟩
  intro L s hs hn
  have hz : s z = 0 := by
    unfold z
    rw [zero_test _ hs]
    change residue R (s x) = 0
    rwa [← not_ne_iff, residue_ne_zero_iff_isUnit]
  rw [← e, zero_test _ hs] at hz
  have hu : s u = 0 := V.subtype_injective hz
  rw [zero_test _ hs, hu, map_zero]

theorem Line.unit_iff_closed_point {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) :
    IsUnit s ↔ ∀ x : X (LR.of A k), s x ≠ 0 := by
  rw [Fn.isUnit_iff]
  constructor
  · exact fun h x => (h x).ne_zero
  intro h R x
  by_contra hn
  obtain ⟨y,hy⟩ := Space.exists_section_specialization k x
  exact h y (hy _ _ hs hn)

theorem bpf_iff_closed_point {L M : Line X} {s t : X.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    Bpf s t ↔ ∀ x : X (LR.of A k), s x = 0 → t x ≠ 0 := by
  constructor
  · rw [bpf_iff_no_common_zero hs ht]
    exact fun h x => h x
  intro h R x
  by_contra! hn
  obtain ⟨y,hy⟩ := Space.exists_section_specialization k x
  exact h y (hy _ _ hs hn.1) (hy _ _ ht hn.2)

end Local

variable {K : Type} [Field K] [IsAlgClosed K] {Y : Space K} [Y.ValProper]

theorem Line.unit_iff_point {L : Line Y} {s : Y.Fn} (hs : s ∈ L.sects) :
    IsUnit s ↔ ∀ x : Y (LR.of K K), s x ≠ 0 :=
  Line.unit_iff_closed_point K hs

theorem bpf_iff_point {L M : Line Y} {s t : Y.Fn}
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    Bpf s t ↔ ∀ x : Y (LR.of K K), s x = 0 → t x ≠ 0 :=
  bpf_iff_closed_point K hs ht

end OAI.NumberTheory.BSD.RADCOM.AG
