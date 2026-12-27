module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.Unitary

/-!
# The irreducible characters of a finite group

`Irr G` is a concrete type indexing irreducible complex representations up to
equivalence (for finite `G`). The character is the identifier of an isomorphism
class. To each such identifier we attach a chosen unitary matrix model, indexed
using `Fin` of the dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Matrix
open scoped ComplexConjugate RepNotation

namespace BSD.Common

/-- An irreducible complex character, as an actual function. -/
@[ext] structure Irr (G : Type) [Group G] where
  char : G → ℂ
  exists_rep : ∃ A : FiniteRep ℂ G, A.ρ.IsIrreducible ∧ A.character = char

namespace Irr

variable {G : Type} [Group G]

/-- Construct from an irreducible representation. -/
def of {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) : Irr G :=
  ⟨ρ.character, FiniteRep.of ρ, h, rfl⟩

@[simp] lemma char_of {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) :
    (of ρ h).char = ρ.character := rfl

/-- The degree of an irreducible character. -/
def d (r : Irr G) : ℕ := r.exists_rep.choose.dim

/-- Matrix space for the representation of a character. -/
abbrev Mat (r : Irr G) := Matrix (Fin r.d) (Fin r.d) ℂ

@[simp] theorem char_one (r : Irr G) : r.char 1 = r.d := by
  rw [← r.exists_rep.choose_spec.2]
  exact Representation.char_one _

theorem d_pos (r : Irr G) : 0 < r.d := by
  let A := r.exists_rep.choose
  have hA : A.ρ.IsIrreducible := r.exists_rep.choose_spec.1
  let : Nontrivial A.ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
  let : Nontrivial A := A.ρ.asModuleEquiv.injective.nontrivial
  exact Module.finrank_pos (R := ℂ) (M := A)

instance (r : Irr G) : NeZero r.d := ⟨r.d_pos.ne'⟩

variable [Finite G]

theorem exists_unitary (r : Irr G) :
    ∃ U : G →* r.Mat, (∀ g, U g⁻¹ = (U g)ᴴ) ∧ ∀ g, (U g).trace = r.char g := by
  rw [← r.exists_rep.choose_spec.2]
  exact Representation.exists_unitary_model _

/-- A chosen unitary matrix representation of `r`. -/
def matrix (r : Irr G) : G →* r.Mat := r.exists_unitary.choose

theorem matrix_inv (r : Irr G) (g : G) : r.matrix g⁻¹ = (r.matrix g)ᴴ :=
  r.exists_unitary.choose_spec.1 _

@[simp] theorem trace_matrix (r : Irr G) (g : G) : (r.matrix g).trace = r.char g :=
  r.exists_unitary.choose_spec.2 _

/-- The column-vector representation corresponding to the matrix model. -/
def rep (r : Irr G) : Representation ℂ G (Fin r.d → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp r.matrix

theorem rep_apply (r : Irr G) (g : G) (x : Fin r.d → ℂ) :
    r.rep g x = r.matrix g *ᵥ x := rfl

@[simp] theorem character_rep (r : Irr G) : r.rep.character = r.char := by
  funext g
  unfold Representation.character
  change LinearMap.trace ℂ _ ((r.matrix g).toLin') = _
  simp

instance rep_irreducible (r : Irr G) : r.rep.IsIrreducible :=
  r.rep.irreducible_of_character_eq r.exists_rep.choose_spec.1
    (r.character_rep.trans r.exists_rep.choose_spec.2.symm)

theorem char_inv (r : Irr G) (g : G) : r.char g⁻¹ = conj (r.char g) := by
  rw [← character_rep]
  exact Representation.character_inv _ _

instance : One (Irr G) where
  one := of (Representation.line 1) (Representation.line_irreducible _)

@[simp] theorem one_char (g : G) : (1 : Irr G).char g = 1 :=
  Representation.character_line (k := ℂ) 1 _

@[simp] theorem d_one : (1 : Irr G).d = 1 := by
  have : ((1 : Irr G).d : ℂ) = 1 := by rw [← char_one, one_char]
  exact_mod_cast this

instance : Star (Irr G) where
  star r := of r.rep.dual ((r.rep.dual_irreducible_iff).mpr inferInstance)

@[simp] theorem star_char (r : Irr G) (g : G) : (star r).char g = conj (r.char g) := by
  change r.rep.dual.character g = _
  rw [Representation.char_dual, character_rep, char_inv]

instance : InvolutiveStar (Irr G) where
  star_involutive r := by ext; simp

@[simp] theorem d_star (r : Irr G) : (star r).d = r.d := by
  have : ((star r).d : ℂ) = r.d := by rw [← char_one, star_char, char_one, map_natCast]
  exact_mod_cast this

theorem nonempty_equiv_rep (r s : Irr G) : Nonempty (r.rep ≃ᵣ s.rep) ↔ r = s := by
  constructor
  · rintro ⟨e⟩
    apply Irr.ext
    rw [← character_rep, ← character_rep, Representation.char_iso e]
  · rintro rfl
    exact ⟨.refl _⟩

end Irr

namespace Irr

variable {G : Type} [Group G]

open scoped Classical in
theorem orthogonality [Fintype G] (r s : Irr G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, r.char g * s.char g⁻¹ =
      if r = s then 1 else 0 := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  simpa only [character_rep, nonempty_equiv_rep, eq_comm (a := s) (b := r)] using
    Representation.char_orthonormal (ρ := r.rep) (σ := s.rep)

/-- The linear functional taking multiplicity against an irreducible character. -/
def coeff [Finite G] (r : Irr G) : (G → ℂ) →ₗ[ℂ] ℂ :=
  letI := Fintype.ofFinite G
  { toFun := fun f => (Nat.card G : ℂ)⁻¹ * ∑ g, f g * r.char g⁻¹
    map_add' := by intros; simp [add_mul, Finset.sum_add_distrib, mul_add]
    map_smul' := by
      intro x f
      simp [mul_assoc, ← Finset.mul_sum]
      exact mul_left_comm _ _ _ }

theorem coeff_apply [inst : Fintype G] (r : Irr G) (f : G → ℂ) :
    r.coeff f = (Nat.card G : ℂ)⁻¹ * ∑ g, f g * r.char g⁻¹ := by
  rw [show inst = Fintype.ofFinite G from Subsingleton.elim ..]
  rfl

open scoped Classical in
theorem coeff_char [Finite G] (s r : Irr G) :
    s.coeff r.char = if r = s then 1 else 0 := by
  let := Fintype.ofFinite G
  rw [coeff_apply, orthogonality]

theorem linearIndependent_char [Finite G] :
    LinearIndependent ℂ (char (G := G)) := by
  classical
  rw [linearIndependent_iff']
  intro s a h i hi
  simpa [map_sum, coeff_char, hi] using congrArg i.coeff h

instance [Finite G] : Fintype (Irr G) :=
  letI := linearIndependent_char (G := G) |>.finite
  Fintype.ofFinite _

def fourier [Finite G] (r : Irr G) : (G → ℂ) →ₗ[ℂ] r.Mat :=
  letI := Fintype.ofFinite G
  { toFun := fun f => (Nat.card G : ℂ)⁻¹ • ∑ g, f g • r.matrix g⁻¹
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib, smul_add]
    map_smul' := by
      intro x f
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
      exact smul_comm _ _ _ }

theorem fourier_apply [inst : Fintype G] (r : Irr G) (f : G → ℂ) :
    r.fourier f = (Nat.card G : ℂ)⁻¹ • ∑ g, f g • r.matrix g⁻¹ := by
  rw [show inst = Fintype.ofFinite G from Subsingleton.elim ..]
  rfl

end Irr

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
