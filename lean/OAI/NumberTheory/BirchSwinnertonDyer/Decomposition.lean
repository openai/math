module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr
import Mathlib.RepresentationTheory.Maschke

/-!
# Decomposition of characters

We give an induction principle on finite-dimensional representations of a finite
group in the nonmodular case; and the usual formula decomposing a complex character
with multiplicities recovered by averaging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module
open scoped RepNotation

namespace Subrepresentation
open _root_.Subrepresentation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}

/-- A pair of complements exhibits the representation as the direct sum. -/
def split (P Q : Subrepresentation ρ) (h : IsCompl P.toSubmodule Q.toSubmodule) :
    P.toRepresentation.prod Q.toRepresentation ≃ᵣ ρ :=
  .ofLinearEquiv (Submodule.prodEquivOfIsCompl _ _ h) <| by
    rintro g ⟨x,y⟩
    exact (map_add (ρ g) (x : V) (y : V)).symm

end Subrepresentation

namespace Representation
open _root_.Representation

section Monoid

variable {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)

lemma character_subsingleton [Subsingleton V] : ρ.character = 0 := by
  funext g
  rw [character, Subsingleton.elim (ρ g) 0, map_zero]; rfl

lemma character_prod {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] [FiniteDimensional k W] (σ : Representation k G W) :
    (ρ.prod σ).character = ρ.character + σ.character := by
  funext g
  exact DFunLike.congr_fun (LinearMap.trace_prodMap k V W) (ρ g, σ g)

end Monoid

theorem exists_complement {k G V : Type*} [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (P : Subrepresentation ρ) :
    ∃ Q : Subrepresentation ρ, IsCompl P.toSubmodule Q.toSubmodule := by
  have : ComplementedLattice (Subrepresentation ρ) :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.symm.complementedLattice
  obtain ⟨Q, h⟩ := exists_isCompl P
  exact ⟨Q, IsCompl.of_eq
    (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
    (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩

end Representation

namespace BSD.Common

namespace FiniteRep

variable {k G : Type} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- Induction on finite representations in good characteristic.
It suffices to treat irreducibles, check on zero, and prove stability under
direct sums (and equivalences). -/
@[elab_as_elim]
theorem induction {motive : FiniteRep k G → Prop} (A : FiniteRep k G)
    (zero : ∀ A, Subsingleton A.carrier → motive A)
    (irr : ∀ A, A.ρ.IsIrreducible → motive A)
    (prod : ∀ A B C, (A.ρ.prod B.ρ ≃ᵣ C.ρ) → motive A → motive B → motive C) :
    motive A := by
  induction hdim : A.dim using Nat.strong_induction_on generalizing A with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial A
    · exact zero _ ‹_›
    by_cases h : ∃ P : Subrepresentation A.ρ, P ≠ ⊥ ∧ P ≠ ⊤
    · obtain ⟨P, hp₁, hp₂⟩ := h
      obtain ⟨Q, hc⟩ := Representation.exists_complement P
      have hp : P.toSubmodule ≠ ⊤ :=
        fun h => hp₂ (Subrepresentation.toSubmodule_injective h)
      have hq : Q.toSubmodule ≠ ⊤ := by
        intro h
        apply hp₁
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k A)
        simpa [h] using hc.inf_eq_bot
      apply prod (of P.toRepresentation) (of Q.toRepresentation) A (P.split Q hc)
      · exact ih _ (Submodule.finrank_lt hp) _ rfl
      · exact ih _ (Submodule.finrank_lt hq) _ rfl
    · apply irr
      refine (isSimpleOrder_iff _).mpr ⟨⟨⊥, ⊤, fun he => ?_⟩, fun P => ?_⟩
      · exact (bot_ne_top (α := Submodule k A)) (congrArg Subrepresentation.toSubmodule he)
      · by_contra! he; exact h ⟨P, he⟩

end FiniteRep

namespace Irr

variable {G : Type} [Group G] [Finite G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Multiplicity of an irreducible. -/
def mult (r : Irr G) (ρ : Representation ℂ G V) : ℕ :=
  finrank ℂ (r.rep →ᵣ ρ)

variable [FiniteDimensional ℂ V]

lemma coeff_character (r : Irr G) (ρ : Representation ℂ G V) :
    r.coeff ρ.character = r.mult ρ := by
  let := Fintype.ofFinite G
  rw [coeff_apply, ← character_rep, Representation.character_hom_dim]
  rfl

private lemma decompose_aux (A : FiniteRep ℂ G) :
    A.character = ∑ r : Irr G, r.coeff A.character • r.char := by
  classical
  induction A using FiniteRep.induction with
  | zero A _ =>
    rw [show A.character = 0 from A.ρ.character_subsingleton]
    simp
  | irr A h =>
    let r := of A.ρ h
    rw [show A.character = r.char from rfl]
    simp [coeff_char]
  | prod A B C e hA hB =>
    have : C.character = A.character + B.character :=
      (Representation.char_iso e.symm).trans (Representation.character_prod ..)
    rw [this]
    simp_rw [map_add, add_smul, Finset.sum_add_distrib, ← hA, ← hB]

theorem decompose (ρ : Representation ℂ G V) (g : G) :
    ρ.character g = ∑ r : Irr G, (r.mult ρ : ℂ) * r.char g := by
  have h : ρ.character = ∑ r : Irr G, r.coeff ρ.character • r.char :=
    decompose_aux (FiniteRep.of ρ)
  simpa [coeff_character] using congrFun h g

end Irr
end BSD.Common

namespace Representation
open _root_.Representation

/-- Character of a permutation representation as a fixed-point count. -/
theorem character_ofMulAction (k : Type*) [Field k] {G : Type*} [Monoid G]
    (X : Type*) [MulAction G X] [Finite X] (g : G) :
    (ofMulAction k G X).character g = Nat.card {x : X // g • x = x} := by
  classical
  let := Fintype.ofFinite X
  let b := MonoidAlgebra.basis X k
  have h (x : X) : ofMulAction k G X g (b x) = b (g • x) :=
    ofMulAction_single g x 1
  rw [character, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  simp_rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, b.repr_self_apply]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem character_leftRegular (k : Type*) [Field k] {G : Type*} [Group G]
    [Finite G] (g : G) [Decidable (g = 1)] :
    (leftRegular k G).character g = if g = 1 then (Nat.card G : k) else 0 := by
  classical
  let := Fintype.ofFinite G
  rw [leftRegular, character_ofMulAction, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : g = 1 <;> simp [smul_eq_mul, h, Nat.card_eq_fintype_card]

end Representation

namespace BSD.Common.Irr

variable {G : Type} [Group G] [Finite G]

theorem mult_regular (r : Irr G) :
    r.mult (Representation.leftRegular ℂ G) = r.d := by
  classical
  let := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  rw [← coeff_character, coeff_apply]
  simp [Representation.character_leftRegular, NeZero.ne]

/-- Regular character kernel. -/
theorem sum_d_mul_char (g : G) [Decidable (g = 1)] :
    ∑ r : Irr G, (r.d : ℂ) * r.char g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  rw [← Representation.character_leftRegular, decompose]
  simp_rw [mult_regular]

theorem sum_d_sq : ∑ r : Irr G, r.d ^ 2 = Nat.card G := by
  classical
  have : ∑ r : Irr G, (r.d : ℂ) ^ 2 = Nat.card G := by
    simpa [sq] using sum_d_mul_char (1 : G)
  exact_mod_cast this

end BSD.Common.Irr

end OAI.NumberTheory.BirchSwinnertonDyer
