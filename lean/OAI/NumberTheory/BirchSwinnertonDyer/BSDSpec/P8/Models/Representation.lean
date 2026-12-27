module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
import Mathlib.RingTheory.Algebraic.Cardinality
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Warp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

/-!
# Algebraic models for representations, and field choices for the local readings
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD BSD.Common BSDSpec.Abelian
open scoped TensorProduct


section
open scoped RepNotation
variable {G : Type} [Group G] [Fintype G]
variable {F : Type} [Field F] [CharZero F] [Algebra F ℂ] [IsAlgClosed F]
open _root_.Representation Representation

lemma simple_ext (A : FiniteRep F G) (h : A.ρ.IsIrreducible) :
    (A.ρ.baseChange ℂ).IsIrreducible := by
  rw [Representation.irreducible_iff] at h ⊢
  simpa only [map_mul, map_sum, map_inv₀, map_natCast, map_one, character_baseChange] using
    congrArg (algebraMap F ℂ) h

variable (F)

/-- The splitting of F[G] into simples supplies every simple over ℂ too. -/
lemma simple_model (r : Irr G) :
    ∃ A : FiniteRep F G, r.char = (A.ρ.baseChange ℂ).character := by
  classical
  by_contra! h
  have him (A : FiniteRep F G) : r.coeff (A.ρ.baseChange ℂ).character = 0 := by
    induction A using FiniteRep.induction with
    | zero A hA =>
      have : (A.ρ.baseChange ℂ).character = 0 := by
        ext g
        simp [character_subsingleton]
      rw [this, map_zero]
    | irr A hA =>
      let s := Irr.of _ (simple_ext A hA)
      change r.coeff s.char = 0
      rw [Irr.coeff_char, _root_.ite_eq_right]
      intro he
      exact h A (congrArg Irr.char he.symm)
    | prod A B C e ha hb =>
      have he := character_eq_iff.mpr ⟨e⟩
      have : (C.ρ.baseChange ℂ).character =
          (A.ρ.baseChange ℂ).character + (B.ρ.baseChange ℂ).character := by
        ext g
        simp only [Pi.add_apply, character_baseChange, ← he, character_prod, map_add]
      rw [this, map_add, ha, hb, add_zero]
  specialize him (.of (leftRegular F G))
  change r.coeff ((leftRegular F G).baseChange ℂ).character = 0 at him
  have he : ((leftRegular F G).baseChange ℂ).character = (leftRegular ℂ G).character := by
    funext g
    rw [character_baseChange, character_leftRegular, character_leftRegular]
    split <;> simp
  rw [he, Irr.coeff_character, Irr.mult_regular] at him
  exact (Nat.cast_ne_zero.mpr r.d_pos.ne') him

lemma model (B : FiniteRep ℂ G) :
    ∃ A : FiniteRep F G, B.ρ.character = (A.ρ.baseChange ℂ).character := by
  induction B using FiniteRep.induction with
  | zero B hB =>
    let τ := trivial F G (Fin 0 → F)
    refine ⟨.of τ, ?_⟩
    change _ = (τ.baseChange ℂ).character
    ext g
    simp [character_subsingleton]
  | irr B h => exact simple_model F (Irr.of _ h)
  | prod A B C e ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    refine ⟨.of (a.ρ.prod b.ρ), ?_⟩
    change _ = ((a.ρ.prod b.ρ).baseChange ℂ).character
    rw [← character_eq_iff.mpr ⟨e⟩, character_prod, ha, hb]
    ext g
    simp only [Pi.add_apply, character_baseChange, character_prod, map_add]
end

local instance : IsAlgClosure ℚ k := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

variable {G T : Type} [Group G] [AddCommGroup T] [Module ℂ T]
open _root_.Representation Representation

public theorem model_exists [Finite G] [FiniteDimensional ℂ T]
    (τ : Representation ℂ G T) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
      (a : Representation k G V), ModelsRep τ a := by
  let := Fintype.ofFinite G
  obtain ⟨A,h⟩ := model k (.of τ)
  exact ⟨A.carrier, _, _, A.ρ, inferInstance, character_eq_iff.mp h⟩

public theorem model_unique [Finite G] [FiniteDimensional ℂ T] (τ : Representation ℂ G T)
    {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : Representation k G V) (b : Representation k G W)
    (ha : ModelsRep τ a) (hb : ModelsRep τ b) :
    Nonempty (Representation.Equiv a b) := by
  have := ha.1
  have := hb.1
  have h : (a.baseChange ℂ).character = (b.baseChange ℂ).character :=
    (character_eq_iff.mpr ha.2).symm.trans (character_eq_iff.mpr hb.2)
  apply character_eq_iff.mp
  funext g
  apply (algebraMap k ℂ).injective
  rw [← character_baseChange, ← character_baseChange, h]

lemma transport {L : Type} [Field L] [Algebra ℂ L] [FiniteDimensional ℂ T]
    (τ : Representation ℂ G T) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module L V) (_ : FiniteDimensional L V)
      (τ' : Representation L G V),
      ∀ g, τ'.character g = algebraMap ℂ L (τ.character g) :=
  ⟨_, _, _, inferInstance, τ.baseChange L, τ.character_baseChange L⟩

public theorem conjugates [FiniteDimensional ℂ T] (τ : Representation ℂ G T)
    (σ : ℂ ≃+* ℂ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (τ' : Representation ℂ G V),
      ∀ g, τ'.character g = σ (τ.character g) :=
  @transport _ _ _ _ _ _ _ σ.toRingHom.toAlgebra _ τ

public theorem realize : Realizations := by
  intro ℓ
  obtain ⟨w⟩ : Nonempty (Warp ℓ) := inferInstance
  refine ⟨⟨w.iso.symm.toRingHom.comp (algebraMap k ℂ)⟩, fun i => ?_⟩
  have : Countable k := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ k).trans (by simp)
  obtain ⟨σ,h⟩ := Plate.complex_conjugate_embeddings (w.iso.toRingHom.comp i)
    (algebraMap k ℂ) (RingHom.injective _) (RingHom.injective _)
  let j := w.iso.trans σ
  let := (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)).toAlgebra
  exact ⟨inferInstance, { j with commutes' := fun _ => rfl }, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
