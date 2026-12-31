module

public import OAI.NumberTheory.Langlands.Duality.EulerApprox
public import OAI.NumberTheory.Langlands.Duality.Constructors
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-! Compare reductions associated to a common real permutation representation. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open FRep ModSeq

variable {G I J : Type} [Group G] [Finite G] [Finite I] [Finite J]
variable [MulAction G I] [MulAction G J]
variable {p : ℕ} [Fact p.Prime] {δ : FRep (ZMod p) G → ℤ}

theorem index_of_permutation_lattice {A : Type} [AddCommGroup A] [Module.Finite ℤ A]
    (hδ : IsAdditive δ)
    (r : G →* AddMonoid.End A) (s : ModSeq p (fun g => r g))
    (f : A →+ (I → ℝ)) (hf : ∀ g x i, f (r g x) i = f x (g⁻¹ • i))
    (hspan : Submodule.span ℝ (Set.range f) = ⊤)
    (hdim : Module.finrank ℤ A = Nat.card I) :
    s.index δ = δ (perm (ZMod p) G I) := by
  obtain ⟨e, he, hi, _⟩ := permutation_lattice r f hf hspan hdim
  rw [← (permutation G I (intRed p)).index_incl hδ r s e he hi, index_permutation hδ]


theorem eq_of_real_iso (hδ : IsAdditive δ) (h : (perm ℝ G I).Iso (perm ℝ G J)) :
    δ (perm (ZMod p) G I) = δ (perm (ZMod p) G J) := by
  classical
  cases nonempty_fintype I
  have hd : Nat.card I = Nat.card J := by simpa using h.dim
  obtain ⟨e⟩ := h
  let E : (I → ℝ) ≃ₗ[ℝ] (J → ℝ) := e.toLinearEquiv
  let i : (I → ℤ) →+ (I → ℝ) := {
    toFun x j := x j
    map_add' := by intros; ext; simp
    map_zero' := by ext; simp
  }
  let r : G →* AddMonoid.End (I → ℤ) := {
    toFun g := {
      toFun x i := x (g⁻¹ • i)
      map_add' _ _ := rfl
      map_zero' := rfl
    }
    map_one' := by ext x i; change x ((1:G)⁻¹ • i) = x i; simp
    map_mul' g h := by ext x i; change x ((g*h)⁻¹ • i) = _; rw [mul_inv_rev, mul_smul]; rfl
  }
  rw [← index_permutation hδ (intRed p)]
  refine index_of_permutation_lattice hδ r _ (E.toLinearMap.toAddMonoidHom.comp i) ?_ ?_ ?_
  · exact fun g x j => congrFun (e.comm g (i x)) j
  · let b := (Pi.basisFun ℝ I).map E
    refine top_unique (b.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    change E (i _) = E _
    congr 1
    ext
    simp [i, Pi.single_apply]
  · simp [← hd, Nat.card_eq_fintype_card]

