module

public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# Observability adapted to scalar gauge
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress

variable (A : Type) [CommRing A] {M : Type} [AddCommGroup M] [Module k M] [Module A M]

/-- Families generating the same `A`-submodule. -/
def linked {B : Type} (x y : B → M) : Prop :=
  ∀ S : Submodule A M, (∀ b, x b ∈ S) ↔ (∀ b, y b ∈ S)

def sees (I : Submodule k M) {n : ℕ} (p : M →ₗ[k] (Fin n → k)) : Prop :=
  ∀ {B : Type} (x y : B → M), linked A x y → (∀ b, p (x b) = 0) → (∀ b, y b ∈ I) →
    x = 0 ∧ y = 0

variable [Algebra k A] [IsScalarTower k A M] [FiniteDimensional k M] [IsAlgClosed k]


lemma drop (H : Submodule A M) (ne : H ≠ ⊥) :
    ∃ P : Submodule A M, ¬ H ≤ P ∧ ∃ f : M →ₗ[k] k, ∀ x ∈ H, f x = 0 → x ∈ P := by
  have : Nontrivial H := Submodule.nontrivial_iff_ne_bot.mpr ne
  have : Module.Finite k H := inferInstanceAs (Module.Finite k (H.restrictScalars k))
  have := Module.Finite.of_restrictScalars_finite k A H
  obtain ⟨U,hU,-⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule A H)).resolve_left bot_ne_top
  refine ⟨U.map H.subtype, fun e => hU.1 (top_unique ?_), ?_⟩
  · intro x _
    obtain ⟨y,hy,yx⟩ := e x.property
    exact H.subtype_injective yx ▸ hy
  have := isSimpleModule_iff_isCoatom.mpr hU
  have : Module.Finite k (H ⧸ U) :=
    Module.Finite.of_surjective (U.mkQ.restrictScalars k) U.mkQ_surjective
  let e : (H ⧸ U) ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _
    ((IsSimpleModule.finrank_eq_one_of_isMulCommutative A _ k).trans (by simp))
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (p := H.restrictScalars k)
    (e.toLinearMap ∘ₗ U.mkQ.restrictScalars k)
  refine ⟨f, fun x hx zero => ⟨⟨x,hx⟩, ?_, rfl⟩⟩
  have eq : e (U.mkQ ⟨x,hx⟩) = 0 :=
    (DFunLike.congr_fun hf.symm ⟨x,hx⟩).trans zero
  simpa using eq


lemma observe (I : Submodule k M) {n : ℕ} (dim : finrank k I ≤ n) :
    ∃ p : M →ₗ[k] (Fin n → k), sees A I p := by
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    let H := Submodule.span A (I : Set M)
    have sub : I ≤ H.restrictScalars k := fun _ hx => Submodule.subset_span hx
    by_cases ne : H = ⊥
    · refine ⟨0,fun x y h _ hy => ?_⟩
      have hy' : ∀ b, y b ∈ (⊥ : Submodule A M) := ne ▸ fun b => sub (hy b)
      exact ⟨funext ((h _).mpr hy'),funext hy'⟩
    obtain ⟨P,nle,f,hf⟩ := drop (k := k) A H ne
    have lt : I ⊓ P.restrictScalars k < I :=
      lt_of_le_not_ge inf_le_left fun h => nle (Submodule.span_le.mpr (le_inf_iff.mp h).2)
    have small := Submodule.finrank_lt_finrank_of_lt lt
    obtain _|n := n; · omega
    obtain ⟨p,hp⟩ := ih n (by omega) _ (Nat.le_of_lt_succ (small.trans_le dim))
    refine ⟨LinearMap.pi (Fin.cases f (fun i => LinearMap.proj i ∘ₗ p)), fun x y h hx hy => ?_⟩
    have hx' b := hf _ ((h H).mpr (fun b => sub (hy b)) b) (congrFun (hx b) 0)
    exact hp x y h (fun b => funext fun i => congrFun (hx b) i.succ)
      (fun b => ⟨hy b, (h P).mp hx' b⟩)

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
