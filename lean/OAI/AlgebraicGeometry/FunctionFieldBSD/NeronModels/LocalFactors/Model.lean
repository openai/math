module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Unram
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Kummer
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Galois

/-! # H¹ inertia invariants modeled on a rational Tate module -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

variable {K : Type} [Field K]

/-- A model for the inertia invariants: rational Tate module and a
compatible endomorphism describing geometric Frobenius. -/
def Models (A : AGp (Sp K)) (Kv : Type) [Field Kv] [Algebra K Kv]
    (q ℓ : ℕ) [Fact ℓ.Prime] {M : Type*} [AddCommGroup M] (f : M →+ M) : Prop :=
  ∃ e : Tate.V M ℓ ≃ₗ[ℚ_[ℓ]] invSpace A Kv ℓ,
    ∀ σ : Gal Kv, geomFrob q σ → ∀ x,
      act A ℓ σ (e x) = q • (e (Tate.map ℓ f x)).val

variable {Kv : Type} [Field Kv] [Algebra K Kv] {A : AGp (Sp K)}
    {q ℓ : ℕ} [Fact ℓ.Prime]

lemma transfer {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {f : M →+ M} {g : N →+ N} (p : M →+ N)
    (h : Function.Bijective (Tate.map ℓ p))
    (comm : ∀ x, p (f x) = g (p x)) :
    Models A Kv q ℓ f ↔ Models A Kv q ℓ g := by
  let i := LinearEquiv.ofBijective _ h
  have w (x) : i (Tate.map ℓ f x) = Tate.map ℓ g (i x) :=
    Tate.map_comm _ comm x
  constructor
  · rintro ⟨e,he⟩
    refine ⟨i.symm.trans e, fun σ hσ x => ?_⟩
    obtain ⟨x,rfl⟩ := i.surjective x
    rw [← w, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      i.symm_apply_apply, i.symm_apply_apply]
    exact he σ hσ x
  · rintro ⟨e,he⟩
    refine ⟨i.trans e, fun σ hσ x => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, w]
    exact he σ hσ _

namespace Unram

variable {O k : Type} [CommRing O] [IsLocalRing O] [Field k] [Algebra O Kv]
    {r : O →+* k} (u : Unram Kv r)

def gen (K : Type) [Field K] [Algebra K Kv] : (Sp K).pt u.F :=
  Sp.pt ((algebraMap Kv u.F).comp (algebraMap K Kv))

lemma gen_map : (u.gen K).map u.τ = u.gen K := by
  unfold gen
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext fun _ => u.τ.commutes _)

private lemma gen_root : (u.gen K).map (algebraMap _ _) = rootPt K Kv := by
  rw [gen, Sp.pt_map, ← RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

lemma model [AGp.DualTheory] (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Models A Kv (Nat.card k) ℓ (A.map _ u.gen_map) := by
  obtain ⟨e, he⟩ := kummer Kv ℓ a hℓ
  let j := A.map _ u.gen_root
  let f := e.toLinearMap.comp (Tate.map ℓ j)
  have inj : Function.Injective f := e.injective.comp (tate_injective ..)
  have hr : f.range = invSpace A Kv ℓ := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩ σ hσ
      change act A ℓ σ (e (Tate.map ℓ j x)) = e (Tate.map ℓ j x)
      rw [he 1 σ ((geomFrob_one Kv σ).mpr hσ), one_smul,
        ← LinearMap.comp_apply, ← Tate.map_comp]
      have c : (A.map _ (root_stable σ)).comp j = j := AddMonoidHom.ext fun y =>
        (AGp.map_map _ u.gen_root _ (root_stable σ) y).trans
          (DFunLike.congr_fun (AGp.map_congr ((u.inertia_iff σ).mp hσ)) _)
      rw [c]
    · intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have : Algebra.IsAlgebraic u.F (AlgebraicClosure Kv) :=
        Algebra.IsAlgebraic.tower_top (K := Kv) _
      have : IsAlgClosure u.F (AlgebraicClosure Kv) := by
        constructor <;> infer_instance
      obtain ⟨z,hz⟩ := desc_V u.gen_root a.toGood hℓ x (by
        intro σ
        let τ : Gal Kv := σ.restrictScalars Kv
        have hi : inertia τ := (u.inertia_iff τ).mpr (RingHom.ext σ.commutes)
        have c := he 1 τ ((geomFrob_one Kv τ).mpr hi) x
        rw [hy τ hi, one_smul] at c
        exact e.injective c.symm)
      exact ⟨z, congrArg e hz⟩
  refine ⟨(LinearEquiv.ofInjective f inj).trans (.ofEq _ _ hr), fun σ hσ x => ?_⟩
  change act A ℓ σ (e (Tate.map ℓ j x)) =
    _ • e (Tate.map ℓ j (Tate.map ℓ (A.map _ u.gen_map) x))
  rw [he _ σ hσ]
  congr 2
  exact tate_square A ((u.geomFrob_iff σ).mp hσ) _

end Unram
end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
