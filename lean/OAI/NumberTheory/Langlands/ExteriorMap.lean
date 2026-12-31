module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import OAI.NumberTheory.Langlands.IsBC
import OAI.NumberTheory.Langlands.IsBC.Multilinear

/-!
# Semilinear maps on exterior powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Exterior

open exteriorPower Function

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module S P] {f : M →ₛₗ[σ] N}

section

variable {n : ℕ}

/-- Span induction from pure wedges. -/
@[elab_as_elim]
lemma induction {D : ⋀[R]^n M → Prop} (x : ⋀[R]^n M)
    (pure : ∀ w, D (ιMulti R n w)) (zero : D 0)
    (add : ∀ x y, D x → D y → D (x + y))
    (smul : ∀ (r : R) x, D x → D (r • x)) :
    D x := by
  have h : x ∈ Submodule.span R (Set.range (ιMulti R n)) := by rw [ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem _ a => obtain ⟨_,rfl⟩ := a; apply pure
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact smul _ _ hx

lemma ext {f g : ⋀[R]^n M →ₛₗ[σ] N}
    (h : ∀ w, f (ιMulti R n w) = g (ιMulti R n w)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using induction with
  | pure => apply h
  | zero => rw [map_zero,map_zero]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ hx => rw [map_smulₛₗ,map_smulₛₗ,hx]

end

variable (n : ℕ)
private lemma exists_map (f : M →ₛₗ[σ] N) :
    ∃ F : ⋀[R]^n M →ₛₗ[σ] ⋀[S]^n N, ∀ w, F (ιMulti R n w) = ιMulti S n (f ∘ w) := by
  let := Module.compHom (⋀[S]^n N) σ
  let h : M [⋀^Fin n]→ₗ[R] ⋀[S]^n N :=
    { toFun := fun w => ιMulti S n (f ∘ w)
      map_update_add' := by
        intro _ w i a b
        rw [comp_update, comp_update, comp_update, map_add, AlternatingMap.map_update_add]
      map_update_smul' := by
        intro _ w i c a
        rw [comp_update, comp_update, map_smulₛₗ, AlternatingMap.map_update_smul]
        rfl
      map_eq_zero_of_eq' := fun w _ _ hw =>
        (ιMulti S n).map_eq_zero_of_eq _ (congrArg f hw) }
  let l := alternatingMapLinearEquiv h
  exact ⟨{ l with map_smul' := fun c x => l.map_smul c x },
    alternatingMapLinearEquiv_apply_ιMulti h⟩

/-- The induced semilinear map on exterior powers. -/
@[no_expose] def map (f : M →ₛₗ[σ] N) : ⋀[R]^n M →ₛₗ[σ] ⋀[S]^n N :=
  (exists_map n f).choose

@[simp]
lemma map_ιMulti (f : M →ₛₗ[σ] N) (w : Fin n → M) :
    map n f (ιMulti R n w) = ιMulti S n (f ∘ w) :=
  (exists_map n f).choose_spec w

lemma map_linear (f : N →ₗ[S] P) :
    map n f = exteriorPower.map n f := by
  apply ext; simp
@[simp]
lemma map_id : map n (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  rw [map_linear, exteriorPower.map_id]

lemma map_comp {T Q : Type} [CommRing T] [AddCommGroup Q] [Module T Q]
    {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] Q)
    (f : M →ₛₗ[σ] N) :
    map n (g.comp f : M →ₛₗ[ρ] Q) = (map n g).comp (map n f) := by
  apply ext
  intro w
  rw [map_ιMulti,LinearMap.comp_apply,map_ιMulti,map_ιMulti]
  rfl

/-- Congruence on exterior powers. -/
def congr (e : N ≃ₗ[S] P) : ⋀[S]^n N ≃ₗ[S] ⋀[S]^n P :=
  LinearEquiv.ofLinearMap (map n e.toLinearMap) (map n e.symm.toLinearMap)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp]
lemma congr_ιMulti (e : N ≃ₗ[S] P) (w : Fin n → N) :
    congr n e (ιMulti S n w) = ιMulti S n (e ∘ w) := map_ιMulti _ e.toLinearMap _

@[simp] lemma congr_symm (e : N ≃ₗ[S] P) : (congr n e).symm = congr n e.symm := rfl

end OAI.NumberTheory.Langlands.Exterior
end
end

/-!
# Base change of exterior powers
-/

public section
namespace OAI.NumberTheory.Langlands.IsBC

open exteriorPower

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {f : M →ₛₗ[σ] N}

lemma exterior (hf : IsBC f) (n : ℕ) : IsBC (Exterior.map n f) := by
  intro P _ _ g
  let := Module.compHom P σ
  let g' : ⋀[R]^n M →ₗ[R] P := { g with map_smul' := g.map_smul' }
  obtain ⟨h,hh⟩ := hf.altLift (fun _ _ => rfl) (g'.compAlternatingMap (ιMulti R n))
  let l := alternatingMapLinearEquiv h
  have hl : l.comp (Exterior.map n f) = g := by
    apply Exterior.ext
    intro w
    rw [LinearMap.comp_apply, Exterior.map_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
    exact hh w
  refine ⟨l, DFunLike.congr_fun hl, fun l' hl' => ?_⟩
  have e : (l'.compAlternatingMap (ιMulti S n)).toMultilinearMap =
      (l.compAlternatingMap (ιMulti S n)).toMultilinearMap := by
    apply hf.mlExt
    intro w
    change l' (ιMulti S n (f ∘ w)) = l (ιMulti S n (f ∘ w))
    rw [← Exterior.map_ιMulti, hl', ← hl]; rfl
  exact Exterior.ext (DFunLike.congr_fun e)

end OAI.NumberTheory.Langlands.IsBC
end
