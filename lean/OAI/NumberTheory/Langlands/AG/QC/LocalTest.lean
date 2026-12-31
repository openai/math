module

public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalProperties.Submodule
import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Testing on local rings

Equality, surjectivity and isomorphism for maps of quasi-coherent modules
can be tested at points valued in local rings. No scheme assumptions on
the space are necessary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}
variable {A : CommAlgCat.{0} k} {x : X A}

/-- Equality of module elements can be tested by semilinear maps over all
maps to local rings. -/
lemma eq_of_local_test {P : Type} [AddCommGroup P] [Module A P] (p p' : P)
    (h : ∀ (B : CommAlgCat.{0} k) [IsLocalRing B] (φ : A ⟶ B)
      (Q : Type) [AddCommGroup Q] [Module B Q] (g : P →ₛₗ[(φ.hom : A →+* B)] Q),
      g p = g p') : p = p' := by
  apply Module.eq_of_localization_maximal (R := A) _
    (fun I _ => LocalizedModule.mkLinearMap I.primeCompl P)
  intro I _
  let B := Localization.AtPrime I
  exact h (CommAlgCat.of k B)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B))
    (LocalizedModule I.primeCompl P)
    (toSL B (LocalizedModule.mkLinearMap I.primeCompl P))

lemma eq_of_map_local (m n : M.obj x)
    (h : ∀ (B : CommAlgCat.{0} k) [IsLocalRing B] (φ : A ⟶ B),
      M.map φ rfl m = M.map φ rfl n) : m = n := by
  apply eq_of_local_test (A := A)
  intro B _ φ Q _ _ g
  have bc := M.isBC (x := x) φ rfl
  rw [← bc.lift_apply g m, ← bc.lift_apply g n, mapL_apply, mapL_apply, h]

lemma hom_ext_local {f g : M ⟶ N}
    (h : ∀ (A : CommAlgCat.{0} k) [IsLocalRing A] (x : X A) (m : M.obj x),
      f.app x m = g.app x m) : f = g := by
  refine hom_ext fun A x m => eq_of_map_local _ _ ?_
  intro B _ φ
  rw [← f.naturality, ← g.naturality]
  exact h ..

lemma Hom.app_injective_of_local (f : M ⟶ N)
    (h : ∀ (B : CommAlgCat.{0} k) [IsLocalRing B] (y : X B),
      Function.Injective (f.app y)) (x : X A) :
    Function.Injective (f.app x) := by
  intro m n eq
  refine eq_of_map_local _ _ fun B _ φ => h B _ ?_
  rw [f.naturality, f.naturality, eq]

lemma Hom.mem_range_of_local (f : M ⟶ N) (n : N.obj x)
    (h : ∀ (B : CommAlgCat.{0} k) [IsLocalRing B] (φ : A ⟶ B),
      N.map φ rfl n ∈ Set.range (f.app (X.map φ x))) :
    n ∈ Set.range (f.app x) := by
  let S := LinearMap.range (f.appL x)
  suffices S.mkQ n = 0 from (Submodule.Quotient.mk_eq_zero S).mp this
  apply eq_of_local_test (A := A)
  intro B _ φ Q _ _ g
  rw [map_zero]
  let l := (N.isBC (x := x) φ rfl).lift (g.comp S.mkQ)
  have hl (n) : l (N.map φ rfl n) = g (S.mkQ n) :=
    (N.isBC φ rfl).lift_apply (g.comp S.mkQ) n
  have hl0 : l.comp (f.appL (X.map φ x)) = 0 := by
    refine (M.isBC φ rfl).ext fun m => ?_
    have hm : S.mkQ (f.app x m) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ⟨m, rfl⟩
    rw [LinearMap.comp_apply, Hom.appL_apply, mapL_apply, f.naturality, hl, hm, map_zero]
    rfl
  obtain ⟨m, hm⟩ := h B φ
  rw [← hl, ← hm]
  exact DFunLike.congr_fun hl0 m

lemma Surjective.of_local {f : M ⟶ N}
    (h : ∀ (A : CommAlgCat.{0} k) [IsLocalRing A] (x : X A),
      Function.Surjective (f.app x)) : Surjective f :=
  fun _ _ n => f.mem_range_of_local n (fun B _ _ => h B _ _)

lemma isIso_of_local (f : M ⟶ N)
    (h : ∀ (A : CommAlgCat.{0} k) [IsLocalRing A] (x : X A),
      Function.Bijective (f.app x)) : IsIso f :=
  isIso_of_app_bijective f fun _ x =>
    ⟨f.app_injective_of_local (fun A _ y => (h A y).1) x,
      Surjective.of_local (fun A _ y => (h A y).2) x⟩

end QC

end OAI.NumberTheory.Langlands.AG
