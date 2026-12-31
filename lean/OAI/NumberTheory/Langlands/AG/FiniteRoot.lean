module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import Mathlib.FieldTheory.IsPerfectClosure

/-!
# Finite root generators

Small interface to `ChartBuild.pfg`. Also utilities for affine ring maps
that are injective and whose image contains a Frobenius power of each
target element. These give perfect equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


open Function Space

class FiniteRoot (k : Type) [Field k] : Prop where
  generators (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
      {B : CommAlgCat.{0} k} (h : Charted (Spec B)) :
    ∃ s : Set B, s.Finite ∧ ∀ x : B, ∃ n : ℕ, x ^ (p ^ n) ∈ Algebra.adjoin k s

variable {k : Type} [Field k]
variable {A B : CommAlgCat.{0} k}

structure RootedIn (p : ℕ) (φ : A ⟶ B) : Prop where
  inj : Injective φ.hom
  pow (b : B) : ∃ (e : ℕ) (a : A), φ.hom a = b ^ (p ^ e)

lemma RootedIn.perfectEquiv {p : ℕ} [Fact p.Prime] [CharP k p] {φ : A ⟶ B}
    (h : RootedIn p φ) : PerfectEquiv p (Spec.map φ) := by
  intro C _
  change Bijective (fun f : B ⟶ C => φ ≫ f)
  rw [bijective_iff_existsUnique]
  intro g
  rcases subsingleton_or_nontrivial C with hs|hs
  · exact ⟨CommAlgCat.ofHom {
        toFun := fun _ => 0
        map_one' := Subsingleton.elim ..
        map_zero' := rfl
        map_mul' := fun _ _ => Subsingleton.elim ..
        map_add' := fun _ _ => Subsingleton.elim ..
        commutes' := fun _ => Subsingleton.elim .. },
      by ext; exact Subsingleton.elim ..,
      fun _ _ => by ext; exact Subsingleton.elim ..⟩
  have : Nontrivial A := ⟨0, 1, fun e => zero_ne_one (show (0 : C) = 1 by simpa using congrArg g.hom e)⟩
  have := h.inj.nontrivial
  have := ZeroCast.charP A p
  have := ZeroCast.charP B p
  have := ZeroCast.charP C p
  have : IsPRadical φ.hom.toRingHom p :=
    ⟨h.pow, (RingHom.injective_iff_ker_eq_bot φ.hom.toRingHom |>.mp h.inj).le.trans bot_le⟩
  let e := PerfectRing.liftEquiv C φ.hom.toRingHom p
  obtain ⟨f, hf⟩ := e.symm.surjective g.hom.toRingHom
  have eq (x : A) : f (φ.hom x) = g.hom x := DFunLike.congr_fun hf x
  refine ⟨CommAlgCat.ofHom { f with
    commutes' := fun x => by
      change f _ = _
      rw [← φ.hom.commutes, eq, g.hom.commutes] }, CommAlgCat.hom_ext (AlgHom.ext eq), ?_⟩
  intro f' hf'
  have : f'.hom.toRingHom = f :=
    e.symm.injective ((congrArg (·.hom.toRingHom) hf').trans hf.symm)
  have q := DFunLike.congr_fun this
  exact CommAlgCat.hom_ext (AlgHom.ext q)

/-- Factor through a finite type algebra; no finiteness hypothesis on the base. -/
lemma FiniteRoot.factor [FiniteRoot k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hb : Charted (Spec B)) (φ : A ⟶ B) :
    ∃ (C : CommAlgCat.{0} k) (f : A ⟶ C) (g : C ⟶ B),
      f ≫ g = φ ∧ f.hom.toRingHom.FiniteType ∧ RootedIn p g := by
  obtain ⟨s, hs, pow⟩ := FiniteRoot.generators p hb
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B :=
    .of_algebraMap_eq (fun x => (φ.hom.commutes x).symm)
  let C := Algebra.adjoin A s
  have le : Algebra.adjoin k s ≤ C.restrictScalars k :=
    Algebra.adjoin_le (Algebra.subset_adjoin (R := A))
  refine ⟨.of k C, CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C),
    CommAlgCat.ofHom (C.val.restrictScalars k), rfl,
    RingHom.finiteType_algebraMap.mpr (.adjoin_of_finite hs), Subtype.val_injective, ?_⟩
  intro b
  obtain ⟨e, he⟩ := pow b
  exact ⟨e, ⟨_, le he⟩, rfl⟩

end OAI.NumberTheory.Langlands.AG
