module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Lisse
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ZTrace
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AbPull

/-!
# Additive functors with an operator

Setup for our uses of finite monodromy. Functors are defined on all
abelian sheaves; only coarse properties on finite local systems enter.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

universe u

variable {S : Site}

structure Obs (S : Site) where
  obj : AbSh.{_,0} S → Type u
  [grp : ∀ A, AddCommGroup (obj A)]
  map {A B} : A.Hom B →+ (obj A →+ obj B)
  id {A} : map (.id A) = .id _
  comp {A B C : AbSh S} (f : B.Hom C) (g : A.Hom B) : map (f.comp g) = (map f).comp (map g)
  phi (A) : obj A →+ obj A
  comm {A B : AbSh S} (f : A.Hom B) (x) : phi B (map f x) = map f (phi A x)

structure LisseMod (n : ℕ) (A : AbSh S) : Prop where
  lisse : A.Lisse
  kill : ∀ x, Kill n (A.stalk x)

structure LocalFree (n : ℕ) (A : AbSh S) : Prop where
  lisse : A.Lisse
  free : ∀ x, ZFree n (A.stalk x)

lemma LocalFree.mod {n : ℕ} {A : AbSh S} (h : LocalFree n A) : LisseMod n A :=
  ⟨h.lisse, fun x => (h.free x).kill⟩


namespace Obs

attribute [instance] grp

variable (D : Obs S)

def Right (n : ℕ) : Prop :=
  ∀ ⦃A B C : AbSh.{_,0} S⦄, LisseMod n A → LisseMod n B → LisseMod n C →
    ∀ ⦃f : A.Hom B⦄ ⦃g : B.Hom C⦄, AbSh.ShortExact f g → Surjective (D.map g)

structure Good (n : ℕ) : Prop where
  finite {A} : LisseMod n A → Finite (D.obj A)
  ses {A B C} : LisseMod n A → LisseMod n B → LisseMod n C →
    ∀ ⦃f : A.Hom B⦄ ⦃g : B.Hom C⦄, AbSh.ShortExact f g →
    Injective (D.map f) ∧ Exact (D.map f) (D.map g) ∧ Surjective (D.map g)

def trace (n : ℕ) {A : AbSh S} (f : A.Hom A) :=
  ztr n ((D.map f).comp (D.phi A))

variable {A B : AbSh S}

lemma map_iso (f : A.Hom B) (h : ∀ x, Bijective (f.app x)) : Bijective (D.map f) := by

  refine bijective_iff_has_inverse.mpr ⟨D.map (f.binv h), fun x => ?_, fun x => ?_⟩
  · rw [← AddMonoidHom.comp_apply, ← comp, f.binv_comp, id]; rfl
  · rw [← AddMonoidHom.comp_apply, ← comp, f.comp_binv, id]; rfl

lemma trace_iso {n : ℕ} (ha : ZFree n (D.obj A)) (e : A.Hom B)
    (he : ∀ x, Bijective (e.app x)) {f : A.Hom A} {g : B.Hom B}
    (h : e.comp f = g.comp e) : D.trace n f = D.trace n g :=
  ztr_conj ha (D.map_iso e he) (by
    intro x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, comm D e,
      ← AddMonoidHom.comp_apply, ← comp, h, comp]
    rfl)

lemma full_iso {A' B' : AbSh S} (i : A.Hom A') (hi : ∀ x, Bijective (i.app x))
    (j : B.Hom B') (hj : ∀ x, Bijective (j.app x))
    (t : Bijective (D.map (A := A) (B := B))) :
    Bijective (D.map (A := A') (B := B')) := by
  let lift (f : A'.Hom B') := (j.binv hj).comp (f.comp i)
  let push (g : A.Hom B) := j.comp (g.comp (i.binv hi))
  have e (f) : push (lift f) = f := by
    unfold push lift
    rw [AbSh.Hom.comp_assoc (j.binv hj), ← AbSh.Hom.comp_assoc j, j.comp_binv,
      AbSh.Hom.comp_assoc f, i.comp_binv]
    rfl

  constructor
  · intro f g h
    have : lift f = lift g := t.1 (by simp only [lift,comp,h])
    rw [← e f, this, e]
  · intro ψ
    obtain ⟨g,hg⟩ := t.2 ((D.map (j.binv hj)).comp (ψ.comp (D.map i)))
    use push g
    unfold push
    rw [comp,comp,hg, AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc,
      ← comp, j.comp_binv, id, AddMonoidHom.comp_assoc,
      ← comp, i.comp_binv, id]
    rfl

end Obs
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
