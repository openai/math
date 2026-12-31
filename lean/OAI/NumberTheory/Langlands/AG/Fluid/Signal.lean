module

public import OAI.NumberTheory.Langlands.AG.Fluid.Basic

/-!
# Arrows given by tests on a covering cosieve
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Fluid

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {F : Fluid k} {A B C D : CommAlgCat.{0} k}
  {x : F.obj A} {y : F.obj B} {φ : A ⟶ B}

/-- Two cones: one leg is cartesian above flat moves. -/
structure Signal (x : F.obj A) (y : F.obj B) (φ : A ⟶ B) where
  dom {C : _} : (B ⟶ C) → Prop
  cover : FLocal B dom
  obj {C : _} (ψ : B ⟶ C) : dom ψ → F.obj C
  left {C : _} (ψ : B ⟶ C) (h : dom ψ) : F.hom x (obj ψ h)
  right {C : _} (ψ : B ⟶ C) (h : dom ψ) : F.hom y (obj ψ h)
  base_left {C : _} (ψ : B ⟶ C) (h) : ⌊left ψ h⌋ₐ = φ ≫ ψ
  base_right {C : _} (ψ : B ⟶ C) (h) : ⌊right ψ h⌋ₐ = ψ
  flat {C : _} (ψ : B ⟶ C) (h) (hp : FF ψ) : Cart (right ψ h)
  step {C D : _} {ψ : B ⟶ C} {ω : B ⟶ D} (ζ : C ⟶ D) (e : ψ ≫ ζ = ω) (h : dom ψ) :
    ∃ i m, ⌊m⌋ₐ = ζ ∧ left ψ h ≫ₐ m = left ω i ∧
      right ψ h ≫ₐ m = right ω i ∧ (FF ζ → Cart m)

namespace Signal

attribute [simp] base_left base_right

variable (P : Pool F) (S : Signal x y φ)

/-- Compatibility at a double flat lift -/
lemma agree {E} {v : F.obj E} {i : B ⟶ C} {j : B ⟶ D} {hi : S.dom i} {hj : S.dom j}
    {d : F.hom (S.obj i hi) v} {e : F.hom (S.obj j hj) v}
    (h : FF j) (g : FF ⌊d⌋ₐ)
    (r : S.right i hi ≫ₐ d = S.right j hj ≫ₐ e) :
    S.left i hi ≫ₐ d = S.left j hj ≫ₐ e := by
  have p : j ≫ ⌊e⌋ₐ = i ≫ ⌊d⌋ₐ := by simpa using congrArg (F.base ·) r.symm
  obtain ⟨k,m,bm,lm,rm,c⟩ := S.step ⌊d⌋ₐ rfl hi
  obtain ⟨_,n,bn,ln,rn,_⟩ := S.step _ p hj
  obtain ⟨t,bt,td⟩ := (c g).lift (𝟙 E) d (by rw [bm,Category.comp_id])
  have te : n ≫ₐ t = e := (S.flat _ hj h).ext (by simp [bn,bt])
    (by rw [← assoc,rn,←rm,assoc,td,r])
  rw [←td,←te,←assoc,←assoc,lm,ln]

lemma splice (hx : P.ok x) :
    ∃ f, ⌊f⌋ₐ = φ ∧ ∀ {C} (ψ : B ⟶ C) (h), f ≫ₐ S.right ψ h = S.left ψ h := by
  obtain ⟨c,j⟩ := S.cover.exists_cover
  obtain ⟨f,r,p⟩ := P.glue hx φ c (fun i => S.right _ (j i)) (fun i => S.left _ (j i))
    (fun _ => by simp) (fun _ => by simp) (fun _ => S.flat _ _ (c.flat _))
    (fun _ l _ _ _ _ h _ => S.agree (c.flat l) h)
  refine ⟨f,r,fun ψ h => P.detect hx (by simp [r]) ?_⟩
  have k : FLocal B (fun ψ => ∃ i, ∃ l, ψ = c.f i ≫ l) :=
    ⟨c,fun i _ ψ => ⟨i,ψ,rfl⟩⟩
  refine (k.base ψ).mono ?_
  rintro D ζ ⟨i,l,e⟩ g
  obtain ⟨_,m,bm,lm,rm,t⟩ := S.step _ e h
  obtain ⟨_,n,_,ln,rn,_⟩ := S.step l rfl (j i)
  exact ⟨_,m,bm,t g,by rw [assoc,lm,rm,←rn,←assoc,p,ln]⟩

end Signal
end OAI.NumberTheory.Langlands.AG.Fluid
