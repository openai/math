module

public import OAI.NumberTheory.Langlands.AG.Fluid.Basic

/-!
# Gluing arrows
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Fluid
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {F : Fluid k} {A B C D : CommAlgCat.{0} k}
  {x : F.obj A} {y : F.obj B} {z : F.obj C} {w : F.obj D}

/-- Test for a sought arrow via compatible pairs over a cover -/
structure Join (φ : A ⟶ B)
    (R : ∀ {C} {z : F.obj C}, F.hom x z → F.hom y z → Prop) : Prop where
  cover : FLocal B fun ψ => FF ψ → ∃ z, ∃ (b : F.hom y z), ∃ a, ⌊b⌋ₐ = ψ ∧ Cart b ∧ R a b
  over {C : _} {z : F.obj C} {a} {b : F.hom y z} : R a b → ⌊a⌋ₐ = φ ≫ ⌊b⌋ₐ
  post {C D : _} {z : F.obj C} {w : F.obj D} {a b} :
    R a b → ∀ c : F.hom z w, R (a ≫ₐ c) (b ≫ₐ c)
  uniq {C : _} {z : F.obj C} {a a'} {b : F.hom y z} :
    R a b → R a' b → a = a'

def Solves (R : ∀ {C} {z : F.obj C}, F.hom x z → F.hom y z → Prop)
    (f : F.hom x y) : Prop :=
  ∀ ⦃C⦄ ⦃z : F.obj C⦄ ⦃a⦄ ⦃b : F.hom y z⦄, R a b → f ≫ₐ b = a

variable (P : Pool F) {φ : A ⟶ B}
  {R : ∀ {C} {z : F.obj C}, F.hom x z → F.hom y z → Prop}

lemma Join.ext (h : Join φ R) (hx : P.ok x) {f g : F.hom x y}
    (e : ⌊f⌋ₐ = ⌊g⌋ₐ) (s : Solves (@R) f) (t : Solves (@R) g) : f = g := by
  refine P.detect hx e (h.cover.mono fun ψ r i => ?_)
  obtain ⟨z,b,a,hb,c,hab⟩ := r i
  exact ⟨z,b,hb,c,by rw [s hab,t hab]⟩

lemma Join.solve [Moves F] (h : Join φ R) (hx : P.ok x) :
    ∃ f, ⌊f⌋ₐ = φ ∧ Solves (@R) f := by
  obtain ⟨c,k⟩ := h.cover.exists_cover
  choose z b a bb cb hab using fun i => k i (c.flat i)
  obtain ⟨f,r,p⟩ := P.glue hx φ c b a bb
    (fun i => by rw [h.over (hab i),bb]) cb
    (fun i j d e _ _ _ _ u =>
      h.uniq (h.post (hab i) d) (by rw [u]; exact h.post (hab j) e))
  refine ⟨f,r,fun D w g d hgd => P.detect hx (by simp [r,h.over hgd]) ?_⟩
  have k : FLocal B (fun ψ => ∃ i, ∃ l, ψ = c.f i ≫ l) :=
    ⟨c,fun i _ ψ => ⟨i,ψ,rfl⟩⟩
  refine (k.base ⌊d⌋ₐ).mono ?_
  rintro E ψ ⟨i,l,e⟩ _
  obtain ⟨v,e',rfl,ce⟩ := move w ψ
  obtain ⟨t,_,s⟩ := (cb i).lift l (d ≫ₐ e') (by rw [bb,base_comp,e])
  refine ⟨v,e',rfl,ce,?_⟩
  rw [assoc,←s,←assoc,p]
  exact h.uniq (h.post (hab i) t) (by rw [s]; exact h.post hgd e')

end OAI.NumberTheory.Langlands.AG.Fluid
