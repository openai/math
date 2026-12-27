module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross

/-! Helpers for extending matching relations from poles to arcs. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Cross

variable {A : Type*} [Preorder A] {C : Type*} [Category* C] {F G : A ⥤ C}

/-- A natural transformation as a cross over equality. -/
def ofNat (η : F ⟶ G) : Cross F G Eq where
  app _ _ h := η.app _ ≫ eqToHom (congrArg G.obj h)
  naturality := by rintro _ _ _ _ a _ rfl rfl; simp

@[simp] theorem ofNat_app (η : F ⟶ G) (a : A) :
    (ofNat η).app a a rfl = η.app a := Category.comp_id _

/-- A cross over equality as a natural transformation. -/
@[simps] def toNat (s : Cross F G Eq) : F ⟶ G where
  app a := s.app a a rfl
  naturality _ _ f := s.naturality f.le f.le rfl rfl

end BSD.P3.Cross

namespace BSD.P2.Rect.Arc

variable {P : Type*} [Preorder P]

/-- Match arcs at their endpoints according to `r`. -/
@[reducible] def Rel (r : P → P → Prop) : Arc P → Arc P → Prop
  | sec a, sec a' => r a a'
  | obs a, obs a' => r a a'
  | slot a b _, slot a' b' _ => r a a' ∧ r b b'
  | _, _ => False

@[simp] theorem rel_eq (a b : Arc P) : Rel Eq a b ↔ a = b := by
  cases a <;> cases b <;> simp [Rel]

end BSD.P2.Rect.Arc

namespace BSD.P3

open BSD.P2 Rect Arc

variable {C : Type*} [Category* C]

section
variable {P : Type*} [Preorder P] {F G : Arc P ⥤ C} {r : P → P → Prop}

/-- Restrict an arc operator to sections. -/
def Cross.toSecs (s : Cross F G (Arc.Rel r)) :
    Cross (secs P ⋙ F) (secs P ⋙ G) r :=
  s.pull _ _ fun _ _ h => h

@[simp] theorem Cross.toSecs_app (s : Cross F G (Arc.Rel r)) (a b : P) (h : r a b) :
    s.toSecs.app a b h = s.app (sec a) (sec b) h := rfl

end

namespace Extend

variable {P W : Type*} [AddCommGroup P] [Lattice P] [AddCommGroup W] [Lattice W] [Mass P W]

/-- The directedness conditions needed on a relation to pass from sections to arcs. -/
structure Abundant (r : P → P → Prop) : Prop where
  sup {a a' b b'} : r a a' → r b b' → r (a ⊔ b) (a' ⊔ b')
  fresh {t : P} (ht : 0 ≤ t) {w : W} (hw : 0 ≤ w) :
    ∃ p q : P, 0 ≤ p ∧ 0 ≤ q ∧ mass p = w ∧ t ⊓ q = 0 ∧
      ∀ a b, r a b → r (a + p) (b + q)

lemma abundant_eq [Flexible P] : Abundant (P := P) Eq where
  sup := by rintro _ _ _ _ rfl rfl; rfl
  fresh {t} ht {w} hw := by
    obtain ⟨p,h,m,d⟩ := Flexible.fresh t ht w hw
    exact ⟨p,p,h,h,m,d,by rintro _ _ rfl; rfl⟩

end Extend
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
