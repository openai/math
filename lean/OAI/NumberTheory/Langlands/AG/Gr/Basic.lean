module

public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace

/-!
# Groups and actions

Group structures `Gr G` on spaces `G`, group actions `Gr.Ac G X`.
We always use left actions.
-/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

/-- A group structure on a space. -/
class Gr (G : Space k) where
  [group : ∀ A, Group (G A)]
  base_mul {A B} (f : A ⟶ B) (x y : G A) : G.map f (x * y) = G.map f x * G.map f y

attribute [instance_reducible, instance low] Gr.group

namespace Gr

variable {A B : CommAlgCat.{0} k} {X Y Z : Space k}
variable {G H H' : Space k} [Gr G] [Gr H] [Gr H']

/-- Functoriality on groups of points. -/
def mapHom (G : Space k) [Gr G] (f : A ⟶ B) : G A →* G B :=
  MonoidHom.mk' (G.map f) (base_mul f)

lemma base_one (G : Space k) [Gr G] (f : A ⟶ B) : G.map f 1 = 1 :=
  (mapHom G f).map_one

lemma base_inv (f : A ⟶ B) (x : G A) : G.map f x⁻¹ = (G.map f x)⁻¹ :=
  (mapHom G f).map_inv x

/-- A morphism between groups respects multiplication. -/
structure IsHom (f : G ⟶ H) : Prop where
  mul : ∀ {A} (x y : G A), f.app (x * y) = f.app x * f.app y

namespace IsHom
variable {f : G ⟶ H} {g : H ⟶ H'}

/-- Group hom on points. -/
def hom (hf : IsHom f) (A : CommAlgCat.{0} k) : G A →* H A :=
  MonoidHom.mk' f.app hf.mul

lemma one (hf : IsHom f) (A : CommAlgCat.{0} k) : f.app (1 : G A) = 1 :=
  (hf.hom A).map_one

lemma inv (hf : IsHom f) (x : G A) : f.app x⁻¹ = (f.app x)⁻¹ :=
  (hf.hom A).map_inv x

lemma id (G : Space k) [Gr G] : IsHom (𝟙 G) := ⟨fun _ _ => rfl⟩

lemma comp (hf : IsHom f) (hg : IsHom g) : IsHom (f ≫ g) :=
  ⟨by intros; simp [hf.mul, hg.mul]⟩

end IsHom

instance : Gr (G ×ₛ H) where
  group A := inferInstanceAs (Group (G A × H A))
  base_mul _ _ _ := Prod.ext (base_mul _ _ _) (base_mul _ _ _)

instance : Gr (Space.pt k) where
  group _ := inferInstanceAs (Group Unit)
  base_mul _ _ _ := rfl

/-- A group action on a space. -/
structure Ac (G X : Space k) [Gr G] where
  /-- Left action. -/
  act {A : _} : G A → X A → X A
  one_act {A : _} (x : X A) : act 1 x = x
  mul_act {A : _} (g h : G A) (x : X A) : act (g * h) x = act g (act h x)
  natural {A B : _} (φ : A ⟶ B) (g : G A) (x : X A) :
    X.map φ (act g x) = act (G.map φ g) (X.map φ x)

attribute [simp] Ac.one_act

namespace Ac

variable (a : Ac G X) (b : Ac G Y) (c : Ac G Z)

@[ext] lemma ext {a a' : Ac G X}
    (h : ∀ (A : CommAlgCat.{0} k) (g : G A) (x : X A), a.act g x = a'.act g x) :
    a = a' := by
  cases a; cases a'
  congr; funext A g x; exact h A g x

@[simp] lemma inv_act (g : G A) (x : X A) : a.act g⁻¹ (a.act g x) = x := by
  simp [← a.mul_act]

@[simp] lemma act_inv (g : G A) (x : X A) : a.act g (a.act g⁻¹ x) = x := by
  simp [← a.mul_act]

/-- Action morphism. -/
@[simps] def mor : G ×ₛ X ⟶ X where
  app x := a.act x.1 x.2
  naturality _ _ := (a.natural _ _ _).symm

/-- Equivariant morphisms. -/
def Equivariant (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ (g : G A) (x : X A), f.app (a.act g x) = b.act g (f.app x)

/-- A morphism constant under the action. -/
def Invariant (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ (g : G A) (x : X A), f.app (a.act g x) = f.app x

/-- The trivial action. -/
@[simps] def trivial (G X : Space k) [Gr G] : Ac G X where
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  natural _ _ _ := rfl

lemma invariant_iff (f : X ⟶ Y) :
    a.Invariant f ↔ a.Equivariant (trivial G Y) f := Iff.rfl

lemma Equivariant.id : a.Equivariant a (𝟙 X) := fun _ _ _ => rfl

lemma Equivariant.comp {a : Ac G X} {b : Ac G Y} {c : Ac G Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : a.Equivariant b f) (hg : b.Equivariant c g) :
    a.Equivariant c (f ≫ g) := by intro B u x; simp [hf u, hg u]

/-- Left regular action. -/
@[simps] def regular (G : Space k) [Gr G] : Ac G G where
  act g h := g * h
  one_act _ := one_mul _
  mul_act _ _ _ := mul_assoc ..
  natural _ _ _ := base_mul ..

set_option backward.isDefEq.respectTransparency.types false in
/-- Diagonal action. -/
@[simps] def prod : Ac G (X ×ₛ Y) where
  act g x := (a.act g x.1, b.act g x.2)
  one_act _ := by simp
  mul_act _ _ _ := by simp [mul_act]
  natural _ _ _ := by simp [natural]

/-- Restrict along a homomorphism. -/
@[simps] def along {f : H ⟶ G} (hf : IsHom f) : Ac H X where
  act g x := a.act (f.app g) x
  one_act _ := by simp [hf.one]
  mul_act _ _ _ := by simp [mul_act, hf.mul]
  natural _ _ _ := by simp [natural]


/-- A subspace stable under the action. -/
def Stable (s : Subsp X) : Prop :=
  ∀ ⦃A⦄ (g : G A) ⦃x : X A⦄, s.mem x → s.mem (a.act g x)

/-- Action restricted to a stable subspace. -/
@[simps] def restrict {s : Subsp X} (hs : a.Stable s) : Ac G s.space where
  act g x := ⟨a.act g x.val, hs g x.property⟩
  one_act _ := Subtype.ext (a.one_act _)
  mul_act _ _ _ := Subtype.ext (a.mul_act ..)
  natural _ _ _ := Subtype.ext (a.natural ..)

/-- Base-change the action. -/
@[simps act] def pb {f : X ⟶ Z} (hf : a.Invariant f) (u : Y ⟶ Z) :
    Ac G (Space.pb f u) where
  act g x := ⟨(a.act g x.val.1, x.val.2), (hf g _).trans x.property⟩
  one_act _ := Subtype.ext (Prod.ext (a.one_act _) rfl)
  mul_act _ _ _ := Subtype.ext (Prod.ext (a.mul_act ..) rfl)
  natural _ _ _ := Subtype.ext (Prod.ext (a.natural ..) rfl)

end Ac

end OAI.NumberTheory.Langlands.AG.Gr
