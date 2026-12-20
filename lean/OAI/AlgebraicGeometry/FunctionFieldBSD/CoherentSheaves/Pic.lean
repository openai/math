module
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme


@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

/-- Additive Picard group of a scheme. -/
def Pic (X : Scheme.{0}) := Additive (X.Line ⧸ X.principalLine.range)

instance instAddCommGroupPic (X : Scheme.{0}) : AddCommGroup X.Pic := by
  unfold Pic
  infer_instance

section
variable (X : Scheme.{0})

def pic (L : X.Line) : X.Pic := Additive.ofMul (QuotientGroup.mk L)

lemma pic_surjective : Function.Surjective X.pic :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

@[simp] lemma pic_mul (L M : X.Line) : X.pic (L * M) = X.pic L + X.pic M := rfl
@[simp] lemma pic_one : X.pic 1 = 0 := rfl
@[simp] lemma pic_inv (L : X.Line) : X.pic L⁻¹ = -X.pic L := rfl
@[simp] lemma pic_div (L M : X.Line) : X.pic (L / M) = X.pic L - X.pic M := rfl
@[simp] lemma pic_pow (L : X.Line) (n : ℕ) : X.pic (L ^ n) = n • X.pic L := rfl
@[simp] lemma pic_zpow (L : X.Line) (n : ℤ) : X.pic (L ^ n) = n • X.pic L := rfl

lemma pic_eq {L M : X.Line} :
    X.pic L = X.pic M ↔ L.Isomorphic M := by
  change (QuotientGroup.mk L : X.Line ⧸ X.principalLine.range) = QuotientGroup.mk M ↔ _
  rw [QuotientGroup.eq, LineBundle.isomorphic_iff]
  rw [mul_comm, ← div_eq_mul_inv]
  exact exists_congr fun _ => eq_div_iff_mul_eq'

lemma pic_eq_zero {L : X.Line} : X.pic L = 0 ↔ L.Isomorphic 1 := X.pic_eq

@[simp] lemma pic_principalLine (u : X.Rawˣ) : X.pic (X.principalLine u) = 0 := by
  symm
  rw [← pic_one, pic_eq, LineBundle.isomorphic_iff]
  exact ⟨u, mul_one _⟩

lemma pic_subsingleton [Unique X] : Subsingleton X.Pic := by
  apply subsingleton_of_forall_eq 0
  intro p
  obtain ⟨L,rfl⟩ := X.pic_surjective p
  obtain ⟨u, hu⟩ := L.exists_frame' default
  have : L.Reg (u : X.Raw) := fun x => by rwa [Unique.eq_default x]
  rw [this.eq_principalLine, pic_principalLine]

def picHom : Additive X.Line →+ X.Pic where
  toFun L := X.pic L.toMul
  map_zero' := rfl
  map_add' _ _ := rfl

def Pic.rep {X : Scheme.{0}} (c : X.Pic) : X.Line := (X.pic_surjective c).choose

@[simp] lemma pic_rep (c : X.Pic) : X.pic c.rep = c := (X.pic_surjective c).choose_spec
end

namespace Pic
variable {X : Scheme.{0}} {A : Type*} [AddCommGroup A]
variable (v : X.Line → A) (hm : ∀ L M, v (L*M) = v L + v M)
variable (he : ∀ L M, L.Isomorphic M → v L = v M)

/-- Define an additive homomorphism by values on lines. -/
def lift (hm : ∀ L M, v (L*M) = v L + v M) (he : ∀ L M, L.Isomorphic M → v L = v M) :
    X.Pic →+ A where
  toFun c := v c.rep
  map_zero' := by
    rw [he _ 1 (X.pic_eq.mp (by simp))]
    simpa using hm 1 1
  map_add' a b := by
    rw [← hm]
    exact he _ _ (X.pic_eq.mp (by simp))

@[simp] lemma lift_pic (L : X.Line) : lift v hm he (X.pic L) = v L :=
  he _ _ (X.pic_eq.mp (by simp))
end Pic

namespace Hom
variable {X Y Z : Scheme.{0}}

/-- Pullback of Picard classes along a scheme morphism. -/
def picMap (f : X ⟶ Y) : Y.Pic →+ X.Pic :=
  (QuotientGroup.map _ _ f.lineMap (by
    rintro _ ⟨u,rfl⟩
    exact ⟨_, (f.lineMap_principalLine u).symm⟩)).toAdditive

lemma picMap_pic (f : X ⟶ Y) (L : Y.Line) : f.picMap (Y.pic L) = X.pic (f.lineMap L) := rfl

@[simp] lemma id_picMap (X : Scheme.{0}) : (𝟙 X : X ⟶ X).picMap = .id X.Pic := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨L,rfl⟩ := X.pic_surjective c
  simp [picMap_pic]

@[simp] lemma picMap_picMap (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z.Pic) :
    f.picMap (g.picMap c) = (f ≫ g).picMap c := by
  obtain ⟨L,rfl⟩ := Z.pic_surjective c
  simp [picMap_pic]

lemma comp_picMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).picMap = f.picMap.comp g.picMap :=
  AddMonoidHom.ext fun _ => (picMap_picMap ..).symm

end Hom

end AlgebraicGeometry.Scheme
