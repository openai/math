module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Module.CharacterModule

/-!
# Functorial resolution of an abelian group

Embed a group into a divisible group by evaluation at characters.
This gives a natural quasi-isomorphism into a complex (the divisible
group mapping to the quotient) with divisible terms.

Applied to a presheaf, this gives a new complex of presheaves.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Divisible

open Function

set_option autoImplicit false

variable (A B C : Ab)

abbrev RatMod := AddCircle (1 : ℚ)
abbrev I : Ab := .of ((A →+ RatMod) → RatMod)

def eval : A →+ I A where
  toFun a χ := χ a
  map_zero' := funext fun χ => χ.map_zero
  map_add' a b := funext fun χ => χ.map_add a b

abbrev J : Ab := .of (I A ⧸ (eval A).range)
abbrev π : I A →+ J A := QuotientAddGroup.mk' _

lemma surjective_π : Surjective (π A) :=
  QuotientAddGroup.mk'_surjective _

@[instance_reducible]
def terms : ℕ → Ab
  | 0 => I A
  | 1 => J A
  | _+2 => .of PUnit

@[instance_reducible]
def cx : Cx where
  X := terms A
  d
    | 0 => π A
    | _+1 => 0
  d_d _ _ := rfl

def ε : (Cx.one A).Hom (cx A) :=
  Cx.augment (eval A) (fun a => (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩)

lemma qi : (ε A).QI := by
  apply Cx.qi_augment
  · exact (injective_iff_map_eq_zero (eval A)).mpr fun _ h =>
      CharacterModule.eq_zero_of_character_apply fun χ => congrFun h χ
  · exact fun x hx => (QuotientAddGroup.eq_zero_iff x).mp hx
  · rintro (_|i) x -
    · exact surjective_π A x
    · exact ⟨0, rfl⟩

lemma divisible (i : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∀ x : (cx A).X i, ∃ y, m • y = x := by
  have base (x : I A) : ∃ y, m • y = x :=
    ⟨fun χ => DivisibleBy.div (x χ) (m : ℤ), funext fun χ =>
      DivisibleBy.div_cancel (x χ) (Int.natCast_ne_zero.mpr hm)⟩
  match i with
  | 0 => exact base
  | 1 =>
    intro x
    obtain ⟨z, rfl⟩ := surjective_π A x
    obtain ⟨y, rfl⟩ := base z
    exact ⟨_, (map_nsmul (π A) m y).symm⟩
  | _+2 => exact fun _ => ⟨0, rfl⟩

variable {A B C}

def reindex (f : A →+ B) : I A →+ I B where
  toFun x χ := x (χ.comp f)
  map_zero' := rfl
  map_add' _ _ := rfl

def map (f : A →+ B) : (cx A).Hom (cx B) where
  f
    | 0 => reindex f
    | 1 => QuotientAddGroup.map _ _ (reindex f) (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩)
    | _+2 => 0
  comm i x := by cases i <;> rfl

lemma map_id (i x) : (map (AddMonoidHom.id A)).f i x = x := by
  match i with
  | 0 | _+2 => rfl
  | 1 => obtain ⟨_, rfl⟩ := surjective_π A x; rfl

lemma map_map (f : A →+ B) (g : B →+ C) (i x) :
    (map g).f i ((map f).f i x) = (map (g.comp f)).f i x := by
  match i with
  | 0 | _+2 => rfl
  | 1 => obtain ⟨_, rfl⟩ := surjective_π A x; rfl

lemma map_congr {f g : A →+ B} (h : ∀ a, f a = g a) (i x) :
    (map f).f i x = (map g).f i x :=
  congrArg (fun k => (map k).f i x) (AddMonoidHom.ext h)

lemma map_ε (f : A →+ B) (i x) :
    (map f).f i ((ε A).f i x) = (ε B).f i ((Cx.oneMap f).f i x) := by
  cases i
  · rfl
  · exact map_zero _

variable {X : Spc} (F : Psh X) {G : Psh X}

/-- Complex with divisible terms. -/
@[instance_reducible]
def complex : Coeff X where
  val u := cx (F.val u)
  r u f := map (F.r u f)
  laws.r_id u i x := (map_congr (F.r_id u) i x).trans (map_id i x)
  laws.r_r u f g i x := by rw [map_map]; exact map_congr (F.r_r u f g) i x

def coaug : F.one.Hom (complex F) where
  app u := ε (F.val u)
  natural u f := map_ε (F.r u f)

variable {F}

def morph (f : F.Hom G) : (complex F).Hom (complex G) where
  app u := map (f.app u)
  natural u g i x := by
    refine (map_map _ _ i x).trans (Eq.trans ?_ (map_map _ _ i x).symm)
    exact map_congr (f.natural u g) i x

lemma natural (f : F.Hom G) :
    (morph f).comp (coaug F) = (coaug G).comp f.one := by
  ext U u i x
  exact map_ε (f.app u) i x

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Divisible
