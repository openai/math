module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Amp
import Mathlib.Algebra.Colimit.Module

/-! # Construction of the amplification

An exact functor on finite abelian groups (`Seed`) extends to an `Amp`
(`Seed.exists_extension`). We use the direct limit over finite subgroups;
`enroll` is the corresponding map along arbitrary homs from finite groups.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

/-- Functor on finite coefficients. -/
structure Seed (R : Type) [Ring R] where
  obj (A : Type) [AddCommGroup A] [Finite A] : Type
  [addObj (A) [AddCommGroup A] [Finite A] : AddCommGroup (obj A)]
  [modObj (A) [AddCommGroup A] [Finite A] : Module R (obj A)]
  map {A B} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] :
    (A →+ B) → obj A →ₗ[R] obj B
  id {A} [AddCommGroup A] [Finite A] (x : obj A) : map (AddMonoidHom.id A) x = x
  comp {A B C} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite B] [Finite C]
    (f : B →+ C) (g : A →+ B) (x : obj A) : map (f.comp g) x = map f (map g x)
  add {A B} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (f g : A →+ B) (x : obj A) : map (f+g) x = map f x + map g x
  exact_fin {A B C} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite B] [Finite C] (f : A →+ B) (g : B →+ C) :
    Exact f g → Exact (map f) (map g)

attribute [instance] Seed.addObj Seed.modObj

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

end
end

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Seed

open Function
open scoped Classical

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Finite stages. -/
structure Stage (A : Type) [AddCommGroup A] where
  val : AddSubgroup A
  [finite : Finite val]

attribute [instance] Stage.finite

instance : Preorder (Stage A) := Preorder.lift Stage.val

instance : Nonempty (Stage A) := ⟨⟨⊥⟩⟩

def img [Finite A] (f : A →+ B) : Stage B :=
  { val := f.range
    finite := Finite.of_surjective _ f.rangeRestrict_surjective }

instance : IsDirectedOrder (Stage A) where
  directed S T := by
    let f := S.val.subtype.coprod T.val.subtype
    refine ⟨img f, ?_, ?_⟩
    · exact fun a ha => ⟨(⟨a,ha⟩,0), by simp [f]⟩
    · exact fun a ha => ⟨(0,⟨a,ha⟩), by simp [f]⟩

variable {R : Type} [Ring R] (w : Seed R)

def step (S T : Stage A) (h : S ≤ T) : w.obj S.val →ₗ[R] w.obj T.val :=
  w.map (AddSubgroup.inclusion h)

instance : DirectedSystem (fun S : Stage A => w.obj S.val) (fun S T h => w.step S T h) where
  map_self _ x := w.id x
  map_map _ _ _ _ _ x := (w.comp _ _ x).symm

abbrev Lim (A : Type) [AddCommGroup A] :=
  Module.DirectLimit (fun S : Stage A => w.obj S.val) w.step

def place (S : Stage A) : w.obj S.val →ₗ[R] w.Lim A :=
  Module.DirectLimit.of _ _ _ w.step S

lemma place_step {S T : Stage A} (h : S ≤ T) (x : w.obj S.val) :
    w.place T (w.step S T h x) = w.place S x :=
  Module.DirectLimit.of_f

lemma exists_place (x : w.Lim A) : ∃ S y, w.place S y = x :=
  Module.DirectLimit.exists_of x

lemma inj [Finite A] [Finite B] (f : A →+ B) (hi : Injective f) : Injective (w.map f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have ex : Exact (0 : A →+ A) f := fun a =>
    ⟨fun h => ⟨0,(hi (h.trans (map_zero _).symm)).symm⟩, by rintro ⟨_,rfl⟩; simp⟩
  obtain ⟨y,rfl⟩ := (w.exact_fin _ _ ex x).mp hx
  simpa using w.add (0 : A →+ A) 0 y

lemma inj_place (S : Stage A) : Injective (w.place S) := by
  intro x y h
  obtain ⟨T,hst,e⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  exact w.inj (AddSubgroup.inclusion hst) (AddSubgroup.inclusion_injective hst) e

def toImg [Finite A] (f : A →+ B) : A →+ (img f).val := f.rangeRestrict

def enroll [Finite A] (f : A →+ B) : w.obj A →ₗ[R] w.Lim B :=
  w.place (img f) ∘ₗ w.map (toImg f)

lemma enroll_as [Finite A] (f : A →+ B) (S : Stage B) (g : A →+ S.val)
    (e : ∀ a, f a = g a) (x : w.obj A) :
    w.enroll f x = w.place S (w.map g x) := by
  have h : img f ≤ S := by rintro _ ⟨a,rfl⟩; rw [e]; exact (g a).property
  have he : (AddSubgroup.inclusion h).comp (toImg f) = g :=
    AddMonoidHom.ext fun a => Subtype.ext (e a)
  rw [← he,w.comp]
  exact (w.place_step h _).symm

lemma place_enroll (S : Stage A) (x : w.obj S.val) :
    w.place S x = w.enroll S.val.subtype x := by
  rw [w.enroll_as _ S (.id _) (fun _ => rfl), w.id]

lemma enroll_comp [Finite A] [Finite B] (f : B →+ C) (g : A →+ B) (x : w.obj A) :
    w.enroll (f.comp g) x = w.enroll f (w.map g x) := by
  rw [w.enroll_as _ (img f) ((toImg f).comp g) (fun _ => rfl), w.comp]
  rfl

lemma inj_enroll [Finite A] (f : A →+ B) (hi : Injective f) : Injective (w.enroll f) :=
  (w.inj_place (img f)).comp (w.inj (toImg f) (fun _ _ h => hi (congrArg Subtype.val h)))

lemma enroll_add [Finite A] (f g : A →+ B) (x : w.obj A) :
    w.enroll (f+g) x = w.enroll f x + w.enroll g x := by
  obtain ⟨S,hf,hg⟩ := exists_ge_ge (img f) (img g)
  let i := (AddSubgroup.inclusion hf).comp (toImg f)
  let j := (AddSubgroup.inclusion hg).comp (toImg g)
  rw [w.enroll_as _ S (i+j) (fun _ => rfl), w.enroll_as f S i (fun _ => rfl),
    w.enroll_as g S j (fun _ => rfl), w.add, map_add]

def push (f : A →+ B) : w.Lim A →ₗ[R] w.Lim B :=
  Module.DirectLimit.lift _ _ _ w.step
    (fun S => w.enroll (f.comp S.val.subtype))
    (fun _ _ h x => (w.enroll_comp _ (AddSubgroup.inclusion h) x).symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma push_place (f : A →+ B) (S : Stage A) (x : w.obj S.val) :
    w.push f (w.place S x) = w.enroll (f.comp S.val.subtype) x := by
  simp only [push, place, Module.DirectLimit.lift_of]

lemma push_enroll [Finite A] (f : B →+ C) (g : A →+ B) (x : w.obj A) :
    w.push f (w.enroll g x) = w.enroll (f.comp g) x := by
  change w.push f (w.place (img g) (w.map (toImg g) x)) = _
  rw [w.push_place, ← w.enroll_comp]
  rfl

lemma inj_push (f : A →+ B) (hi : Injective f) : Injective (w.push f) := by
  apply Module.DirectLimit.lift_injective
  exact fun S => w.inj_enroll _ (hi.comp Subtype.val_injective)

def finiteIso (A : Type) [AddCommGroup A] [Finite A] : w.obj A ≃ₗ[R] w.Lim A :=
  LinearEquiv.ofBijective (w.enroll (.id _))
    ⟨w.inj_enroll _ injective_id, by
      intro x
      obtain ⟨S,y,rfl⟩ := w.exists_place x
      exact ⟨w.map S.val.subtype y, by rw [w.place_enroll, ← w.enroll_comp]; rfl⟩⟩

lemma natural [Finite A] [Finite B] (f : A →+ B) (x : w.obj A) :
    w.push f (w.finiteIso A x) = w.finiteIso B (w.map f x) :=
  (w.push_enroll f (.id _) x).trans (w.enroll_comp (.id _) f x)

/-- Extension by the directed limit over finite subgroups. -/
def total : Amp R where
  obj := w.Lim
  map := w.push
  id x := by
    obtain ⟨S,y,rfl⟩ := w.exists_place x
    rw [w.push_place,w.place_enroll]
    rfl
  comp f g x := by
    obtain ⟨S,y,rfl⟩ := w.exists_place x
    rw [w.push_place,w.push_place,w.push_enroll]
    rfl
  add f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨S,y,rfl⟩ := w.exists_place x
    rw [LinearMap.add_apply,w.push_place,w.push_place,w.push_place]
    rw [AddMonoidHom.add_comp,w.enroll_add]
  inj := w.inj_push
  gen x := by
    obtain ⟨S,y,rfl⟩ := w.exists_place x
    refine ⟨S.val,_,inferInstance,S.val.subtype,w.enroll (.id _) y,?_⟩
    rw [w.push_enroll,w.place_enroll]
    rfl
  exact_fin {A B C} _ _ _ _ _ _ f g h y := by
    obtain ⟨y,rfl⟩ := (w.finiteIso B).surjective y

    rw [w.natural, map_eq_zero_iff _ (w.finiteIso C).injective, w.exact_fin _ _ h y]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_, w.natural f x⟩
    · rintro ⟨x,e⟩
      obtain ⟨x,rfl⟩ := (w.finiteIso A).surjective x
      exact ⟨x, (w.finiteIso B).injective ((w.natural f x).symm.trans e)⟩

public theorem exists_extension :
    ∃ (F : Amp R) (e : ∀ A [AddCommGroup A] [Finite A], w.obj A ≃ₗ[R] F.obj A),
      ∀ {A B} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
        (f : A →+ B) (x : w.obj A), F.map f (e A x) = e B (w.map f x) :=
  ⟨w.total, w.finiteIso, w.natural⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Seed
