module

public import OAI.NumberTheory.Langlands.AG.Space.Wide
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Finite products of morphisms

Stability under external products for morphism properties.
-/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Space

open Langlands

variable {k : Type} [CommRing k]

variable
  (P : ∀ {X Y : Space k}, (Y ⟶ X) → Prop)
  (iso : ∀ {X Y} (f : Y ⟶ X) [IsIso f], P f)
  (comp : ∀ {X Y Z} {f : Z ⟶ Y} {g : Y ⟶ X}, P f → P g → P (f ≫ g))
  (base : ∀ {X Y Z W} {f : Y ⟶ X} {g : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z},
       P f → IsPullback a b f g → P b)

namespace prod
variable {X X' Y Y' : Space k}

lemma map_pb {W W' Z Z' : Space k}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (s : IsPullback a b f g) (t : IsPullback a' b' f' g') :
    IsPullback (prod.map a a') (prod.map b b') (prod.map f f') (prod.map g g') := by
  apply isPullback_of_app
  · exact congrArg₂ prod.map s.w t.w
  · intro A x y ea eb
    exact Prod.ext (s.app_ext (congrArg Prod.fst ea) (congrArg Prod.fst eb))
      (t.app_ext (congrArg Prod.snd ea) (congrArg Prod.snd eb))
  · intro A x y e
    obtain ⟨p,pa,pb⟩ := s.exists_app x.1 y.1 (congrArg Prod.fst e)
    obtain ⟨q,qa,qb⟩ := t.exists_app x.2 y.2 (congrArg Prod.snd e)
    exact ⟨(p,q), Prod.ext pa qa, Prod.ext pb qb⟩

lemma map_fst_pb (f : X ⟶ X') (Y : Space k) :
    IsPullback prod.fst (prod.map f (𝟙 Y)) f prod.fst := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y ea eb
    have h := congrArg Prod.snd eb; exact Prod.ext ea h
  · intro A x y e
    exact ⟨(x,y.2), rfl, Prod.ext e rfl⟩

lemma map_snd_pb (X : Space k) (g : Y ⟶ Y') :
    IsPullback prod.snd (prod.map (𝟙 X) g) g prod.snd := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y ea eb
    have h := congrArg Prod.fst eb; exact Prod.ext h ea
  · intro A x y e
    exact ⟨(y.1,x), rfl, Prod.ext rfl e⟩

include comp base in
lemma map_stable {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : P f) (hg : P g) : P (prod.map f g) :=
  comp (base hf (map_fst_pb f Y)) (base hg (map_snd_pb X' g))

lemma map_iso (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso (prod.map f g) :=
  ⟨prod.map (inv f) (inv g),
    congrArg₂ prod.map (IsIso.hom_inv_id _) (IsIso.hom_inv_id _),
    congrArg₂ prod.map (IsIso.inv_hom_id _) (IsIso.inv_hom_id _)⟩

end prod

namespace pi
variable {ι : Type} {X Y : ι → Space k}

lemma map_pb {W Z : ι → Space k}
    {a : ∀ i, W i ⟶ X i} {b : ∀ i, W i ⟶ Y i}
    {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ Z i}
    (s : ∀ i, IsPullback (a i) (b i) (f i) (g i)) :
    IsPullback (pi.map a) (pi.map b) (pi.map f) (pi.map g) := by
  apply isPullback_of_app
  · exact congrArg pi.map (funext fun i => (s i).w)
  · intro A x y ea eb
    exact funext fun i => (s i).app_ext (congrFun ea i) (congrFun eb i)
  · intro A x y e
    choose z za zb using fun i => (s i).exists_app (x i) (y i) (congrFun e i)
    exact ⟨z, funext za, funext zb⟩

lemma map_iso (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, IsIso (f i)) :
    IsIso (pi.map f) :=
  ⟨pi.map fun i => inv (f i),
    congrArg pi.map (funext fun i => IsIso.hom_inv_id (f i)),
    congrArg pi.map (funext fun i => IsIso.inv_hom_id (f i))⟩

/-- Omit one slot. -/
def omitAt (X : ι → Space k) (i : ι) :
    pi X ⟶ pi (fun j : wide.Tail i => X j) :=
  pi.lift fun j => pi.π X j

/-- Separate one slot. -/
def separate (X : ι → Space k) (i : ι) :=
  prod.lift (pi.π X i) (omitAt X i)

instance separate_iso (X : ι → Space k) (i : ι) :
    IsIso (separate X i) := by
  classical
  apply (isIso_iff_bijective _).2
  intro A
  constructor
  · intro x y h
    funext j
    by_cases e : j = i
    · subst j
      exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨j,e⟩
  · rintro ⟨x,y⟩
    let z : pi X A := fun j => if e : j = i then e.symm ▸ x else y ⟨j,e⟩
    refine ⟨z, Prod.ext ?_ (funext fun j => ?_)⟩
    · change z i = x
      simp [z]
    · change z j = y j
      simp [z,j.property]

lemma separate_pb (i : ι) (f : ∀ i, X i ⟶ Y i) :
    IsPullback (separate X i) (pi.map f)
      (prod.map (f i) (pi.map fun j : wide.Tail i => f j)) (separate Y i) :=
  .of_horiz_isIso ⟨rfl⟩

include iso comp base in
lemma map_stable [fi : Finite ι] {f : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, P (f i)) : P (pi.map f) := by
  induction ι, fi using wide.induction with
  | empty =>
    have := map_iso f isEmptyElim
    exact iso _
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    refine base ?_ (separate_pb i f)
    exact prod.map_stable _ comp base (hf i) (ih i fun j => hf j)

end pi
end OAI.NumberTheory.Langlands.AG.Space
