module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi

/-!
# Matching portraits from a common negative

A portrait on a set of labels consists of one local page per label,
each pair belonging to a specified relation. If each relation is exactly
pairs from a common system and agreement after looking at any one
component is as good as agreement everywhere in the common system,
then portraits glue uniquely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

variable {R : Type} [Ring R] {Y : Type}
  {L : Y → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module R (L y)]

variable (P : ∀ x y, Submodule R (L x × L y))

def portrait (A : Set Y) : Submodule R (∀ y : A, L y) where
  carrier := {u | ∀ x y : A, x.val ≠ y.val → (u x, u y) ∈ P x y}
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' h k x y n := Submodule.add_mem _ (h x y n) (k x y n)
  smul_mem' r _ h x y n := Submodule.smul_mem _ r (h x y n)

def crop {A B : Set Y} (sub : B ⊆ A) :
    portrait P A →ₗ[R] portrait P B where
  toFun v := ⟨fun y => v.val ⟨y, sub y.property⟩, fun x y =>
    v.property ⟨x, sub x.property⟩ ⟨y, sub y.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {U : Type} [AddCommGroup U] [Module R U]
  (snap : ∀ y, U →ₗ[R] L y)

structure Negative (ker : Submodule R U) : Prop where
  joint {x y} : x ≠ y → P x y = ((snap x).prod (snap y)).range
  same (x) : (snap x).ker = ker

namespace Negative

variable {P snap} {ker : Submodule R U} (n : Negative P snap ker)

def contact (A : Set Y) : U →ₗ[R] portrait P A where
  toFun u := ⟨fun y => snap y u, fun _ _ e => (n.joint e).symm ▸
    (show _ ∈ ((snap _).prod (snap _)).range from ⟨u,rfl⟩)⟩
  map_add' a b := Subtype.ext (funext fun y => map_add (snap y) a b)
  map_smul' r a := Subtype.ext (funext fun y => map_smul (snap y) r a)

lemma hidden {A : Set Y} (h : A.Nonempty) : (n.contact A).ker = ker := by
  ext u
  obtain ⟨y⟩ : Nonempty A := h.to_subtype
  constructor
  · intro hu
    rw [← n.same y, LinearMap.mem_ker]
    exact congrArg (fun v : portrait P A => v.val y) (LinearMap.mem_ker.mp hu)
  · intro hu
    rw [LinearMap.mem_ker]
    exact Subtype.ext (funext fun z => LinearMap.mem_ker.mp (by rwa [n.same]))

include n in
/-- Reading at any one label already identifies a matching portrait. -/
lemma unique {A : Set Y} {v w : portrait P A} {x : A}
    (e : v.val x = w.val x) : v = w := by
  apply Subtype.ext
  funext y
  by_cases ne : x.val = y.val
  · cases Subtype.ext ne; exact e
  have a := v.property x y ne
  have b := w.property x y ne
  rw [n.joint ne] at a b
  obtain ⟨u,eu⟩ := a
  obtain ⟨t,et⟩ := b
  have hu : snap x u = v.val x := congrArg Prod.fst eu
  have ht : snap x t = w.val x := congrArg Prod.fst et
  have k : u - t ∈ (snap x).ker := by rw [LinearMap.mem_ker, map_sub, hu, ht, e, sub_self]
  rw [n.same, ← n.same y, LinearMap.mem_ker, map_sub, sub_eq_zero] at k
  exact (congrArg Prod.snd eu).symm.trans (k.trans (congrArg Prod.snd et))

lemma glue {A : Set Y} (h : A.Nontrivial) : Function.Surjective (n.contact A) := by
  intro v
  obtain ⟨x,hx,y,hy,e⟩ := h
  have xy := v.property ⟨x,hx⟩ ⟨y,hy⟩ e
  rw [n.joint e] at xy
  obtain ⟨u,eq⟩ := xy
  exact ⟨u,n.unique (x:=⟨x,hx⟩) (congrArg Prod.fst eq)⟩

include n in
lemma restriction {A B : Set Y} (h : B.Nontrivial) (sub : B ⊆ A) :
    Function.Bijective (crop P sub) := by
  constructor
  · intro v w eq
    obtain ⟨x,hx,-⟩ := h
    exact n.unique (x:=⟨x,sub hx⟩)
      (congrArg (fun z : portrait P B => z.val ⟨x,hx⟩) eq)
  · intro v
    obtain ⟨u,rfl⟩ := n.glue h v
    exact ⟨n.contact A u,rfl⟩

end Negative

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
