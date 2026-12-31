module

public import OAI.NumberTheory.Langlands.AG.Higher.Simplex
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open CategoryTheory Space

/-!
Affine spaces in curried coordinates.
-/

variable {k : Type} [CommRing k] {X Y : Space k} {ι κ : Type}
    {A B : CommAlgCat.{0} k} {n m : ℕ}

variable (k) in
def plane (ι : Type) : Space k where
  obj A := ι → A
  map f x := fun i => f (x i)
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable (k) in
def axis : Space k where
  obj A := A
  map f x := f x
  map_id _ := rfl
  map_comp _ _ _ := rfl

namespace plane

@[simp] lemma map_apply (f : A ⟶ B) (x : plane k ι A) (i : ι) :
    (plane k ι).map f x i = f (x i) := rfl

def eval (i : ι) : plane k ι ⟶ axis k :=
  ⟨fun x => x i,fun _ _ => rfl⟩

@[simp] lemma eval_app (i : ι) (x : plane k ι A) :
    (eval i).app x = x i := rfl

def lift (f : ι → (X ⟶ axis k)) : X ⟶ plane k ι :=
  ⟨fun x i => (f i).app x,fun _ _ => funext fun i => (f i).naturality _ _⟩

@[simp] lemma lift_app (f : ι → (X ⟶ axis k)) (x : X A) (i : ι) :
    (lift f).app x i = (f i).app x := rfl

@[ext] lemma ext {x y : plane k ι A} (h : ∀ i, x i = y i) : x=y := funext h

variable (k) in
def single : axis k ≅ plane k Unit where
  hom := lift fun _ => 𝟙 _
  inv := eval ()
  hom_inv_id := rfl
  inv_hom_id := rfl

def rel (X : Space k) (ι : Type) :
    X ×ₛ plane k ι ≅ AffSpace X ι := Iso.refl _

variable (k) in
def aff (ι : Type) : plane k ι ≅ AffSpace (pt k) ι where
  hom := prod.lift (toPt _) (𝟙 _)
  inv := (prod.snd : pt k ×ₛ plane k ι ⟶ _)
  hom_inv_id := rfl
  inv_hom_id := rfl

def split : plane k (ι ⊕ κ) ≅ plane k ι ×ₛ plane k κ where
  hom := prod.lift (lift fun i => eval (.inl i)) (lift fun i => eval (.inr i))
  inv := lift (Sum.elim (fun i => prod.fst ≫ eval i) (fun i => prod.snd ≫ eval i))
  hom_inv_id := Space.hom_ext fun _ _ => funext fun i => by cases i <;> rfl
  inv_hom_id := rfl

def reindex (e : ι ≃ κ) : plane k ι ≅ plane k κ where
  hom := lift fun i => eval (e.symm i)
  inv := lift fun i => eval (e i)
  hom_inv_id := Space.hom_ext fun _ x => funext fun i => congrArg x (e.symm_apply_apply i)
  inv_hom_id := Space.hom_ext fun _ x => funext fun i => congrArg x (e.apply_symm_apply i)

def empty [IsEmpty ι] : plane k ι ≅ pt k where
  hom := toPt _
  inv := lift (isEmptyElim)
  hom_inv_id := Space.hom_ext fun _ _ => funext isEmptyElim
  inv_hom_id := rfl

end plane

namespace axis

@[simp] lemma map_apply (f : A ⟶ B) (x : axis k A) :
    (axis k).map f x = f x := rfl

def asSec (X : Space k) :
    (X ⟶ axis k) ≃ (QC.unit X).Sec where
  toFun f := ⟨fun x => f.app x, by rintro _ _ _ _ _ rfl; exact (f.naturality _ _).symm⟩
  invFun s := ⟨fun x => s.eval x,fun g _ => (s.naturality g rfl).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end axis

namespace simplex

def coord (j : Fin n) : simplex k n ⟶ axis k :=
  ⟨fun x => x.val j,fun _ _ => rfl⟩

@[simp] lemma coord_app (j : Fin n) (x : simplex k n A) :
    (coord j).app x = x.val j := rfl

def drop (j : Fin (n+1)) : simplex k (n+1) ⟶ plane k (Fin n) :=
  plane.lift fun i => coord (j.succAbove i)

@[simp] lemma drop_app (j : Fin (n+1)) (x : simplex k (n+1) A) (i : Fin n) :
    (drop j).app x i = x.val (j.succAbove i) := rfl

lemma deduce (j : Fin (n+1)) (x : simplex k (n+1) A) :
    x.val j = 1 - ∑ i, (drop j).app x i :=
  eq_sub_of_add_eq <| (Fin.sum_univ_succAbove _ _).symm.trans x.prop

lemma drop_inj (j : Fin (n+1)) :
    Function.Injective ((drop (k:=k) j).app (A:=A)) := by
  intro x y e
  ext i
  induction i using j.succAboveCases
  · rw [deduce j x,deduce j y,e]
  · rename_i i;  exact congrFun e i

set_option backward.isDefEq.respectTransparency.types false in
instance drop_iso (j : Fin (n+1)) : IsIso (drop (k:=k) j) := by
  rw [Space.isIso_iff_bijective]
  intro A
  refine ⟨drop_inj j, fun x => ⟨⟨j.insertNth (1 - ∑ i, x i) x, ?_⟩, ?_⟩⟩
  · rw [Fin.sum_univ_succAbove _ j]; simp
  · ext i; simp

variable (k) in
def chart (n : ℕ) : simplex k (n+1) ≅ plane k (Fin n) :=
  asIso (drop 0)

instance : IsIso (toPt (simplex k 1)) :=
  inferInstanceAs (IsIso ((chart k 0).trans plane.empty).hom)

/-- The simplex on zero vertices has no points on a nontrivial ring. -/
instance [Nontrivial A] : IsEmpty (simplex k 0 A) :=
  ⟨fun x => zero_ne_one (α:=A) (by simpa using x.prop)⟩

section Split

/-- For split epi r : Fin m → Fin n with section e, the extra coordinates. -/
abbrev Extra (e : Fin n → Fin m) := {i // i ∉ Set.range e}

def collapse (r : Fin m → Fin n) (e : Fin n → Fin m) :
    simplex k m ⟶ simplex k n ×ₛ plane k (Extra e) :=
  prod.lift (arrow r) (plane.lift fun i => coord i.val)

variable {r : Fin m → Fin n} {e : Fin n → Fin m}

lemma card_extra (he : Function.Injective e) :
    Nat.card (Extra e) + n = m := by
  classical
  have t := Fintype.card_subtype_compl (fun i => i ∈ Set.range e)
  have u : Fintype.card (Set.range e) = n := by
    rw [← Fintype.card_congr (Equiv.ofInjective e he)]; simp
  have v := Fintype.card_le_of_injective e he
  change Fintype.card (Extra e) = _ - Fintype.card (Set.range e) at t
  rw [Nat.card_eq_fintype_card,t,u]; simp only [Fintype.card_fin] at *
  omega

lemma split_sum (he : Function.Injective e) (f : Fin m → A) :
    ∑ i, f i = ∑ j, f (e j) + ∑ i : Extra e, f i.val := by
  classical
  refine (Fintype.sum_subtype_add_sum_subtype _ f).symm.trans
    (congrArg (· + _) ?_)
  let p : Fin n ≃ {x // x ∈ Set.range e} := Equiv.ofInjective e he
  refine Eq.trans ?_ (p.sum_comp (fun i => f i.val)).symm
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

lemma solved (h : Function.LeftInverse r e) (x : simplex k m A) (j : Fin n) :
    ((arrow r).app x).val j =
      x.val (e j) + ∑ i : Extra e, if r i.val = j then x.val i.val else 0 := by
  rw [arrow_coord, split_sum h.injective]
  simp [h _]

lemma collapse_iso (h : Function.LeftInverse r e) :
    IsIso (collapse (k:=k) r e) := by
  classical
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro x y he
    have a : (arrow r).app x = (arrow r).app y := congrArg Prod.fst he
    have b (i : Extra e) : x.val i.val = y.val i.val := congrFun (congrArg Prod.snd he) i
    ext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      have := solved h x j
      rw [a,solved h] at this; simpa [b] using this.symm
    · exact b ⟨i,hi⟩
  · rintro ⟨x,y⟩
    let s (j : Fin n) := ∑ i : Extra e, if r i.val = j then y i else 0
    let z (i : Fin m) := if hi : i ∉ Set.range e then y ⟨i,hi⟩ else x.val (r i) - s (r i)
    have a (j) : z (e j) = x.val j - s j := by simp [z,h _]
    have b (i : Extra e) : z i.val = y i := dite_eq_left i.prop
    have t : ∑ j, s j = ∑ i, y i := by
      unfold s; rw [Finset.sum_comm]; simp
    have hz : ∑ i, z i = 1 := by
      rw [split_sum h.injective]
      simp [a,b,Finset.sum_sub_distrib,t,x.prop]
    refine ⟨⟨z,hz⟩, Prod.ext ?_ (funext b)⟩
    change (arrow r).app ⟨z,hz⟩ = x
    ext j; erw [solved h]; simp [a,b,s]

end Split
end simplex

abbrev paint (k : Type) [CommRing k] (ι : Type) : CommAlgCat k :=
  CommAlgCat.of k (MvPolynomial ι k)

/-- Spectrum of the polynomial algebra. -/
def canvas (k : Type) [CommRing k] (ι : Type) : Spec (paint k ι) ⟶ plane k ι :=
  ofPoint MvPolynomial.X

instance : IsIso (canvas k ι) := by
  rw [Space.isIso_iff_bijective]
  intro B
  constructor
  · intro x y h
    apply CommAlgCat.hom_ext
    exact MvPolynomial.algHom_ext (congrFun h)
  · intro x
    exact ⟨CommAlgCat.ofHom (MvPolynomial.aeval x),funext (MvPolynomial.aeval_X _)⟩

lemma canvas_app {B : CommAlgCat.{0} k} (x : paint k ι ⟶ B) (i : ι) :
    (canvas k ι).app x i = x (MvPolynomial.X i) := rfl
