module
public import Mathlib.Data.Finset.NoncommProd

/-!
# Finset.ten

A product over a finite set in a general monoid, in the order given by
`Finset.toList`. It is convenient in tensor categories where many
identities work without a prior pairwise-commutation hypothesis.
-/

@[expose] public section
noncomputable section

namespace Finset
open scoped Function

variable {ι κ A B : Type*} [Monoid A] [Monoid B]
variable {s t : Finset ι} {f g : ι → A}

/-- Product, ordered via `s.toList`. -/
def ten (s : Finset ι) (f : ι → A) : A :=
  (s.toList.map f).prod

lemma ten_congr (hst : s = t) (h : ∀ i ∈ t, f i = g i) :
    s.ten f = t.ten g := by
  subst s
  unfold ten
  rw [List.map_congr_left (g := g) (fun i hi => h i (mem_toList.mp hi))]

lemma ten_congr' (h : ∀ i ∈ s, f i = g i) :
    s.ten f = s.ten g := ten_congr rfl h

@[simp] lemma ten_empty (f : ι → A) : (∅ : Finset ι).ten f = 1 := by
  simp [ten]

@[simp] lemma ten_singleton (i : ι) (f : ι → A) :
    ({i} : Finset ι).ten f = f i := by simp [ten]

lemma ten_const (s : Finset ι) (a : A) : s.ten (fun _ => a) = a ^ s.card := by
  simp [ten, List.map_const']

@[simp] lemma ten_one (s : Finset ι) : s.ten (fun _ => (1 : A)) = 1 := by
  rw [ten_const, one_pow]


/-- Induct on `s.toList` using nodup and membership.

Use e.g. `unfold Finset.ten; refine s.toList_induction _ ?_ ?_`.
-/
@[elab_as_elim] lemma toList_induction (s : Finset ι) (P : List ι → Prop) (nil : P []) (cons :
    ∀ i ∈ s, ∀ l : List ι, (∀ x ∈ l, x ∈ s) → i ∉ l → P l → P (i :: l)) :
    P s.toList := by
  suffices ∀ l : List ι, (∀ x ∈ l, x ∈ s) → l.Nodup → P l from
    this _ (fun _ => mem_toList.mp) (nodup_toList _)
  intro l
  induction l with
  | nil => intros; exact nil
  | cons i l ih =>
    intro h hl
    rw [List.nodup_cons] at hl
    have hs (x) (hx : x ∈ l) := h x (.tail _ hx)
    exact cons _ (h i (.head _)) l hs hl.1 (ih hs hl.2)

lemma ten_induction (p : A → Prop) (mul : ∀ a b, p a → p b → p (a*b)) (one : p 1)
    (base : ∀ i ∈ s, p (f i)) :
    p (s.ten f) := by
  refine s.toList_induction (fun l => p (l.map f).prod) one ?_
  intro i hi l _ _ hl
  simpa only [List.map_cons, List.prod_cons] using mul _ _ (base i hi) hl

lemma ten_induction₂ {g : ι → B} (p : A → B → Prop)
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d)) (one : p 1 1)
    (base : ∀ i ∈ s, p (f i) (g i)) :
    p (s.ten f) (s.ten g) := by
  refine s.toList_induction (fun l => p (l.map f).prod (l.map g).prod) one ?_
  intro i hi l _ _ hl
  simpa only [List.map_cons, List.prod_cons] using mul _ _ _ _ (base i hi) hl

lemma map_ten' (k : A → B) (one : k 1 = 1) (mul : ∀ a b, k (a*b) = k a * k b)
    (s : Finset ι) (f : ι → A) :
    k (s.ten f) = s.ten fun i => k (f i) := by
  refine ten_induction₂ (fun a b => k a = b) ?_ one fun _ _ => rfl
  rintro a _ c _ rfl rfl
  exact mul ..

lemma map_ten {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (k : F) (s : Finset ι) (f : ι → A) :
    k (s.ten f) = s.ten fun i => k (f i) :=
  map_ten' k (map_one k) (map_mul k) s f

lemma commute_ten (a : A) (h : ∀ i ∈ s, Commute a (f i)) :
    Commute a (s.ten f) :=
  ten_induction (Commute a) (fun _ _ => Commute.mul_right) (Commute.one_right a) h

lemma ten_mul_ten
    (h : (s : Set ι).Pairwise fun i j => Commute (f i) (g j)) :
    s.ten f * s.ten g = s.ten (fun i => f i * g i) := by
  refine s.toList_induction (fun l =>
    (l.map f).prod * (l.map g).prod = (l.map (fun i => f i * g i)).prod) (by simp) ?_
  intro i hi l hs hn ih
  simp only [List.map_cons, List.prod_cons, ← ih]
  have hc : Commute (g i) (l.map f).prod := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (h (hs j hj) hi (ne_of_mem_of_not_mem hj hn)).symm
  rw [hc.symm.mul_mul_mul_comm]

lemma ten_eq_noncommProd (hc : (s : Set ι).Pairwise (Commute on f)) :
    s.ten f = s.noncommProd f hc := by
  classical
  symm
  exact (noncommProd_congr (show s = s.toList.toFinset by simp)
    (fun _ _ => rfl) hc).trans (noncommProd_toFinset _ _ _ (nodup_toList _))

lemma ten_eq_prod {M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    s.ten f = s.prod f :=
  (ten_eq_noncommProd (fun _ _ _ _ _ => Commute.all _ _)).trans (noncommProd_eq_prod ..)

lemma ten_of_perm {l : List ι} (hc : (s : Set ι).Pairwise (Commute on f))
    (hl : s.toList.Perm l) :
    s.ten f = (l.map f).prod := by
  apply (hl.map f).prod_eq'
  apply List.pairwise_map.mpr
  exact (nodup_toList s).imp_of_mem fun h₁ h₂ =>
    hc (mem_toList.mp h₁) (mem_toList.mp h₂)

lemma ten_cons {i : ι} (h : i ∉ s) (hc : (cons i s h : Set ι).Pairwise (Commute on f)) :
    (cons i s h).ten f = f i * s.ten f := by
  rw [ten_of_perm hc (toList_cons h), List.map_cons, List.prod_cons, ten]

lemma ten_insert [DecidableEq ι] {i : ι} (h : i ∉ s)
    (hc : ((insert i s : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (insert i s).ten f = f i * s.ten f := by
  rw [← cons_eq_insert _ _ h] at *
  exact ten_cons h hc

lemma ten_union [DecidableEq ι] (h : Disjoint s t)
    (hc : ((s ∪ t : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (s ∪ t).ten f = s.ten f * t.ten f := by
  rw [ten_eq_noncommProd hc, noncommProd_union_of_disjoint h,
    ← ten_eq_noncommProd, ← ten_eq_noncommProd]

lemma toList_perm_of_bijOn {t : Finset κ} {e : ι → κ} (he : Set.BijOn e s t) :
    (s.toList.map e).Perm t.toList := by
  have hn : (s.toList.map e).Nodup :=
    (nodup_toList _).map_on fun _ hx _ hy => he.injOn (mem_toList.mp hx) (mem_toList.mp hy)
  refine (List.perm_ext_iff_of_nodup hn (nodup_toList _)).mpr fun x => ?_
  simp only [List.mem_map, mem_toList]
  change x ∈ e '' (s : Set ι) ↔ x ∈ (t : Set κ)
  rw [he.image_eq]

lemma ten_bijOn {t : Finset κ} {g : κ → A} {e : ι → κ}
    (he : Set.BijOn e s t) (h : ∀ i ∈ s, f i = g (e i))
    (hc : (s : Set ι).Pairwise (Commute on f)) :
    s.ten f = t.ten g := by
  have hp := (toList_perm_of_bijOn he).map g
  rw [List.map_map] at hp
  have heq : s.toList.map f = s.toList.map (g ∘ e) :=
    List.map_congr_left fun i hi => h i (mem_toList.mp hi)
  rw [← heq] at hp
  apply hp.prod_eq'
  apply List.pairwise_map.mpr
  exact (nodup_toList s).imp_of_mem fun h₁ h₂ =>
    hc (mem_toList.mp h₁) (mem_toList.mp h₂)

lemma toList_perm_biUnion [DecidableEq ι] {s : Finset κ} {t : κ → Finset ι}
    (h : (s : Set κ).PairwiseDisjoint t) :
    (s.biUnion t).toList.Perm (s.toList.flatMap (fun i => (t i).toList)) := by
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)]
  · simp
  apply List.nodup_flatten.mpr
  constructor
  · simp [nodup_toList]
  apply List.pairwise_map.mpr
  refine (nodup_toList _).imp_of_mem fun h₁ h₂ hne _ hx hy =>
    disjoint_left.mp (h (mem_toList.mp h₁) (mem_toList.mp h₂) hne)
      (mem_toList.mp hx) (mem_toList.mp hy)

lemma _root_.List.prod_map_flatMap (l : List κ) (t : κ → List ι) (f : ι → A) :
    ((l.flatMap t).map f).prod = (l.map (fun i => ((t i).map f).prod)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, ih]

lemma ten_biUnion [DecidableEq ι] {s : Finset κ} {t : κ → Finset ι}
    (h : (s : Set κ).PairwiseDisjoint t)
    (hc : ((s.biUnion t : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (s.biUnion t).ten f = s.ten fun i => (t i).ten f := by
  rw [ten_of_perm hc (toList_perm_biUnion h), List.prod_map_flatMap]
  rfl

end Finset
