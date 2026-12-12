import OAI.Geometry.Skein.SeparatingCut.Gluing

/-!
Graded exchanges of an ordered list produce the Koszul sign. Sorting into two blocks and reindexing
by a finite permutation give compatible sign formulas.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

@[simp] lemma koszulSign_zero (i) : koszulSign i 0 = 1 := by simp [koszulSign]

@[simp] lemma zero_koszulSign (j) : koszulSign 0 j = 1 := by simp [koszulSign]

lemma koszulSign_symm (i j) : koszulSign i j = koszulSign j i := by unfold koszulSign; rw [mul_comm]

lemma koszulSign_add (i j k) : koszulSign i (j+k) = koszulSign i j * koszulSign i k := by
  simp [koszulSign, mul_add, zpow_add₀]

lemma add_koszulSign (i j k) : koszulSign (i+j) k = koszulSign i k * koszulSign j k := by
  simp [koszulSign, add_mul, zpow_add₀]

lemma koszulSign_sq (i j) : koszulSign i j * koszulSign i j = 1 := by
  unfold koszulSign
  rw [neg_one_zpow_eq_ite]; split_ifs <;> simp

lemma koszulSign_ne (i j) : koszulSign i j ≠ 0 := by apply zpow_ne_zero; simp

inductive SignedPerm {α : Type*} (d : α → ℤ) : List α → List α → ℂ → Prop where
  | refl (l) : SignedPerm d l l 1
  | swap (p x y s) :
    SignedPerm d (p ++ x :: y :: s) (p ++ y :: x :: s) (koszulSign (d x) (d y))
  | trans {l} {m} {a} {r} {b} : SignedPerm d l m a → SignedPerm d m r b → SignedPerm d l r (a*b)

namespace SignedPerm

variable {α β : Type*} {d : α → ℤ} {l m n : List α} {c b : ℂ}

lemma perm (h : SignedPerm d l m c) : l.Perm m := by
  induction h with
  | refl => rfl
  | swap p x y s => exact (List.Perm.swap y x s).append_left p
  | trans _ _ ih j => exact ih.trans j

lemma sign (h : SignedPerm d l m c) : c*c = 1 := by
  induction h with
  | refl => simp
  | swap => exact koszulSign_sq ..
  | trans _ _ i j => rw [mul_mul_mul_comm, i, j, one_mul]

lemma symm (h : SignedPerm d l m c) : SignedPerm d m l c := by
  induction h with
  | refl => exact .refl _
  | swap p x y s => rw [koszulSign_symm]; exact .swap ..
  | trans _ _ i j => rw [mul_comm]; exact j.trans i

lemma prefixWith (h : SignedPerm d l m c) (a : List α) : SignedPerm d (a ++ l) (a ++ m) c := by
  induction h with
  | refl => exact .refl _
  | swap => rw [← List.append_assoc, ← List.append_assoc]; exact .swap ..
  | trans _ _ i j => exact i.trans j

lemma suffixWith (h : SignedPerm d l m c) (a : List α) : SignedPerm d (l ++ a) (m ++ a) c := by
  induction h with
  | refl => exact .refl _
  | swap => rw [List.append_assoc, List.append_assoc]; simp; exact .swap ..
  | trans _ _ i j => exact i.trans j

lemma append {p q} (h : SignedPerm d l m c) (t : SignedPerm d p q b) :
    SignedPerm d (l ++ p) (m ++ q) (c*b) :=
  (h.suffixWith _).trans (t.prefixWith _)

lemma map (f : α → β) (e : β → ℤ) (h : SignedPerm (e ∘ f) l m c) :
    SignedPerm e (l.map f) (m.map f) c := by
  generalize eq : e ∘ f = d₀ at h
  induction h with
  | refl => exact .refl _
  | swap p x y s => simp [← eq]; exact .swap ..
  | trans _ _ i j => exact i.trans j

lemma of_perm (d : α → ℤ) (h : l.Perm m) : ∃ c, SignedPerm d l m c := by
  induction h with
  | nil => exact ⟨_, .refl _⟩
  | cons x _ i => exact ⟨_, i.choose_spec.prefixWith [x]⟩
  | swap x y l => exact ⟨_, .swap [] y x _⟩
  | trans _ _ i j => exact ⟨_, i.choose_spec.trans j.choose_spec⟩

end SignedPerm

variable {α : Type*}

/-- Total weight of a list (for signs, total h of its labels). -/
def weight (d : α → ℤ) (l : List α) := (l.map d).sum

@[simp] lemma weight_nil (d : α → ℤ) : weight d [] = 0 := rfl

@[simp] lemma weight_cons (d : α → ℤ) (x l) : weight d (x :: l) = d x + weight d l := by
  simp [weight]

@[simp] lemma weight_append (d : α → ℤ) (l r) :
    weight d (l ++ r) = weight d l + weight d r := by simp [weight]

/-- A substituted block has the same sign weight as its enclosing label. -/
lemma Substitution.weight_children {S} (P : Substitution S) :
    weight Slot.h P.children = P.parent.h := by
  simp [weight, children, child, Slot.h, List.map_ofFn, List.sum_ofFn, parent, outputDegree,
    Prod.fst_sum]

private lemma signedPerm_cons_rotate (d : α → ℤ) (x l) :
    SignedPerm d (x :: l) (l ++ [x]) (koszulSign (d x) (weight d l)) := by
  induction l with
  | nil => simp; exact .refl _
  | cons y l ih =>
    rw [weight_cons, koszulSign_add]
    exact (SignedPerm.swap [] x y l).trans (ih.prefixWith [y])

lemma SignedPerm.block (d : α → ℤ) (l r) :
    SignedPerm d (l ++ r) (r ++ l) (koszulSign (weight d l) (weight d r)) := by
  induction l with
  | nil => simp; exact .refl _
  | cons x l ih =>
    rw [weight_cons, add_koszulSign, mul_comm]
    have hh := (signedPerm_cons_rotate d x r).suffixWith l
    simp only [List.append_assoc] at hh
    exact (ih.prefixWith [x]).trans hh

namespace SignedPerm

def pairProd (p : α → α → ℂ) : List α → ℂ
  | [] => 1
  | x :: l => (l.map (p x)).prod * pairProd p l

variable {p : α → α → ℂ} {d : α → ℤ}

lemma pairProd_ne_zero (h : ∀ x y, p x y ≠ 0) (l) :
    pairProd p l ≠ 0 := by
  induction l with
  | nil => simp [pairProd]
  | cons x l ih =>
    exact mul_ne_zero (List.prod_ne_zero fun he =>
      let ⟨y, _, e⟩ := List.mem_map.mp he
      h x y e) ih

lemma pairProd_one {l} (h : l.Pairwise (fun x y => p x y = 1)) :
    pairProd p l = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h, g⟩ := List.pairwise_cons.mp h
    rw [pairProd, ih g, mul_one]
    apply List.prod_eq_one
    intro z e; obtain ⟨_, a, rfl⟩ := List.mem_map.mp e
    exact h _ a

private lemma exchangeIn (ep : ∀ x y, x ≠ y → p x y = koszulSign (d x) (d y) * p y x)
    (l x y r) (n : (l ++ x :: y :: r).Nodup) :
    pairProd p (l ++ x :: y :: r) =
      koszulSign (d x) (d y) * pairProd p (l ++ y :: x :: r) := by
  induction l with
  | nil =>
    have h : x ≠ y := (List.pairwise_cons.mp n).1 y (by simp)
    simp only [List.nil_append, pairProd, List.map_cons, List.prod_cons, ep x y h]
    ring
  | cons a l ih =>
    have e : ((l ++ x :: y :: r).map (p a)).prod =
        ((l ++ y :: x :: r).map (p a)).prod :=
      ((((List.Perm.swap y x r).append_left l).map _).prod_eq)
    rw [List.cons_append, List.cons_append,
      pairProd, ih (List.nodup_cons.mp n).2, e, pairProd]
    ring

variable {l m : List α} {c : ℂ}

lemma pairProd_eq (ep : ∀ x y, x ≠ y → p x y = koszulSign (d x) (d y) * p y x)
    (h : SignedPerm d l m c) (n : l.Nodup) :
    pairProd p l = c * pairProd p m := by
  induction h with
  | refl => rw [one_mul]
  | swap => exact exchangeIn ep _ _ _ _ n
  | trans h _ ih j => rw [ih n, j (h.perm.nodup n), mul_assoc]

lemma unique {c'} (h : SignedPerm d l m c) (h' : SignedPerm d l m c') (n : l.Nodup) : c = c' := by
  let := IsWellOrder.linearOrder (@WellOrderingRel α)
  let f := fun x y : α => if x < y then 1 else koszulSign (d x) (d y)
  have ne : ∀ x y, f x y ≠ 0 := by
    intro x y
    unfold f
    split_ifs <;> simp [koszulSign_ne]
  have e : ∀ x y, x ≠ y → f x y = koszulSign (d x) (d y) * f y x := by
    intro x y g
    rcases lt_or_gt_of_ne g with t|t
    · rw [show f x y = 1 from ite_eq_left t, show f y x = _ from ite_eq_right t.not_gt,
        koszulSign_symm (d y), koszulSign_sq]
    · simp [f, t, t.not_gt]
  exact mul_right_cancel₀ (pairProd_ne_zero ne m)
    ((pairProd_eq e h n).symm.trans (pairProd_eq e h' n))

end SignedPerm

namespace RelativeFilling
variable {S : Ambient} {a b : Boundary S}

lemma nodup (F : RelativeFilling a b) : F.slots.Nodup := by
  apply F.valid.apart.imp
  rintro s t h rfl
  exact Set.disjoint_left.mp h (s.port.center_body S.orientation) (s.port.center_body S.orientation)

/-- Signed exchange of labels, using only relative skein laws. -/
lemma cls_via {c : ℂ} {F G : RelativeFilling a b}
    (v : SignedPerm Slot.h F.slots G.slots c)
    (e : EqOn F.frame G.frame (S.slab a.time b.time)) : F.cls = c • G.cls := by
  generalize h : F.slots = l, g : G.slots = k at v
  induction v generalizing F G with
  | refl => rw [one_smul]; exact cls_reparam (.of_agree (h.trans g.symm) e)
  | swap p x y s => exact cls_swap (F := F) (G := G) ⟨p,s,x,y,h,g,e⟩
  | @trans l r _ _ _ v _ i j =>
    let A := F.perm r (h.symm ▸ v.perm)
    rw [i (F := F) (G := A) (fun _ _ => rfl) h rfl, j (F := A) (G := G) e rfl g,
      smul_smul]

end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## Signed partition into two blocks -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {α : Type*}

def sortSign (d : α → ℤ) (p : α → Bool) : List α → ℂ
  | [] => 1
  | x :: l => sortSign d p l * (if p x then 1 else koszulSign (d x) (weight d (l.filter p)))

variable (d : α → ℤ) (p : α → Bool)

lemma sortSign_via (l) :
    SignedPerm d l (l.filter p ++ l.filter (fun x => !p x)) (sortSign d p l) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    rw [sortSign]
    have e := ih.prefixWith [x]
    cases g : p x with
    | true =>
      simp only [g, Bool.not_true, List.filter_cons, ite_false, ite_true, mul_one,
        Bool.false_eq_true, List.cons_append]
      exact e
    | false =>
      simp only [g, Bool.not_false, List.filter_cons, ite_false, ite_true,
        Bool.false_eq_true]
      have j := (SignedPerm.block d [x] (l.filter p)).suffixWith (l.filter (fun x => !p x))
      simp only [List.append_assoc, weight_cons, weight_nil, add_zero] at j
      exact e.trans j

lemma sortSign_append (l r) :
    sortSign d p (l ++ r) = sortSign d p l * sortSign d p r *
      koszulSign (weight d (l.filter fun x => !p x)) (weight d (r.filter p)) := by
  induction l with
  | nil => simp [sortSign]
  | cons x l ih =>
    cases e : p x
    · simp only [List.cons_append, List.filter_cons, List.filter_append, sortSign,
        e, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, ih, weight_append,
        weight_cons, add_koszulSign, koszulSign_add]
      ring
    · simp [sortSign, ih, e]

lemma sortSign_block {l : List α} {x}
    (h : ∀ y ∈ l, p y = p x) (e : weight d l = d x) (r s) :
    sortSign d p (r ++ (l ++ s)) = sortSign d p (r ++ x :: s) := by
  have h1 : sortSign d p l = 1 := by

    clear e
    induction l with
    | nil => rfl
    | cons y l ih =>
      have k : ∀ z ∈ l, p z = p x := fun z g => h z (by simp [g])
      rw [sortSign, ih k, one_mul, h _ List.mem_cons_self]
      cases g : p x with
      | true => simp
      | false =>
        rw [List.filter_eq_nil_iff.mpr (fun z hz => by rw [k z hz, g]; simp :
          ∀ z ∈ l, ¬p z = true)]
        simp

  rw [sortSign_append, sortSign_append, sortSign_append, h1, sortSign]
  cases g : p x with
  | true =>
    have hu : l.filter p = l := List.filter_eq_self.mpr fun z hz => (h z hz).trans g
    have hv : l.filter (fun y => !p y) = [] :=
      List.filter_eq_nil_iff.mpr fun z hz => by simp [h z hz, g]
    simp [hu, hv, e, g]
  | false =>
    have hu : l.filter p = [] :=
      List.filter_eq_nil_iff.mpr fun z hz => by simp [h z hz, g]
    have hv : l.filter (fun y => !p y) = l :=
      List.filter_eq_self.mpr fun z hz => by simp [h z hz, g]
    simp [hu, hv, e, g]

variable {d : α → ℤ} {p : α → Bool}
  {β : Type*} {e : β → ℤ} {q : β → Bool} {R : α → β → Prop}

lemma sortSign_rel (agree : ∀ x y, R x y → d x = e y ∧ p x = q y)
    {l k} (h : List.Forall₂ R l k) :
    sortSign d p l = sortSign e q k := by
  have hw : ∀ {l k}, List.Forall₂ R l k → weight d (l.filter p) = weight e (k.filter q) := by
    intro l k a
    induction a with
    | nil => rfl
    | @cons x y l k t _ i =>
      simp only [List.filter_cons, (agree _ _ t).2]
      cases b : q y <;> simp [i, (agree _ _ t).1]
  induction h with
  | nil => rfl
  | cons g h ih =>
    simp only [sortSign, ih, hw h, (agree _ _ g).1, (agree _ _ g).2]

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SignedPerm

namespace PermutationSign

variable {α : Type*}

/-! Translate pair products into a list product. -/
private def pairs : List α → List (α × α)
  | [] => []
  | x :: l => l.map (x,·) ++ pairs l

private lemma pairProd_pairs (p : α → α → ℂ) (l) :
    pairProd p l = ((pairs l).map (fun q => p q.1 q.2)).prod := by
  induction l with
  | nil => rfl
  | cons x l h =>
    rw [pairs, List.map_append, List.prod_append, List.map_map, pairProd, h]
    rfl

private lemma first_in {z : α × α} (l : List α) (h : z ∈ pairs l) : z.1 ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, _, rfl⟩ | h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

private lemma pairs_nodup {l : List α} (h : l.Nodup) : (pairs l).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    obtain ⟨h, g⟩ := List.nodup_cons.mp h
    rw [pairs, List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ e => congrArg Prod.snd e) g, ih g, ?_⟩
    intro a ha b hb e; subst b
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact h (first_in _ hb)

private lemma all_pairs (l : List α) (R : α → α → Prop) :
    l.Pairwise R ↔ ∀ p ∈ pairs l, R p.1 p.2 := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    rw [pairs, List.pairwise_cons, ih]
    constructor
    · intro h p a
      rcases List.mem_append.mp a with u|u
      · obtain ⟨q, g, rfl⟩ := List.mem_map.mp u
        exact h.1 q g
      exact h.2 p u
    · exact fun h => ⟨fun y g => h (x, y)
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y, g, rfl⟩))),
        fun u v => h u (List.mem_append.mpr (Or.inr v))⟩

variable {n : ℕ}

def indices (n) : List (Fin n) := List.ofFn id

lemma nodup (n) : (indices n).Nodup :=
  List.nodup_ofFn.mpr Function.injective_id

@[simp] private lemma mem_pairs (u : Fin n × Fin n) :
    u ∈ pairs (indices n) ↔ u.1 < u.2 := by
  refine ⟨?_, ?_⟩
  · have t : (indices n).Pairwise (· < ·) := List.pairwise_ofFn.mpr fun _ _ e => e
    exact (all_pairs _ _).mp t u
  · have t : (indices n).Pairwise (fun x y => (x, y) ∈ pairs (indices n)) :=
      (all_pairs _ _).mpr fun _ e => e
    exact fun e => List.pairwise_ofFn.mp t e

private lemma signsProd (f : α → Prop) [DecidablePred f] (l : List α) :
    (l.map (fun x => if f x then (-1 : ℂ) else 1)).prod =
      (-1 : ℂ) ^ (l.filter fun x => decide (f x)).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases e : f x
    · simp [e, ih, pow_succ']
    simp [e, ih]

variable (j : Fin n → Bidegree) (w : Equiv.Perm (Fin n))

private lemma koszulSign_mod (x y) :
    koszulSign x y = if x % 2 = 1 ∧ y % 2 = 1 then -1 else 1 := by
  unfold koszulSign; rw [neg_one_zpow_eq_ite]
  by_cases hx : Even (x*y)
  · have h := mt (Int.odd_mul (m := x) (n := y)).mpr
        (not_not_intro hx ∘ Int.not_even_iff_odd.mpr)
    rw [Int.odd_iff, Int.odd_iff] at h
    simp [h, hx]
  obtain ⟨a, b⟩ := Int.odd_mul.mp (Int.not_even_iff_odd.mp hx)
  simp [hx, Int.odd_iff.mp a, Int.odd_iff.mp b]

private def letter (a b : Fin n) : ℂ :=
  if w b < w a then koszulSign (j a).1 (j b).1 else 1

private lemma letter_rule (x y : Fin n) (h : x ≠ y) :
    letter j w x y = koszulSign (j x).1 (j y).1 * letter j w y x := by
  rcases lt_or_gt_of_ne (w.injective.ne h) with e|e
  · simp [letter, e, e.not_gt, koszulSign_symm (j y).1 (j x).1, koszulSign_sq]
  simp [letter, e, e.not_gt]

private lemma original : pairProd (letter j w) (indices n) = Filling.koszulSign j w := by
  let l := pairs (indices n)
  let p := fun q : Fin n × Fin n =>
    w q.2 < w q.1 ∧ (j q.1).1 % 2 = 1 ∧ (j q.2).1 % 2 = 1
  have e : (fun q : Fin n × Fin n => letter j w q.1 q.2) =
      (fun q => if p q then (-1 : ℂ) else 1) := by
    funext q
    unfold letter p
    rw [koszulSign_mod]
    split_ifs <;> grind
  let k := l.filter fun q => decide (p q)
  have set_eq : k.toFinset =
      Finset.univ.filter fun q : Fin n × Fin n =>
        q.1 < q.2 ∧ w q.2 < w q.1 ∧ (j q.1).1 % 2 = 1 ∧ (j q.2).1 % 2 = 1 := by
    ext q; simp [l, k, p]
  have kn : k.Nodup := (pairs_nodup (nodup n)).filter _
  rw [Filling.koszulSign, pairProd_pairs, e, signsProd p, ← set_eq,
    List.toFinset_card_of_nodup kn]

lemma via : SignedPerm (fun i => (j i).1) (indices n) (List.ofFn w.symm)
    (Filling.koszulSign j w) := by
  have h : pairProd (letter j w) (List.ofFn w.symm) = 1 :=
    pairProd_one (List.pairwise_ofFn.mpr fun _ _ g => by simp [letter, g.not_gt])
  have a : (indices n).Perm (List.ofFn w.symm) :=
    (List.perm_ext_iff_of_nodup (nodup n)
      (List.nodup_ofFn.mpr w.symm.injective)).mpr <| by
        intro i; rw [indices, List.mem_ofFn, List.mem_ofFn]
        exact iff_of_true ⟨i, rfl⟩ (w.symm.surjective i)
  obtain ⟨c, g⟩ := of_perm (fun i => (j i).1) a
  have e : pairProd (letter j w) (indices n) =
      c * pairProd (letter j w) (List.ofFn w.symm) :=
    pairProd_eq (d := fun i => (j i).1) (letter_rule j w) g (nodup n)
  rw [original, h, mul_one] at e
  exact e.symm ▸ g

lemma via_map (f : Fin n → α) (d : α → ℤ) (e : ∀ i, d (f i) = (j i).1) :
    SignedPerm d (List.ofFn f) (List.ofFn (f ∘ w.symm)) (Filling.koszulSign j w) := by
  have h := SignedPerm.map f d (l := indices n) (m := List.ofFn w.symm)
    (by rw [show d ∘ f = _ from funext e]; exact via j w)
  simpa [indices, List.map_ofFn] using h

end PermutationSign

end

end OAI.Geometry.Skein.SeparatingCut
