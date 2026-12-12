import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
The digon condition and the cycle relations force every matching of a minimal bar word to respect
the finer partition into tracks.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Annulus.ParallelCores.PlanarLines
open Function

@[ext]
structure Pairing (F : Type) where
  mate : F → F
  invol : Involutive mate
  free : ∀ x, mate x ≠ x

variable {F M : Type} {n : ℕ}

def followPairings (tau : Bool → Pairing F) : List Bool → F → F
| [], x => x
| s :: l, x => followPairings tau l ((tau s).mate x)

structure PairingSystem (F : Type) where
  Edge : Type
  coarse : F → Edge
  Track : Type
  fine : F → Track
  tau : Bool → Pairing F
  switch : ∀ s x, coarse ((tau s).mate x) ≠ coarse x
  follow : ∀ s {x y}, fine x = fine y → fine ((tau s).mate x) = fine ((tau s).mate y)
  separate : ∀ {x y}, (∀ l, coarse (followPairings tau l x) = coarse (followPairings tau l y)) → fine x = fine y

structure PairingFamily (F M : Type) extends PairingSystem F where
  wires : M → Pairing F
  localize : ∀ m x, coarse ((wires m).mate x) = coarse x
  inj : Injective wires

def PairingRigidity (safe : M → Prop) (step : M → M → Prop) (cap : Bool → M → Prop) : Prop :=
  ∀ (n : ℕ) (S : (Fin (n+1) → M) → Prop),
    (∀ w, S w → ∀ j : Fin n, step (w j.castSucc) (w j.succ)) →
    (∀ w, S w → cap false (w 0)) →
    (∀ w, S w → cap true (w (Fin.last n))) →
    (∀ w, S w → ∀ i, (∃ k, k ≠ i ∧ ¬ safe (w k)) →
      ∃ v, S v ∧ w i ≠ v i ∧ ∀ j, j ≠ i → w j = v j) →
    ∀ w, S w → ∀ i, safe (w i)

namespace PairingFamily
variable (D : PairingFamily F M) {a b c : M}

abbrev mate (m : M) := (D.wires m).mate

def Safe (m : M) : Prop := ∀ x, D.fine (D.mate m x) = D.fine x

def Digon (s : Bool) (m : M) : Prop :=
  ∀ x, D.mate m ((D.tau s).mate x) = (D.tau s).mate (D.mate m x)

/-- Agree away from the indicated edge. -/
def Off (e : D.Edge) (a b : M) := ∀ x, D.coarse x ≠ e → D.mate a x = D.mate b x

/-- At most one edge changes its matching. -/
def Flip (a b : M) : Prop :=
  ∀ x, D.mate a x ≠ D.mate b x → D.Off (D.coarse x) a b

lemma eq (h : ∀ x, D.mate a x = D.mate b x) : a = b :=
  D.inj (Pairing.ext (funext h))

variable {D} {e : D.Edge}

lemma Off.symm (h : D.Off e a b) : D.Off e b a := fun _ k => (h _ k).symm

lemma Off.trans (h : D.Off e a b) (k : D.Off e b c) : D.Off e a c :=
  fun _ g => (h _ g).trans (k _ g)

lemma Flip.symm (h : D.Flip a b) : D.Flip b a := fun _ k => (h _ k.symm).symm

lemma on_edge {x : F} (h : D.Flip a b) (k : ¬ D.Off (D.coarse x) a b) :
    D.mate a x = D.mate b x := by
  by_contra n
  exact k (h x n)

lemma neighbor_rigid (h : D.Off e a b)
    (p : D.Flip c a) (q : D.Flip c b) (k : ¬ D.Off e c a) : a = b := by
  have l : ¬ D.Off e c b := fun g => k (g.trans h.symm)
  refine D.eq fun x => ?_
  by_cases he : D.coarse x = e
  · subst e; exact (on_edge p k).symm.trans (on_edge q l)
  · exact h x he

lemma digon_rigid {s} (h : D.Off e a b)
    (p : D.Digon s a) (q : D.Digon s b) : a = b := by
  refine D.eq fun x => ?_
  by_cases he : D.coarse x = e
  · subst e
    exact (D.tau s).invol.injective
      ((p x).symm.trans ((h _ (D.switch s x)).trans (q x)))
  exact h x he

structure Support (D : PairingFamily F M) (S : (Fin (n+1) → M) → Prop) : Prop where
  step : ∀ w, S w → ∀ j : Fin n, D.Flip (w j.castSucc) (w j.succ)
  alt : ∀ w, S w → ∀ i, (∃ k, k ≠ i ∧ ¬ D.Safe (w k)) →
      ∃ v, S v ∧ w i ≠ v i ∧ ∀ j, j ≠ i → w j = v j

variable {S : (Fin (n+1) → M) → Prop}

theorem expose {x y : F} (bad : D.fine x ≠ D.fine y)
    (p : Support D S) {s} (cap : ∀ w, S w → D.Digon s (w 0))
    (i) (w) (hw : S w) (hxy : D.mate (w i) x = y) :
    ∃ v, S v ∧ D.mate (v 0) x = y := by
  induction i using Fin.induction generalizing w with
  | zero => exact ⟨w,hw,hxy⟩
  | succ j ih =>
    let R := fun v => S v ∧ D.mate (v j.succ) x = y
    have wR : R w := ⟨hw, hxy⟩
    have alt (v) (hv : R v) (k) (lt : k < j.succ) :
        ∃ u, R u ∧ v k ≠ u k ∧ ∀ l, l ≠ k → v l = u l := by
      obtain ⟨u, hu, ne, same⟩ := p.alt v hv.1 k ⟨j.succ, lt.ne',
        fun h => bad ((h x).symm.trans (congrArg _ hv.2))⟩
      exact ⟨u, ⟨hu, by rw [← same _ lt.ne', hv.2]⟩, ne, same⟩
    have vary (k) (lt : k < j.succ) (r) (nr : r ≠ k) :
        ∃ v, R v ∧ ¬ D.Off (D.coarse x) (v k) (v r) := by
      induction k using Fin.induction generalizing r with
      | zero =>
        by_contra! forced
        obtain ⟨u, hu, ne, same⟩ := alt w wR 0 lt
        have h := forced w wR
        rw [same _ nr] at h
        exact ne (digon_rigid (h.trans (forced u hu).symm) (cap w hw) (cap u hu.1))
      | succ t smaller =>
        have l : t.castSucc < t.succ := Nat.lt_succ_self _
        obtain ⟨v, hv, n⟩ := smaller (l.trans lt) t.succ l.ne'
        by_contra! forced
        obtain ⟨u, hu, ne, same⟩ := alt v hv t.succ lt
        have h := forced v hv
        rw [same _ nr] at h
        exact ne (neighbor_rigid (h.trans (forced u hu).symm)
          (p.step v hv.1 t) (by rw [same _ l.ne]; exact p.step u hu.1 t) n)
    have l : j.castSucc < j.succ := Nat.lt_succ_self _
    obtain ⟨v, hv, n⟩ := vary j.castSucc l j.succ l.ne'
    exact ih v hv.1 ((on_edge (p.step v hv.1 j) n).trans hv.2)

abbrev rev (w : Fin (n+1) → M) := w ∘ Fin.rev

lemma rev_rev (w : Fin (n+1) → M) : rev (rev w) = w := by ext; simp [rev]

theorem reversed (p : Support D S) : Support D (S ∘ rev) where
  step w h j := by simpa [rev,Fin.rev_succ,Fin.rev_castSucc] using (p.step (rev w) h j.rev).symm
  alt := by
    rintro w h i ⟨k, hk, bad⟩
    have neq : ∀ j, j ≠ i → j.rev ≠ i.rev := fun j hj e =>
      hj (by simpa using congrArg Fin.rev e)
    obtain ⟨v, hv, n, a⟩ := p.alt (rev w) h i.rev
      ⟨k.rev, neq k hk, by simpa [rev]⟩
    exact ⟨rev v, by rw [comp_apply,rev_rev]; exact hv, by simpa [rev] using n,
      fun j hj => by simpa [rev] using a _ (neq j hj)⟩

variable (D)

theorem pairingRigidity : PairingRigidity D.Safe D.Flip D.Digon := by
  intro n S step neg pos alt
  have p : Support D S := ⟨step, alt⟩
  have transport {x y} (bad : D.fine x ≠ D.fine y)
      {w} (hw : S w) {i} (e : D.mate (w i) x = y) (s) :
      ∃ v, S v ∧ ∃ j, D.mate (v j) ((D.tau s).mate x) = (D.tau s).mate y := by
    cases s
    · obtain ⟨v, hv, a⟩ := expose bad p neg i w hw e
      exact ⟨v, hv, 0, (neg v hv x).trans (congrArg _ a)⟩
    · have c : ∀ v, (S ∘ rev) v → D.Digon true (v 0) := by
        intro v hv; simpa [rev] using pos (rev v) hv
      obtain ⟨v, hv, a⟩ := expose bad (reversed p) c i.rev (rev w)
        (by simpa only [comp_apply, rev_rev]) (by simpa [rev])
      refine ⟨rev v, hv, Fin.last n, (pos (rev v) hv x).trans (congrArg _ ?_)⟩
      simpa [rev]
  have aligned (l) (x y) (bad : D.fine x ≠ D.fine y)
      (w) (hw : S w) (i) (e : D.mate (w i) x = y) :
      D.coarse (followPairings D.tau l x) = D.coarse (followPairings D.tau l y) := by
    induction l generalizing x y w i with
    | nil => subst y; exact (D.localize _ _).symm
    | cons s l ih =>
      obtain ⟨v, hv, j, k⟩ := transport bad hw e s
      exact ih _ _ (fun h => bad (by simpa only [(D.tau s).invol _] using D.follow s h)) v hv j k
  intro w hw i x
  symm
  by_contra n
  exact n (D.separate (fun l => aligned l _ _ n w hw i rfl))

end PairingFamily

def Fixed (a : Pairing F) {C : Type} (f : F → C) : Prop :=
  ∀ x, f (a.mate x) = f x

def Loops (a b : Pairing F) := Quot (fun x y => y = a.mate x ∨ y = b.mate x)

namespace Loops
open scoped Classical
variable (a b : Pairing F)

def atPt : F → Loops a b := Quot.mk _

lemma onto : Surjective (atPt a b) := Quot.mk_surjective

lemma first : Fixed a (atPt a b) := fun _ => (Quot.sound (.inl rfl)).symm

lemma second : Fixed b (atPt a b) := fun _ => (Quot.sound (.inr rfl)).symm

variable {a b} {C : Type}

def read (f : F → C) (ha : Fixed a f) (hb : Fixed b f) : Loops a b → C :=
  Quot.lift f (by rintro x _ (rfl|rfl); exact (ha x).symm; exact (hb x).symm)

def palette : (Loops a b → C) ≃ {f : F → C // Fixed a f ∧ Fixed b f} where
  toFun p := ⟨p ∘ atPt a b,
    fun _ => congrArg p (first a b _),fun _ => congrArg p (second a b _)⟩
  invFun f := read f.val f.property.1 f.property.2
  right_inv _ := rfl
  left_inv _ := (onto a b).injective_comp_right rfl

variable [Fintype F]

instance : Fintype (Loops a b) := Fintype.ofSurjective _ (onto a b)

def set (i : Loops a b) := Finset.univ.filter (atPt a b · = i)

lemma total : ∑ i : Loops a b, i.set.card = Fintype.card F :=
  (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

lemma two (i : Loops a b) : 2 ≤ i.set.card := by
  obtain ⟨x, rfl⟩ := onto a b i
  rw [← Finset.card_pair (a.free x)]
  exact Finset.card_le_card (by simp [set,Finset.insert_subset_iff,first a b x])

lemma four {x} (h : a.mate x ≠ b.mate x) :
    let n := (atPt a b x).set.card
    4 ≤ n ∧ (n = 4 → a.mate (b.mate x) = b.mate (a.mate x)) := by
  let s : Finset F := {a.mate (b.mate x), b.mate x, a.mate x, x}
  have sub : s ⊆ (atPt a b x).set := by
    simp [s,set,Finset.insert_subset_iff,first a b x,second a b x, first a b (b.mate x)]
  have num : s.card = 4 := by
    have hx : a.mate (b.mate x) ≠ x := by
      intro e
      exact h ((congrArg _ e.symm).trans (a.invol _))
    rw [show s = insert _ (insert _ _) from rfl, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair (a.free x)]
    · simp [b.free x, h.symm]
    · simp [a.free, a.invol.injective.ne (b.free x), hx]
  refine ⟨num ▸ Finset.card_le_card sub, fun he => ?_⟩
  have hx : b.mate (a.mate x) ≠ x := fun e =>
    h ((b.invol _).symm.trans (congrArg _ e))
  have m : b.mate (a.mate x) ∈ s := by
    rw [Finset.eq_of_subset_of_card_le sub (le_of_eq (he.trans num.symm))]
    simp [set,second a b (a.mate x),first a b x]
  symm
  simpa [s, b.invol.injective.ne (a.free x), b.free, hx] using m

private lemma inducedHom (c : Loops a b → ℕ) (hc : ∀ i, c i ≤ i.set.card) :
    ∑ i, c i ≤ Fintype.card F ∧
      (Fintype.card F ≤ ∑ i, c i → ∀ i, i.set.card = c i) := by
  rw [← total (a := a) (b := b)]
  refine ⟨Finset.sum_le_sum (fun i _ => hc i), fun h i => ?_⟩
  by_contra n
  exact h.not_gt (Finset.sum_lt_sum (fun i _ => hc i)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hc i) (Ne.symm n)⟩)

private lemma inducedHom_const {p} (h : ∀ i : Loops a b, p ≤ i.set.card) :
    p * Fintype.card (Loops a b) ≤ Fintype.card F ∧
      (Fintype.card F ≤ p * Fintype.card (Loops a b) → ∀ i : Loops a b, i.set.card = p) := by
  rw [Nat.mul_comm]
  simpa using inducedHom (fun _ => p) h

lemma bound : 2 * Fintype.card (Loops a b) ≤ Fintype.card F :=
  (inducedHom_const two).1

lemma agree (tight : Fintype.card F ≤ 2 * Fintype.card (Loops a b)) : a = b := by
  apply Pairing.ext; funext x
  by_contra h
  have := (four h).1
  rw [(inducedHom_const two).2 tight] at this
  contradiction

lemma single (tight : Fintype.card F ≤ 2 * Fintype.card (Loops a b) + 2)
    {x y} (hx : a.mate x ≠ b.mate x) (hy : a.mate y ≠ b.mate y) :
    atPt a b x = atPt a b y := by
  let c (i : Loops a b) := 2 + if i = atPt a b x then 2 else 0
  have hc : ∀ i, c i ≤ i.set.card := by
    intro i
    unfold c
    split
    · subst i; exact (four hx).1
    · exact two i
  have h := (four hy).1
  rw [(inducedHom c hc).2 (by rw [Nat.mul_comm] at tight; simpa [c, Finset.sum_add_distrib])] at h
  by_contra n
  unfold c at h
  rw [ite_eq_right (Ne.symm n)] at h
  contradiction

end Loops

namespace PairingFamily
open Loops
variable [Fintype F] (D : PairingFamily F M)

lemma flip {a b}
    (tight : Fintype.card F ≤ 2 * Fintype.card (Loops (D.wires a) (D.wires b)) + 2) :
    D.Flip a b := by
  intro x hx y hy
  by_contra n
  exact hy (congrArg (read D.coarse (D.localize a) (D.localize b))
    (single tight n hx))

omit [Fintype F] in
private lemma diff (s m x) : D.mate m x ≠ (D.tau s).mate x := fun h =>
  D.switch s x ((congrArg _ h.symm).trans (D.localize m x))

private lemma thick (s m) (i : Loops (D.wires m) (D.tau s)) : 4 ≤ i.set.card := by
  obtain ⟨x, rfl⟩ := onto _ _ i
  exact (four (D.diff s m x)).1

lemma bound (s m) : 4 * Fintype.card (Loops (D.wires m) (D.tau s)) ≤ Fintype.card F :=
  (inducedHom_const (D.thick s m)).1

lemma digon {s m}
    (tight : Fintype.card F ≤ 4 * Fintype.card (Loops (D.wires m) (D.tau s))) :
    D.Digon s m := fun x =>
  (four (D.diff s m x)).2 ((inducedHom_const (D.thick s m)).2 tight _)

end PairingFamily

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
