module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckBoards

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

public import Mathlib.Basic.Finite.Prod

/-!
# Binary shuffles and their reassociation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open scoped Classical
variable {B : Type}
  {u v w : Multiset B}

/-- A binary shuffle, presented as a two-coloring of the standard board. -/
@[ext]
structure Mix (u v : Multiset B) where
  l : Board B
  r : Board B
  weight_l : weight l = u
  weight_r : weight r = v
  disj : Disjoint l r
  union : l ∪ r = standard (u + v)

namespace Mix

variable (m : Mix u v)
attribute [simp] weight_l weight_r union

def L : Shift B := enter m.l
def R : Shift B := enter m.r

@[simp] lemma move_L : move m.L (standard u) = m.l := enter_move m.l m.weight_l

@[simp] lemma move_R : move m.R (standard v) = m.r := enter_move m.r m.weight_r

lemma sub_l : m.l ⊆ standard (u + v) := by rw [← m.union]; exact Finset.subset_union_left
lemma sub_r : m.r ⊆ standard (u + v) := by rw [← m.union]; exact Finset.subset_union_right

instance : Finite (Mix u v) :=
  Finite.of_injective
    (β := (standard (u + v)).powerset × (standard (u + v)).powerset)
    (fun m => (⟨m.l, Finset.mem_powerset.mpr m.sub_l⟩,
      ⟨m.r, Finset.mem_powerset.mpr m.sub_r⟩))
    (by intro m n h; simp at h; exact Mix.ext h.1 h.2)

/-- Pull back a coloring along the shift `e`. -/
def pull {l r : Board B} (hl : weight l = u) (hr : weight r = v) (d : Disjoint l r)
    (e : Shift B) (he : move e (standard (u + v)) = l ∪ r) : Mix u v where
  l := move e⁻¹ l
  r := move e⁻¹ r
  weight_l := by simpa
  weight_r := by simpa
  disj := by simpa
  union := by rw [← move_union, ← he, inv_move]

instance : Nonempty (Mix u v) := by
  obtain ⟨r,hr,d⟩ := exists_away (standard u) v
  exact ⟨pull (weight_standard u) hr d _
    (enter_move _ (by rw [weight_union _ _ d, weight_standard, hr]))⟩

def flip : Mix v u where
  l := m.r
  r := m.l
  weight_l := m.weight_r
  weight_r := m.weight_l
  disj := m.disj.symm
  union := by rw [Finset.union_comm, m.union, add_comm]

def swap (u v : Multiset B) : Mix u v ≃ Mix v u where
  toFun := flip
  invFun := flip
  left_inv _ := rfl
  right_inv _ := rfl

lemma l_empty (h : u = 0) : m.l = ∅ := (weight_eq_zero _).mp (m.weight_l.trans h)

lemma r_all (h : u = 0) : m.r = standard v := by
  subst u
  simpa [m.l_empty rfl] using m.union

lemma r_empty (h : v = 0) : m.r = ∅ := m.flip.l_empty h

lemma l_all (h : v = 0) : m.l = standard u := m.flip.r_all h

@[instance_reducible] def unique (h : u = 0 ∨ v = 0) : Unique (Mix u v) where
  default := Classical.ofNonempty
  uniq _ := by
    cases h with
    | inl a => ext : 1 <;> simp [l_empty _ a,r_all _ a]
    | inr a => ext : 1 <;> simp [r_empty _ a,l_all _ a]

/-- Compatibility of a reshuffle `((u,v),w) ↝ (u,(v,w))`:
the three leaf boards are preserved. -/
structure Respects (n : Mix (u + v) w) (m : Mix u v)
    (p : Mix u (v + w)) (q : Mix v w) : Prop where
  first : move n.L m.l = p.l
  second : move n.L m.r = move p.R q.l
  third : n.r = move p.R q.r

lemma rotate (n : Mix (u + v) w) (m : Mix u v) :
    ∃ r : Mix u (v + w) × Mix v w, Respects n m r.1 r.2 := by
  have h : move n.L m.l ∪ move n.L m.r = n.l := by rw [← move_union, m.union, move_L]
  obtain ⟨d₁,d₂⟩ := Finset.disjoint_union_left.mp (h.symm ▸ n.disj)
  let p : Mix u (v + w) :=
    { l := move n.L m.l
      r := move n.L m.r ∪ n.r
      weight_l := by simp
      weight_r := by rw [weight_union _ _ d₂]; simp
      disj := Finset.disjoint_union_right.mpr ⟨by simpa using m.disj,d₁⟩
      union := by rw [← Finset.union_assoc, h, n.union, add_assoc] }
  exact ⟨(p, pull (by simp) n.weight_r d₂ p.R p.move_R), rfl,
    (move_inv ..).symm,(move_inv ..).symm⟩

lemma left_unique {n n' : Mix (u + v) w} {m m' : Mix u v}
    {p : Mix u (v + w)} {q : Mix v w}
    (h : Respects n m p q) (h' : Respects n' m' p q) :
    n = n' ∧ m = m' := by
  have hl := h.first.trans h'.first.symm
  have hr := h.second.trans h'.second.symm
  have he := congrArg₂ (· ∪ ·) hl hr
  simp only [← move_union, union, move_L] at he
  obtain rfl := Mix.ext he (h.third.trans h'.third.symm)
  exact ⟨rfl, Mix.ext (Finset.map_inj.mp hl) (Finset.map_inj.mp hr)⟩

def turn : Mix (u + v) w × Mix u v ↪ Mix u (v + w) × Mix v w where
  toFun a := (rotate a.1 a.2).choose
  inj' := by
    intro a b h
    beta_reduce at h
    have ha := (rotate a.1 a.2).choose_spec
    rw [h] at ha
    obtain ⟨h₁,h₂⟩ := left_unique ha (rotate b.1 b.2).choose_spec
    exact Prod.ext h₁ h₂

def spin : Mix u (v + w) × Mix v w ↪ Mix (v + w) u × Mix v w :=
  ((swap _ _).prodCongr (.refl _)).toEmbedding

lemma turn_surj : Function.Surjective (turn (u := u) (v := v) (w := w)) := by
  let back : Mix u (v + w) × Mix v w ↪ Mix (u + v) w × Mix u v :=
    spin.trans (turn.trans (spin.trans (turn.trans spin)))
  exact Function.Surjective.of_comp (f := turn) (g := back)
    (Finite.surjective_of_injective (turn.injective.comp back.injective))

def assoc (u v w : Multiset B) :
    Mix (u + v) w × Mix u v ≃ Mix u (v + w) × Mix v w :=
  Equiv.ofBijective turn ⟨turn.injective,turn_surj⟩

lemma assoc_respects (n : Mix (u + v) w) (m : Mix u v) :
    Respects n m (assoc _ _ _ (n,m)).1 (assoc _ _ _ (n,m)).2 :=
  (rotate ..).choose_spec

end Mix
end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
