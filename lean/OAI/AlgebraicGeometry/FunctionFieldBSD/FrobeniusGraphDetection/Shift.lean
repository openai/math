module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Tail

/-!
# Shifts in distribution order

`W` stores vectors indexed by a multiset of symbols, in bounded weight;
think coefficients in the space dual to truncated polynomials.
The operator `lower` in a slot shifts one symbol away (dual to a sum of
multiplications by the variables), scaling in that slot by the corresponding
`zeta`. The slot operators commute.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable (s : Stage k C q)

/-- Total weight. -/
def mass (a : Multiset s.Z) : ℕ := (a.map s.wt).sum

lemma mass_zero : s.mass 0 = 0 := by simp [mass]

lemma mass_cons (z : s.Z) (a) : s.mass (z ::ₘ a) = s.wt z + s.mass a := by simp [mass]

lemma card_le_mass (a) : Multiset.card a ≤ s.mass a := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons z a ih =>
    rw [Multiset.card_cons, mass_cons]
    have := s.wt_pos z
    omega

/-- Distribution basis index. -/
@[ext] structure D where
  bag : Multiset s.Z
  small : s.mass bag < q

instance : Zero s.D := ⟨⟨0, by rw [mass_zero]; exact s.pos⟩⟩

variable {s}

namespace D

lemma bag_zero : (0 : s.D).bag = 0 := rfl

/-- Distribution order. -/
def deg (a : s.D) : ℕ := a.bag.card

lemma deg_lt (a : s.D) : a.deg < q := lt_of_le_of_lt (s.card_le_mass _) a.small

instance : Fintype s.D := by
  classical
  let f (a : s.D) (z : s.Z) : Fin q :=
    ⟨a.bag.count z, lt_of_le_of_lt (Multiset.count_le_card _ _) a.deg_lt⟩
  exact Fintype.ofInjective f (fun _ _ h =>
    D.ext (Multiset.ext.mpr (fun z => congrArg Fin.val (congrFun h z))))

/-- Remaining weight. -/
def room (a : s.D) : ℕ := q - s.mass a.bag

lemma room_le (a : s.D) : a.room ≤ q := Nat.sub_le ..
lemma room_pos (a : s.D) : 0 < a.room := Nat.sub_pos_of_lt a.small
lemma room_zero : (0 : s.D).room = q := by simp [room, bag_zero, mass_zero]

/-- A step in the multiset. -/
def Next (a : s.D) (z : s.Z) (b : s.D) : Prop := b.bag = z ::ₘ a.bag

variable {a b : s.D} {z : s.Z}

lemma Next.deg (h : a.Next z b) : b.deg = a.deg + 1 := by
  unfold D.deg
  rw [h, Multiset.card_cons]

lemma Next.room (h : a.Next z b) : a.room = s.wt z + b.room := by
  have e := b.small
  unfold D.room
  rw [h, mass_cons] at e ⊢
  omega

end D

variable (s)

/-- Our variable in the feasibility problem. -/
abbrev W (ι : Type) := s.D → U k C q ι

/-- Extend by zero and evaluate. -/
def atBag (a : Multiset s.Z) : s.W ι →ₗ[k] U k C q ι :=
  if h : s.mass a < q then LinearMap.proj ⟨a, h⟩ else 0

variable {s}

lemma atBag_bag (a : s.D) (w : s.W ι) : s.atBag a.bag w = w a := by
  rw [atBag, dite_eq_left a.small]
  rfl

lemma D.Next.atBag {a b : s.D} {z} (h : a.Next z b) (w : s.W ι) :
    s.atBag (z ::ₘ a.bag) w = w b := by rw [← h, atBag_bag]

lemma next_or_zero (a : s.D) (z : s.Z) :
    (∃ b, a.Next z b) ∨ s.atBag (ι := ι) (z ::ₘ a.bag) = 0 := by
  by_cases h : s.mass (z ::ₘ a.bag) < q
  · exact .inl ⟨⟨_, h⟩, rfl⟩
  · right; rw [atBag, dite_eq_right h]

variable (s)

/-- Symbol shift scaling one slot. -/
def factor (i : Pos q) (z : s.Z) (j : Pos q) : C :=
  if j = i then s.zeta z else 1

/-- Slot operator lowering distribution order. -/
def lower (i : Pos q) : Module.End k (s.W ι) :=
  LinearMap.pi fun a =>
    ∑ z, (scale (s.factor i z)).comp (s.atBag (z ::ₘ a.bag))

lemma lower_apply (i) (w : s.W ι) (a) :
    s.lower i w a = ∑ z, scale (s.factor i z) (s.atBag (z ::ₘ a.bag) w) := by
  simp [lower, LinearMap.sum_apply]

lemma atBag_lower (i) (w : s.W ι) (a) :
    s.atBag a (s.lower i w) = ∑ z, scale (s.factor i z) (s.atBag (z ::ₘ a) w) := by
  rw [atBag]; split
  · exact s.lower_apply i w ⟨a, _⟩
  · rename_i h
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    have hz : ¬ s.mass (z ::ₘ a) < q := by rw [mass_cons]; omega
    rw [atBag, dite_eq_right hz, LinearMap.zero_apply, map_zero]

lemma lower_comm (i j) : Commute (s.lower (ι := ι) i) (s.lower j) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext; intro w; funext a
  rw [End.mul_apply, End.mul_apply, lower_apply, lower_apply]
  simp only [atBag_lower, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by
    rw [Multiset.cons_swap x y, scale_comm]))

lemma lower_nil (i) : (s.lower (ι := ι) i)^q = 0 := by
  apply LinearMap.ext
  intro w
  have go (n : ℕ) (a : s.D) (h : q ≤ n + a.deg) :
      (s.lower i ^ n) w a = 0 := by
    induction n generalizing a with
    | zero => have := a.deg_lt; omega
    | succ n ih =>
      rw [pow_succ', End.mul_apply, lower_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases next_or_zero (ι := ι) a z with ⟨b, hb⟩ | hz
      · rw [hb.atBag, ih b (by rw [hb.deg]; omega), map_zero]
      · rw [hz]; simp
  exact funext (fun a => go q a (by omega))

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
