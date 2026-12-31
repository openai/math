module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.Mix.DeckMix
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Grades, dimension normalizations and tape shuffles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open scoped Classical
variable {B : Type}

abbrev Grade (B : Type) := Multiplicative (ℕ × Multiset B)

variable {g h k : Grade B}

open Multiplicative

def mass (g : Grade B) : Multiset B := (toAdd g).2

def red : Grade B := ofAdd (1,0)
def letter (b : B) : Grade B := ofAdd (0,{b})

lemma bare_mul : mass (g * h) = 0 ↔ mass g = 0 ∧ mass h = 0 :=
  by
    change mass g + mass h = 0 ↔ _
    rw [← Multiset.card_eq_zero]
    simp

lemma grade_induction {P : Grade B → Prop} (one : P 1) (generator : P red)
    (bath : ∀ b, P (letter b)) (mul : ∀ g h, P g → P h → P (g * h)) : ∀ g, P g := by
  intro g
  obtain ⟨⟨n,s⟩,rfl⟩ := ofAdd.surjective g
  induction n with
  | zero =>
    induction s using Multiset.induction with
    | empty => exact one
    | @cons b s ih => rw [← Multiset.singleton_add]; exact mul _ _ (bath b) ih
  | succ n ih =>
    simpa [red, ← ofAdd_add] using mul _ _ ih generator

instance mixFin (u v : Multiset B) : Fintype (Mix u v) := Fintype.ofFinite _

/-- Positive size of shuffle space. -/
def count (u v : Multiset B) : ℕ+ := ⟨_, Fintype.card_pos (α := Mix u v)⟩

lemma count_symm (u v : Multiset B) : count u v = count v u :=
  Subtype.ext (Fintype.card_congr (Mix.swap u v))

@[simp] lemma count_zero (u : Multiset B) : count u 0 = 1 :=
  letI : Unique (Mix u 0) := Mix.unique (.inr rfl)
  Subtype.ext Fintype.card_unique

lemma count_assoc (u v w : Multiset B) :
    count (u + v) w * count u v = count u (v + w) * count v w := by
  apply Subtype.ext
  have h := Fintype.card_congr (Mix.assoc u v w)
  rw [Fintype.card_prod,Fintype.card_prod] at h
  exact h

/-- Target twist monoid for the base size. -/
@[ext] structure Twist (B : Type) where
  weight : Multiset B
  num : ℕ+

namespace Twist

instance : One (Twist B) := ⟨⟨0,1⟩⟩

instance : Mul (Twist B) :=
  ⟨fun x y => ⟨x.weight + y.weight, count x.weight y.weight * x.num * y.num⟩⟩

variable (x y : Twist B)

@[simp] lemma weight_one : (1 : Twist B).weight = 0 := rfl
@[simp] lemma num_one : (1 : Twist B).num = 1 := rfl
@[simp] lemma weight_mul : (x * y).weight = x.weight + y.weight := rfl
lemma num_mul : (x * y).num = count x.weight y.weight * x.num * y.num := rfl

instance : CommMonoid (Twist B) where
  mul_one _ := by ext : 1 <;> simp [num_mul]
  one_mul _ := by ext : 1 <;> simp [num_mul, count_symm 0]
  mul_comm x y := by
    ext : 1
    · exact add_comm _ _
    · rw [num_mul,num_mul,count_symm]; ac_rfl
  mul_assoc x y z := by
    ext : 1
    · exact add_assoc _ _ _
    · simp only [num_mul,weight_mul,← mul_assoc]
      rw [count_assoc]
      ac_rfl

end Twist

def factorial (s : Multiset B) : Twist B :=
  (s.map (fun b => Twist.mk {b} 1)).prod

@[simp] lemma weight_factorial (s : Multiset B) : (factorial s).weight = s := by
  induction s using Multiset.induction with
  | empty => simp [factorial]
  | cons => simp_all [factorial]

/-- Size of a dimension-one row. -/
def base (g : Grade B) (K : ℕ+) : ℕ+ :=
  (factorial (mass g)).num * K ^ (toAdd g).1

@[simp] lemma base_one (K : ℕ+) : base (B := B) 1 K = 1 := by
  simp [base, factorial, mass]

@[simp] lemma base_red (K : ℕ+) : base (B := B) red K = K := by
  simp [base, factorial, mass, red]

@[simp] lemma base_letter (K : ℕ+) (b : B) : base (letter b) K = 1 := by
  simp [base, factorial, mass, letter]

lemma base_mul (g h : Grade B) (K : ℕ+) :
    base (g * h) K = count (mass g) (mass h) * base g K * base h K := by
  have e : factorial (mass (g*h)) = factorial (mass g) * factorial (mass h) := by
    simp [factorial,mass]
  simp only [base,e,Twist.num_mul,weight_factorial,toAdd_mul,Prod.fst_add,pow_add]
  ac_rfl

/-! ### Positions and tapes -/

abbrev Pos (g : Grade B) : Type := ↥(standard (mass g))
abbrev Sh (g h : Grade B) := Mix (mass g) (mass h)

lemma pos_bare (t : mass g = 0) : IsEmpty (Pos g) :=
  ⟨fun i => by simpa [t] using i.property⟩

set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible] def pos_letter (b : B) : Unique (Pos (letter b)) :=
  let h : Fintype.card (Pos (letter b)) = 1 := by
    simp [Pos,← weight_card,mass,letter]
  let e := Fintype.card_eq_one_iff.mp h
  ⟨⟨e.choose⟩,e.choose_spec⟩

lemma label_letter (b : B) (i : Pos (letter b)) : i.val.1 = b := by
  obtain ⟨q,h⟩ := (weight_eq_singleton _ b).mp (weight_standard (mass (letter b)))
  rcases i with ⟨i,hi⟩
  rw [h, Finset.mem_singleton] at hi
  exact congrArg Prod.fst hi

def mulPosFn (m : Sh g h) : Pos g ⊕ Pos h → Pos (g*h) :=
  Sum.elim
    (fun i => ⟨slot m.L i.val, m.sub_l (by rw [← m.move_L,slot_mem_move]; exact i.prop)⟩)
    (fun i => ⟨slot m.R i.val, m.sub_r (by rw [← m.move_R,slot_mem_move]; exact i.prop)⟩)

set_option backward.isDefEq.respectTransparency.types false in
def mulPos (m : Sh g h) : Pos g ⊕ Pos h ≃ Pos (g*h) :=
  Equiv.ofBijective (mulPosFn m) (by
    have surj : Function.Surjective (mulPosFn m) := by
      rintro ⟨i,hi⟩
      change i ∈ standard (mass g + mass h) at hi
      rw [← m.union, ← m.move_L, ← m.move_R, Finset.mem_union] at hi
      rcases hi with l|r
      · obtain ⟨i,h,rfl⟩ := Finset.mem_map.mp l
        exact ⟨.inl ⟨i,h⟩, rfl⟩
      · obtain ⟨i,h,rfl⟩ := Finset.mem_map.mp r
        exact ⟨.inr ⟨i,h⟩, rfl⟩
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨surj, ?_⟩
    rw [Fintype.card_sum]
    simp [Pos,← weight_card,mass])

abbrev Tape (p : B → ℕ+) (g : Grade B) := (i : Pos g) → Fin (p i.val.1).val

variable (p : B → ℕ+)

@[instance_reducible] def uniqueTape (t : mass g = 0) : Unique (Tape p g) :=
  letI := pos_bare t
  inferInstance

def bathTape (b : B) : Fin (p b).val ≃ Tape p (letter b) :=
  letI := pos_letter b
  (finCongr (by rw [label_letter])).trans
    (Equiv.piUnique (fun i : Pos (letter b) => Fin (p i.val.1).val)).symm

lemma readBath (b : B) x i : (bathTape p b x i).val = x.val := by
  let := pos_letter b
  obtain rfl := Subsingleton.elim i default
  have h := (bathTape p b).symm_apply_apply x
  exact congrArg Fin.val h

def join (m : Sh g h) : Tape p g × Tape p h ≃ Tape p (g*h) :=
  (Equiv.sumPiEquivProdPi (fun i => Fin (p (mulPos m i).val.1).val)).symm.trans
    (Equiv.piCongrLeft (fun i => Fin (p i.val.1).val) (mulPos m))

lemma readL (m : Sh g h) x y i :
    (join p m (x,y) (mulPos m (.inl i))).val = (x i).val := by
  erw [join, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]; rfl
lemma readR (m : Sh g h) x y i :
    (join p m (x,y) (mulPos m (.inr i))).val = (y i).val := by
  erw [join, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]; rfl

lemma tape_ext (he : g = h) (x : Tape p g) (y : Tape p h)
    (hyp : ∀ i, ∃ j, i.val = j.val ∧ (x i).val = (y j).val) :
    Equiv.cast (congrArg (Tape p) he) x = y := by
  subst h
  funext i
  obtain ⟨j,ij,h⟩ := hyp i
  obtain rfl := Subtype.ext ij
  exact Fin.ext h

lemma tape_left (m : Sh 1 g) x y :
    Equiv.cast (congrArg (Tape p) (one_mul _)) (join p m (x,y)) = y := by
  apply tape_ext p (one_mul _)
  intro i
  obtain ⟨i,rfl⟩ := (mulPos m).surjective i
  rcases i with i|i
  · exact (pos_bare (g := 1) rfl).false i |>.elim
  · exact ⟨i, slot_eq m.R 1 _ (by rw [move_one, m.move_R, m.r_all rfl]) i.prop, readR ..⟩

lemma tape_right (m : Sh g 1) x y :
    Equiv.cast (congrArg (Tape p) (mul_one _)) (join p m (x,y)) = x := by
  apply tape_ext p (mul_one _)
  intro i
  obtain ⟨i,rfl⟩ := (mulPos m).surjective i
  rcases i with i|i
  · exact ⟨i, slot_eq m.L 1 _ (by rw [move_one, m.move_L, m.l_all rfl]) i.prop, readL ..⟩
  · exact (pos_bare (g := 1) rfl).false i |>.elim

def flip (m : Sh g h) : Sh h g := Mix.flip m

lemma tape_swap (m : Sh g h) x y :
    Equiv.cast (congrArg (Tape p) (mul_comm ..)) (join p m (x,y)) = join p (flip m) (y,x) := by
  apply tape_ext p (mul_comm ..)
  intro i
  obtain ⟨i,rfl⟩ := (mulPos m).surjective i
  rcases i with i|i
  · exact ⟨mulPos (flip m) (.inr i),rfl,by rw [readL,readR]⟩
  · exact ⟨mulPos (flip m) (.inl i),rfl,by rw [readR,readL]⟩

def assoc (g h k : Grade B) :
    Sh (g*h) k × Sh g h ≃ Sh g (h*k) × Sh h k :=
  Mix.assoc (mass g) (mass h) (mass k)

/-- Leaf boards match after reassociation. -/
structure Matches (n : Sh (g*h) k) (m : Sh g h)
    (v : Sh g (h*k)) (w : Sh h k) : Prop where
  first : move (n.L * m.L) (standard (mass g)) = move v.L (standard (mass g))
  second : move (n.L * m.R) (standard (mass h)) = move (v.R * w.L) (standard (mass h))
  third : move n.R (standard (mass k)) = move (v.R * w.R) (standard (mass k))

lemma assoc_matches (n : Sh (g*h) k) (m : Sh g h) :
    Matches n m (assoc _ _ _ (n,m)).1 (assoc _ _ _ (n,m)).2 := by
  have h := Mix.assoc_respects (w := mass k) n m
  constructor <;> simp only [move_mul,Mix.move_L,Mix.move_R]
  · exact h.first
  · exact h.second
  · exact h.third

lemma tape_assoc (n : Sh (g*h) k) (m : Sh g h)
    (v : Sh g (h*k)) (w : Sh h k) (t : Matches n m v w) (x y z) :
    Equiv.cast (congrArg (Tape p) (mul_assoc ..)) (join p n (join p m (x,y),z)) =
      join p v (x,join p w (y,z)) := by
  apply tape_ext p (mul_assoc ..)
  intro i
  obtain ⟨i,rfl⟩ := (mulPos n).surjective i
  rcases i with i|i
  · obtain ⟨i,rfl⟩ := (mulPos m).surjective i
    rcases i with i|i
    · exact ⟨mulPos v (.inl i), slot_eq _ _ _ t.first i.prop, by rw [readL,readL,readL]⟩
    · exact ⟨mulPos v (.inr (mulPos w (.inl i))), slot_eq _ _ _ t.second i.prop,
        by rw [readL,readR,readR,readL]⟩
  · exact ⟨mulPos v (.inr (mulPos w (.inr i))), slot_eq _ _ _ t.third i.prop,
      by rw [readR,readR,readR]⟩

end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
