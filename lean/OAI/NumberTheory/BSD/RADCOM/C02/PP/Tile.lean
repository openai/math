module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Mat
public import OAI.NumberTheory.BSD.RADCOM.C02.Layout
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Desk
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Layout Moment Filter MeasureTheory
open scoped ENNReal Topology

/-! ## Row mass and balance -/

section

variable {ι : Type*} [Nonempty ι] {A B C D : Rows ι}

/-- Reference mass: recovers exact row cardinality ratios within balance classes. -/
def mass (A : Rows ι) : ℝ := (Fintype.card (A (Classical.arbitrary ι)) : ℝ)

theorem mass_pos (A : Rows ι) : 0 < mass A := Nat.cast_pos.mpr Fintype.card_pos

theorem mass_ne (A : Rows ι) : mass A ≠ 0 := (mass_pos A).ne'

@[simp] theorem mass_sum (A B : Rows ι) : mass (A.sum B) = mass A + mass B := by
  simp [mass, Rows.sum]

@[simp] theorem mass_prod (A B : Rows ι) : mass (A.prod B) = mass A * mass B := by
  simp [mass, Rows.prod]

@[simp] theorem mass_unit : mass (Rows.unit ι) = 1 := by
  simp [mass, Rows.unit, Rows.const]

/-- Relative cardinality does not depend on the index. -/
def Bal (A B : Rows ι) : Prop :=
  ∀ i, (Fintype.card (A i) : ℝ) * mass B = (Fintype.card (B i) : ℝ) * mass A

namespace Bal

@[refl] theorem refl (A : Rows ι) : Bal A A := fun _ => rfl

theorem rfl : Bal A A := refl A

@[symm] theorem symm (h : Bal A B) : Bal B A := fun i => (h i).symm

theorem trans (h : Bal A B) (k : Bal B C) : Bal A C := by
  intro i
  apply mul_right_cancel₀ (mass_ne B)
  rw [mul_right_comm, h i, mul_right_comm, k i, mul_right_comm]

theorem sum (h : Bal A B) (k : Bal A C) : Bal A (B.sum C) := by
  intro i
  rw [mass_sum, mul_add, h i, k i, ← add_mul]
  simp [Rows.sum]

theorem left (h : Bal A B) : Bal (A.sum B) A := (rfl.sum h).symm

theorem right (h : Bal A B) : Bal (A.sum B) B := (h.symm.sum rfl).symm

theorem prod (h : Bal A B) (k : Bal C D) : Bal (A.prod C) (B.prod D) := by
  intro i
  rw [mass_prod, mass_prod]
  simp only [Rows.prod, Fintype.card_prod, Nat.cast_mul]
  rw [mul_mul_mul_comm, h i, k i, mul_mul_mul_comm]

end Bal
end

/-! ## Tile -/

/-- Algebra on the plates: push by rational row maps, relabel, tensor. -/
structure Tile (ι : Type 1) (τ : Type) where
  plate : Rows ι → Layout τ → Plate
  push {A B L} (f : Mat A B) (x : plate A L) : plate B L
  rel {A L M} (r : Hom L M) (x : plate A L) : plate A M
  ten {A B L M} (x : plate A L) (y : plate B M) : plate (A.prod B) (L ++ₗ M)

  push_id {A L} (x : plate A L) : push .id x = x
  push_comp {A B C L} (f : Mat B C) (g : Mat A B) (x : plate A L) :
    push (f ⋄ g) x = push f (push g x)
  push_lift {A B L} (f : Mat A B) (x : plate A L) (t) :
    push f ((plate A L).lift x t) = (plate B L).lift (push f x) t
  push_sup {A B L} (f : Mat A B) (x y : plate A L) :
    push f (x ⊔ y) = push f x ⊔ push f y
  push_add {A B L} (f g : Mat A B) (x : plate A L) :
    push (f + g) x ≤ push f x ⊔ push g x
  push_scalar {A L} (q : ℚ) (x : plate A L) :
    push (q • Mat.id) x ≤ x
  push_zero {A B L} (x : plate A L) (y : plate B L) : push 0 x ≤ y
  push_o {A B} (f : Mat A B) (L) : push f (plate A L).o ≤ (plate B L).o

  rel_id {A L} (x : plate A L) : rel (.refl L) x = x
  rel_trans {A L M N} (r : Hom L M) (s : Hom M N) (x : plate A L) :
    rel (r.trans s) x = rel s (rel r x)
  rel_lift {A L M} (r : Hom L M) (x : plate A L) (t) :
    rel r ((plate A L).lift x t) = (plate A M).lift (rel r x) t
  rel_sup {A L M} (r : Hom L M) (x y : plate A L) :
    rel r (x ⊔ y) = rel r x ⊔ rel r y
  rel_o (A) {L M} (r : Hom L M) : rel r (plate A L).o = (plate A M).o
  rel_push {A B L M} (r : Hom L M) (f : Mat A B) (x : plate A L) :
    rel r (push f x) = push f (rel r x)

  unit {A L} (x : plate A L) :
    rel (.right L) (push (.gate (.runit A)) (ten x (plate (Rows.unit ι) .empty).o)) = x
  swap {A B L M} (x : plate A L) (y : plate B M) :
    rel (.swap L M) (push (.gate (.swap A B)) (ten x y)) = ten y x
  assoc {A B C L M N} (x : plate A L) (y : plate B M) (z : plate C N) :
    rel (.assoc L M N) (push (.gate (.assoc A B C)) (ten (ten x y) z)) = ten x (ten y z)

  lift_ten {A B L M} (x : plate A L) (y : plate B M) (t) :
    ten ((plate A L).lift x t) y = (plate _ _).lift (ten x y) t
  ten_lift {A B L M} (x : plate A L) (y : plate B M) (t) :
    ten x ((plate B M).lift y t) = (plate _ _).lift (ten x y) t
  sup_ten {A B L M} (x x' : plate A L) (y : plate B M) :
    ten (x ⊔ x') y = ten x y ⊔ ten x' y
  ten_sup {A B L M} (x : plate A L) (y y' : plate B M) :
    ten x (y ⊔ y') = ten x y ⊔ ten x y'
  ten_o (A B L M) : ten (plate A L).o (plate B M).o = (plate _ _).o
  push_ten {A B C D L M} (f : Mat A C) (g : Mat B D) (x : plate A L) (y : plate B M) :
    push (f ⊡ g) (ten x y) = ten (push f x) (push g y)
  rel_ten {A B L M L' M'} (r : Hom L L') (s : Hom M M')
      (x : plate A L) (y : plate B M) :
    rel (r.append s) (ten x y) = ten (rel r x) (rel s y)

variable {ι : Type 1} {τ : Type}

instance : CoeFun (Tile ι τ) (fun _ => Rows ι → Layout τ → Plate) := ⟨Tile.plate⟩

section
variable {A B : Rows ι} {L : Layout τ}

/-- Direct sum over a common layout. -/
def Tile.sum (X : Tile ι τ) (x : X A L) (y : X B L) : X (A.sum B) L :=
  X.push .inl x ⊔ X.push .inr y

abbrev Tile.lift (X : Tile ι τ) (x : X A L) (t : ℝ) : X A L := (X A L).lift x t

end

/-! ## Rank and generator hypotheses -/

abbrev Rank (X : Tile ι τ) := ∀ ⦃A L⦄, X A L → ℝ≥0∞

/-- Rank laws at one scale. No finiteness or normalization required. -/
structure IsRank [Nonempty ι] (X : Tile ι τ) (J : ℝ) (r : Rank X) : Prop where
  mono {A L} {x y : X A L} (h : x ≤ y) : r x ≤ r y
  push {A B L} (h : Bal A B) (f : Mat A B) (x : X A L) :
    r (X.push f x) ≤ r x
  rel {A L M} (g : Hom L M) (x : X A L) :
    r (X.rel g x) = r x
  lift {A L} (x : X A L) (t) :
    r (X.lift x t) = ENNReal.ofReal (Real.exp (t / J)) * r x
  sum {A B L} (h : Bal A B) (x : X A L) (y : X B L) :
    r (X.sum x y) = r x + r y
  triangular {A B L} (h : Bal A B) (x : X A L) (y : X (A.sum B) L) :
    r x + r (X.push .snd y) ≤ r (X.push .inl x ⊔ y)

/-- Prices against opposite origin; chosen generators. -/
structure Env (X : Tile ι τ) where
  Q {A L} : X A L → ℝ → ℝ≥0∞
  Gen {A L} : X A L → Prop

namespace Env

variable {X : Tile ι τ} (E : Env X)

def rank [Nonempty ι] (J : ℝ) : Rank X :=
  fun {A} {_} x => ENNReal.ofReal (mass A) * E.Q x J

section
variable {A : Rows ι} {L : Layout τ}

def Fair (x : X A L) : Prop := ∀ ⦃J⦄, 0 < J → E.Q x J ≠ ⊤

def T (x : X A L) (J : ℝ) : ℝ := J * ((E.Q x J).toReal - 1)

def v (x : X A L) : ℝ := limUnder atTop (E.T x)

def rawCall (x y : X A L) (t : ℝ) : ℝ :=
  E.v (x ⊔ X.lift y (-t)) - E.v x

def rawHalf (x y : X A L) : ℝ :=
  ∫ t in Set.Ioi 0, E.rawCall x y t + E.rawCall y x t

end

variable [Nonempty ι]

class Laws (E : Env X) : Prop where
  isRank {J} (hJ : 0 < J) : IsRank X J (E.rank J)
  origin {J} (hJ : 0 < J) (A L) : E.Q (X A L).o J = 1
  prod {A B L M J} {x : X A L} {y : X B M} (hx : E.Fair x) (hy : E.Fair y)
      (hJ : 0 < J) :
    E.Q (X.ten x y) J = E.Q x J * E.Q y J
  anti {A L J J'} {x : X A L} (hx : E.Fair x) (hJ : 0 < J) (hJJ' : J ≤ J') :
    E.T x J' ≤ E.T x J

  gen_o (A L) : E.Gen (X A L).o
  gen_iso {A B L} (f : Iso A B) {x : X A L} (hx : E.Gen x) : E.Gen (X.push f.hom x)
  gen_rel {A L M} (r : Hom L M) {x : X A L} (hx : E.Gen x) : E.Gen (X.rel r x)
  gen_lift {A L} {x : X A L} (hx : E.Gen x) (t) : E.Gen (X.lift x t)
  gen_sum {A B L} (h : Bal A B) {x : X A L} {y : X B L} (hx : E.Gen x) (hy : E.Gen y) :
    E.Gen (X.sum x y)
  gen_ten {A B L M} {x : X A L} {y : X B M} (hx : E.Gen x) (hy : E.Gen y) :
    E.Gen (X.ten x y)

  fair {A L} {x : X A L} (hx : E.Gen x) : E.Fair x
  lim {A L} {x : X A L} (hx : E.Gen x) : Tendsto (E.T x) atTop (𝓝 (E.v x))
  tail {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    IntegrableOn (E.rawCall x y) (Set.Ioi 0)

/-- Spectator for permutation control; no generation or size condition. -/
def Boost {B M} (z : X B M) : Prop :=
  ∀ ⦃J⦄, 0 < J → ∃ r : Rank X, IsRank X J r ∧
    ∀ ⦃A L⦄ (x : X A L), r (X.ten x z) = E.rank J x

end Env
end OAI.NumberTheory.BSD.RADCOM.PP
