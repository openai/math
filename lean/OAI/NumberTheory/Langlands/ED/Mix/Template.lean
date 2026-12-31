module

public import OAI.NumberTheory.Langlands.ED.Mix.MixTest

/-! # Arbitrary-dimensional two-pencil test -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

variable {d e : Type} [Fintype d] [Fintype e]

abbrev up {d : Type} (x : d → GaussRat) : Width d := 0 + twice x

structure Shape (d e : Type) [Fintype d] [Fintype e] where
  left : d → GaussRat
  right : e → GaussRat
  hit : d ⊕ e → GaussRat
  flip : d ⊕ e → GaussRat
  finish :
    (0 : Width d).sum 0 + twice hit + twice flip = (up left).sum (up right)

def unary (neg : Bool) : Shape Unit Unit where
  left := auxRow
  right := auxRow
  hit := signed neg
  flip := signed (!neg)
  finish := mixed_flip neg

def conjugate (x : d → GaussRat) (y : e → GaussRat) : Shape d e where
  left i := (1+GaussRat.I) * x i
  right i := (1+GaussRat.I) * y i
  hit := Sum.elim x y
  flip := Sum.elim x (-y)
  finish := by
    have h : star GaussRat.I = -GaussRat.I := by ext <;> simp
    apply Width.ext
    rintro (i|i) (j|j)
    all_goals simp [up, twice, Rat.smul_def, h]
    all_goals ring_nf
    all_goals rw [pow_two, GaussRat.I_mul_I]; ring

open Division (Arrow sqS sqT castArrow)

variable [Division]

def inArrow {W V : Width d} (x : d → GaussRat) (h : W + twice x = V) :
    Bool → Arrow W V
  | false => castArrow rfl h (sqS _ _)
  | true => castArrow rfl h (sqT _ _)

def outArrow (W : Width d) (x : d → GaussRat) : Bool → Arrow W (W + twice x)
  | false => -sqT _ _
  | true => sqS _ _

variable (L : Shape d e)

abbrev floor (d e : Type) [Fintype d] [Fintype e] := (0 : Width d).sum (0 : Width e)

namespace Shape

abbrev cost := -twice L.hit
abbrev middle := floor d e + twice L.hit
abbrev top := (up L.left).sum (up L.right)

abbrev enter : Bool → Arrow L.cost (floor d e) :=
  inArrow L.hit (by rw [cost, floor, Width.sum_zero_zero, neg_add_cancel])

abbrev source : Bool → Arrow (floor d e) L.middle :=
  outArrow _ _

abbrev target : Bool → Arrow L.middle L.top :=
  inArrow L.flip L.finish

end Shape

abbrev leftRowArrow : Bool → Arrow 0 (up L.left) := inArrow _ rfl

structure Pattern (L : Shape d e) where
  N : Type
  [fin : Fintype N]
  f : N → Bool → Arrow 0 (up L.left)
  g : Bool → N → Arrow 0 (up L.right)
  factor : ∀ i j, ∑ k, Division.box (f k j) (g i k) =
    Division.comp (L.source j) (L.target i)
  rows : ∀ i b, ∃ k, ∀ j, f k j = if i = j then leftRowArrow L b else 0

attribute [instance] Pattern.fin

@[instance_reducible]
def Test.pattern {neg : Bool} (t : Test neg) : Pattern (unary neg) where
  N := t.N
  f := t.f
  g := t.g
  factor := by
    intro i j
    refine (t.factor i j).trans ?_
    cases i <;> cases j <;> rfl
  rows := by intro i b; have h := t.rows i b; cases b <;> exact h

variable [Division.Laws]

private theorem decomp (a : Arrow (floor d e) L.top) :
    ∃ (N : Type) (_ : Fintype N) (f : N → Arrow 0 (up L.left))
      (g : N → Arrow 0 (up L.right)), ∑ k, Division.box (f k) (g k) = a := by
  induction a using Division.box_induction with
  | box x y => exact ⟨Unit, inferInstance, fun _ => x, fun _ => y, by simp⟩
  | add _ _ h h' =>
    obtain ⟨N,_,f,g,rfl⟩ := h
    obtain ⟨N',_,f',g',rfl⟩ := h'
    exact ⟨N ⊕ N', inferInstance, Sum.elim f f', Sum.elim g g',
      by simp [Fintype.sum_sum_type]⟩

theorem exists_pattern : Nonempty (Pattern L) := by
  have zl (a : Arrow 0 (up L.right)) : Division.box (0 : Arrow 0 (up L.left)) a = 0 :=
    add_left_cancel ((Division.add_box (0 : Arrow 0 (up L.left)) 0 a).symm.trans (by simp))
  have zr (a : Arrow 0 (up L.left)) : Division.box a (0 : Arrow 0 (up L.right)) = 0 :=
    add_left_cancel ((Division.box_add a (0 : Arrow 0 (up L.right)) 0).symm.trans (by simp))
  choose N inst f g h using fun i j => decomp L (Division.comp (L.source j) (L.target i))
  refine ⟨{
    N := (Σ i, Σ j, N i j) ⊕ (Bool × Bool)
    f := Sum.elim
      (fun k j => if k.2.1 = j then f _ _ k.2.2 else 0)
      (fun x j => if x.1 = j then leftRowArrow L x.2 else 0)
    g := fun i => Sum.elim (fun k => if k.1 = i then g _ _ k.2.2 else 0) 0
    rows := fun i b => ⟨.inr (i,b), fun _ => rfl⟩
    factor := fun i j => ?_
  }⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zr,
    Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simpa using h i j
    · intro j' _ k
      simp [k,zl]
    · simp
  · intro i' _ k
    simp [k,zr]
  · simp

end OAI.NumberTheory.Langlands.ED.Mix
