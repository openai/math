module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Join

/-! # Positive integer divisions, by repeated binary combination

For ordinary use in the T section. Each combination is by monoidal
isomorphisms of functors. Thus, in particular, combining k factors
as a right-associated product gives identifications compatible with
gates, structural swaps and products. No assertion about coherence
between factoring-k-then-l and factoring-(kl) is needed here.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith
variable {K : LabelKit} {R : Arith}

abbrev Mixer (F : PosReal → Regs K.groupoid R) :=
  ∀ {a b t : PosReal} (_ : (a : ℝ) + b = t),
    SGBin (F a).toSGFun (F b).toSGFun (F t).toSGFun

variable {F : PosReal → Regs K.groupoid R}
variable (m : Mixer F) (S : LMS R.B) {L : Lab K}

def Divides (x : ∀ t, S ((F t).row L)) : Prop :=
  ∀ ⦃a b t : PosReal⦄ (h : (a : ℝ) + b = t),
    S.act ((m h).iso L) (S.mul (x a) (x b)) = x t

/-- Rate for n+1 copies. -/
def many (a : PosReal) : ℕ → PosReal
  | 0 => a
  | n+1 => a + many a n

lemma many_val (a : PosReal) (n : ℕ) : (many a n : ℝ) = ((n : ℝ)+1) * a := by
  induction n with
  | zero => simp [many]
  | succ n ih =>
    change (a : ℝ) + many a n = _
    rw [ih, Nat.cast_succ]
    ring

def combineMany (a : PosReal) (x : S ((F a).row L)) :
    (n : ℕ) → S ((F (many a n)).row L)
  | 0 => x
  | n+1 => S.act ((m (a := a) (b := many a n) (t := many a (n+1)) rfl).iso L)
      (S.mul x (combineMany a x n))

variable {m S}

lemma Divides.combine {x : ∀ t, S ((F t).row L)} (h : Divides m S x)
    (a : PosReal) (n : ℕ) :
    combineMany m S a (x a) n = x (many a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [combineMany, ih]
    exact h _

lemma exists_many (t : PosReal) (n : ℕ) : ∃ a, many a n = t := by
  refine ⟨⟨t / ((n : ℝ)+1), div_pos t.2 (by positivity)⟩,Subtype.ext ?_⟩
  rw [many_val]
  exact mul_div_cancel₀ _ (by positivity)

namespace Stage
variable {B : Base} {o : Loom K} [LengthComplete B.R.G] (S : Stage B o)

def mixer : Mixer S.regs := fun {a b t} h => S.bin (.plus a b t h)

lemma Woven.divides {S : Stage B o} {T : LMS B.R.B} {x : ∀ t, T (S.row t L)} (h : S.Woven x) :
    Divides S.mixer T x :=
  fun _ _ _ e => h.plus _ _ _ e

end Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
