module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Cross

/-! # Record legs

The raw two-stamp realization of the records, and its symmetry rules.
Later we show the price identity between any two heights.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Filter OAI.NumberTheory.RankCircuits CT Fan Dusk

variable {p : Nat.Primes} {A B : Rows ℕ} {D : TPM.Deck E}

/-- Centering, used for all models: shift by minus half this
`height`. Here we use the record formula for height. -/
def recordShift (α : Type) (s : ℝ) : ℝ :=
  -(logCard α * s) / 2

/-- The two-stamp record line. -/
def Line.record (p : Nat.Primes) (α : Type) [Finite α] (s : ℝ) : Line p α :=
  ((wire p α 0).prod (wire p α s)).bonus (recordShift α s)

/-- The record prototype at time t. -/
def Vox.record (p : Nat.Primes) (A : Rows ℕ) (t : ℝ) : Vox p A :=
  fun n => Line.record p _ (Tape.n n * t)

namespace Line
variable {α : Type} [Finite α]

lemma bound_record (s : ℝ) : (record p α s).Bound |s| :=
  ((bound_wire (by simp)).prod (bound_wire le_rfl)).bonus _

lemma bill_record [Nonempty α] (s : ℝ) (ι : Tilt) (a : Base) :
    (record p α s).bill D ι a =
    stamp D.S p (D.a.site a) id + stamp D.S p (D.a.site (a + s • r ι)) id +
    cash (recordShift α s) := by
  simp only [record, bill_bonus, bill_prod, bill_wire, zero_smul, add_zero]
end Line

namespace Vox

lemma close_record (t : ℝ) : (record p A t).Close := by
  filter_upwards [((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp Tape.tendsto_n_real).eventually
    (eventually_ge_atTop |t|)] with n hn
  apply (Line.bound_record _).mono
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Tape.n n : ℝ)), pow_succ' _ 4]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

lemma bill_record (t : ℝ) (n : ℕ) (ι : Tilt) (a : Base) :
    (record p A t).bill D n ι a =
    stamp D.S p (D.a.site a) id +
    stamp D.S p (D.a.site (a + ((Tape.n n : ℝ) * t) • r ι)) id +
    cash (recordShift (A n) (Tape.n n * t)) :=
  Line.bill_record ..

lemma like_record_zero : (record p A 0).Like D (origin p A) := by
  apply Eventually.of_forall; intro n ι a
  simp [bill_record, bill_origin, recordShift, token_sq]

lemma like_record_act (g : A.Gate B) (t : ℝ) :
    ((record p A t).act g).Like D (record p B t) := by
  apply Eventually.of_forall; intro n ι a
  have e (s : D.S.Site) : stamp D.S p s (id ∘ (g n).symm) = stamp D.S p s id :=
    stamp_congr _ _ _ fun _ _ => (g n).symm.injective.eq_iff
  simp only [bill_act, bill_record, map_add, pre_stamp, e, pre_cash, recordShift,
    logCard_equiv (g n)]

lemma like_record_tensor (t : ℝ) :
    ((record p A t).tensor (record p B t)).Like D (record p (A.prod B) t) := by
  apply Eventually.of_forall; intro n ι a
  have e (s : ℝ) : recordShift (A.prod B n) s =
      recordShift (A n) s + recordShift (B n) s := by
    rw [recordShift, show logCard (A.prod B n) = _ from logCard_prod ..,
      recordShift, recordShift]
    ring
  simp only [bill_tensor, bill_record, map_add, pre_stamp, pre_cash, e]
  rw [add_add_add_comm, add_add_add_comm (stamp ..), stamp_add, stamp_add]
  rfl

lemma like_record_rep (t : ℝ) (d : ℕ → ℕ) :
    ((record p A t).rep d).Like D (record p (copies d A) t) := by
  apply Eventually.of_forall; intro n ι a
  have e (s : ℝ) :
      recordShift (copies d A n) s = d n * recordShift (A n) s := by
    rw [recordShift, show logCard (copies d A n) = _ from logCard_fun ..,
      Nat.card_fin, recordShift]
    ring
  simp only [bill_rep, bill_record, map_add, repeatBy_stamp, repeatBy_cash,
    Fintype.card_fin, e]
  rfl

/-- A stamp at anchor (for record ownership and cost comparisons). -/
def Stamped (D : TPM.Deck E) (x : Vox p A) : Prop :=
  ∀ᶠ n in Tape.limFilter, ∀ ι a, Free (stamp D.S p (D.a.site a) id) (x.bill D n ι a)

lemma stamped_record (t : ℝ) : (record p A t).Stamped D := by
  apply Eventually.of_forall; intro n ι a
  rw [bill_record]
  exact ((free_refl _).more _).more _

lemma Stamped.like_control {x : Vox p A} (h : x.Stamped D)
    (g : (A.prod B).Gate (A.prod B)) (hg : ∀ n w, (g n w).1 = w.1) :
    ((x.tensor (origin p B)).act g).Like D (x.tensor (origin p B)) := by
  apply h.mono; intro n hx ι a
  rw [bill_act, bill_tensor, bill_origin, pre_stamp]
  have e (w) : ((g n).symm w).1 = w.1 := by rw [← hg n _, Equiv.apply_symm_apply]
  rw [← (hx ι a).eq, map_add (pre Prod.fst), pre_stamp, add_assoc, stamp_add]
  change pre (g n).symm (pre Prod.fst (x.bill D n ι a) + stamp _ _ _ id) =
    pre Prod.fst (x.bill D n ι a) + stamp _ _ _ id
  rw [map_add, pre_pre, pre_stamp]
  have he : Prod.fst ∘ (g n).symm = Prod.fst := funext e
  rw [he]
  exact congrArg _ (stamp_congr _ _ _ (fun _ _ => (g n).symm.injective.eq_iff))

end Vox
end OAI.NumberTheory.BSD.RADCOM.Rays
