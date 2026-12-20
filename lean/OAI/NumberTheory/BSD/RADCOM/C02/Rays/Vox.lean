module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drops
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Recode
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Repeat

/-!
# Vox: raw local ray prototype

A `Line` at one tape index is a family of flights (over the temperature)
with sites on a line and possibly infinitely many columns. Evaluate on the
base apartment in physical units and take its `bill`, a Dusk ledger.

A `Vox` on one local prime is a sequence of lines over the tape.
The `Close` condition ensures the legs are near in normalized units.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Filter Topology OAI.NumberTheory.RankCircuits
open CT Fan Dusk
open scoped Classical

/-- A vertical line. -/
abbrev Line (p : Nat.Primes) (α : Type) :=
  ℕ+ → Flight ℝ (α → Cp p)

/-- The prototype. -/
abbrev Vox (p : Nat.Primes) (A : Rows ℕ) :=
  ∀ n, Line p (A n)

variable {p : Nat.Primes} {α β : Type} {A B : Rows ℕ}

namespace Line
variable (x : Line p α)

def bill (x : Line p α) (D : TPM.Deck E) (ι : Tilt) (a : Base) : Ledger D.S p α :=
  Flight.ledger D.S (fun t => (x t).push (fun z => D.a.site (a + z • r ι)) 1)

def Bound (x : Line p α) (c : ℝ) : Prop :=
  ∀ t z, z ∈ (x t).loc.supp → |z| ≤ c

lemma Bound.mono {x : Line p α} {c d : ℝ} (h : x.Bound c) (s : c ≤ d) :
    x.Bound d := fun t z hz => (h t z hz).trans s

def preimage (x : Line p α) (f : β → α) : Line p β :=
  fun t => (x t).rows f

def prod (x y : Line p α) : Line p α :=
  fun t => (x t).prod (y t)

def bonus (x : Line p α) (c : ℝ) : Line p α :=
  fun t => (x t).bonus c

def wire (p : Nat.Primes) (α : Type) [Finite α] (s : ℝ) : Line p α :=
  fun _ => Flight.wire _ _ s

def tensor (x : Line p α) (y : Line p β) : Line p (α × β) :=
  fun t => (x t).tensor (y t)

variable {σ : Type} [Fintype σ]

def many (x : σ → Line p α) : Line p α :=
  fun t => Flight.pi (fun i => x i t)

def copies (σ : Type) [Fintype σ] (x : Line p α) : Line p (σ → α) :=
  fun t => Flight.pack (fun _ => x t)

variable (D : TPM.Deck E) (ι : Tilt) (a : Base)

lemma bill_preimage (f : β → α) :
    (x.preimage f).bill D ι a = pre f (x.bill D ι a) := by
  simp only [bill, preimage, Flight.push_rows, Flight.ledger_rows]

lemma bill_prod (y : Line p α) :
    (x.prod y).bill D ι a = x.bill D ι a + y.bill D ι a := by
  simp only [bill, prod, Flight.push_prod, Flight.ledger_prod]

lemma bill_bonus (c : ℝ) :
    (x.bonus c).bill D ι a = x.bill D ι a + cash c := by
  simp only [bill, bonus, Flight.push_bonus, Flight.ledger_bonus, one_mul]

lemma bill_wire [Finite α] [Nonempty α] (s : ℝ) :
    (wire p α s).bill D ι a = stamp D.S p (D.a.site (a + s • r ι)) id := by
  simp only [bill, wire, Flight.push_wire, Flight.ledger_wire]

lemma bill_tensor (y : Line p β) :
    (x.tensor y).bill D ι a =
      pre Prod.fst (x.bill D ι a) + pre Prod.snd (y.bill D ι a) := by
  simp only [bill, tensor, Flight.push_tensor, Flight.ledger_tensor]

lemma bill_many (x : σ → Line p α) :
    (many x).bill D ι a = ∑ i, (x i).bill D ι a := by
  simp only [bill, many, Flight.push_pi, Flight.ledger_pi]

lemma bill_copies :
    (copies σ x).bill D ι a = repeatBy σ (x.bill D ι a) := by
  simp only [bill, copies, Flight.push_pack, Flight.ledger_pack, repeatBy_apply]

variable {x} {c : ℝ}

lemma Bound.preimage (h : x.Bound c) (f : β → α) :
    (x.preimage f).Bound c := h

open OAI.NumberTheory.Transcendence.Tensor

lemma Bound.prod {y : Line p α} (h : x.Bound c) (g : y.Bound c) :
    (x.prod y).Bound c := fun t z hz =>
  ((x t).loc.supp_prod (y t).loc hz).elim (h t z) (g t z)

lemma Bound.bonus (h : x.Bound c) (s : ℝ) : (x.bonus s).Bound c := h

lemma bound_wire [Finite α] {s : ℝ} (h : |s| ≤ c) : (wire p α s).Bound c := by
  intro t z hz
  have : z = s := Layout.supp_atom s α hz
  rwa [this]

lemma Bound.tensor {y : Line p β} (h : x.Bound c) (g : y.Bound c) :
    (x.tensor y).Bound c :=
  (h.preimage Prod.fst).prod (g.preimage Prod.snd)

lemma bound_many {x : σ → Line p α} (h : ∀ i, (x i).Bound c) :
    (many x).Bound c := by
  intro t z hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi (fun i => (x i t).loc) hz)
  exact h i t z hi

lemma Bound.copies (h : x.Bound c) : (copies σ x).Bound c := by
  intro t z hz
  obtain ⟨_,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi (fun _ : σ => (x t).loc) hz)
  exact h t z hi

end Line

namespace Vox

def act (g : A.Gate B) (x : Vox p A) : Vox p B :=
  fun n => (x n).preimage (g n).symm

def tensor (x : Vox p A) (y : Vox p B) : Vox p (A.prod B) :=
  fun n => (x n).tensor (y n)

def rep (d : ℕ → ℕ) (x : Vox p A) : Vox p (copies d A) :=
  fun n => (x n).copies _

def origin (p : Nat.Primes) (A : Rows ℕ) : Vox p A :=
  fun _ => .wire _ _ 0

def bill (x : Vox p A) (D : TPM.Deck E) (n : ℕ) := (x n).bill D

variable (D : TPM.Deck E) (n : ℕ) (ι : Tilt) (a : Base) (x : Vox p A)

lemma bill_act (g : A.Gate B) :
    (x.act g).bill D n ι a = pre (g n).symm (x.bill D n ι a) :=
  Line.bill_preimage ..

lemma bill_tensor (y : Vox p B) :
    (x.tensor y).bill D n ι a =
      pre Prod.fst (x.bill D n ι a) + pre Prod.snd (y.bill D n ι a) :=
  Line.bill_tensor ..

lemma bill_rep (d : ℕ → ℕ) :
    (x.rep d).bill D n ι a = repeatBy (Fin (d n)) (x.bill D n ι a) :=
  Line.bill_copies ..

lemma bill_origin :
    (origin p A).bill D n ι a = stamp D.S p (D.a.site a) id := by
  simp only [bill, origin, Line.bill_wire, zero_smul, add_zero]

def Close (x : Vox p A) : Prop :=
  ∀ᶠ n in Tape.limFilter, (x n).Bound (Tape.n n ^ 5 : ℝ)

variable {x}

lemma close_origin : (origin p A).Close :=
  Eventually.of_forall fun _ => Line.bound_wire ((abs_zero.trans_le (by positivity)))

lemma Close.act (h : x.Close) (g : A.Gate B) : (x.act g).Close :=
  h.mono fun _ hx => hx.preimage _

lemma Close.tensor (h : x.Close) {y : Vox p B} (k : y.Close) :
    (x.tensor y).Close :=
  (h.and k).mono fun _ z => z.1.tensor z.2

lemma Close.rep (h : x.Close) (d : ℕ → ℕ) : (x.rep d).Close :=
  h.mono fun _ hx => hx.copies

def Like (D : TPM.Deck E) (x y : Vox p A) : Prop :=
  ∀ᶠ n in Tape.limFilter, ∀ ι a, x.bill D n ι a = y.bill D n ι a

variable {D} {x y z : Vox p A}

lemma Like.symm (h : x.Like D y) : y.Like D x :=
  h.mono fun _ h ι a => (h ι a).symm

lemma Like.refl : x.Like D x :=
  .of_forall fun _ _ _ => rfl

lemma Like.trans (h : x.Like D y) (k : y.Like D z) : x.Like D z :=
  (h.and k).mono fun _ z ι a => (z.1 ι a).trans (z.2 ι a)

lemma Like.act (h : x.Like D y) (g : A.Gate B) :
    (x.act g).Like D (y.act g) := by
  apply h.mono; intro _ hx ι a
  rw [bill_act, bill_act, hx]

lemma Like.tensor {u v : Vox p B} (h : x.Like D y) (k : u.Like D v) :
    (x.tensor u).Like D (y.tensor v) := by
  apply (h.and k).mono; intro _ h ι a
  rw [bill_tensor, bill_tensor, h.1, h.2]

lemma Like.rep (h : x.Like D y) (d : ℕ → ℕ) :
    (x.rep d).Like D (y.rep d) := by
  apply h.mono; intro _ hx ι a
  rw [bill_rep, bill_rep, hx]

end Vox

/-- Gate on repeated symbols. -/
abbrev repeatGate (d : ℕ → ℕ) (g : A.Gate B) :
    (copies d A).Gate (copies d B) :=
  fun n => Equiv.piCongrRight (fun _ => g n)

/-- Gate from product into a repeated symbol. -/
abbrev zip {C : Rows ℕ} (d : ℕ → ℕ) (g : (A.prod B).Gate C) :
    ((copies d A).prod (copies d B)).Gate (copies d C) :=
  fun n => (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (repeatGate d g n)

namespace Vox

variable {D : TPM.Deck E}

lemma like_origin_act (g : A.Gate B) :
    ((origin p A).act g).Like D (origin p B) := by
  apply Eventually.of_forall; intro n ι a
  rw [bill_act, bill_origin, bill_origin, pre_stamp]
  exact stamp_congr _ _ _ (fun _ _ => (g n).symm.injective.eq_iff)

lemma like_origin_tensor :
    ((origin p A).tensor (origin p B)).Like D (origin p (A.prod B)) := by
  apply Eventually.of_forall; intro n ι a
  rw [bill_tensor, bill_origin, bill_origin, bill_origin, pre_stamp, pre_stamp, stamp_add]
  rfl

lemma like_origin_rep (d : ℕ → ℕ) :
    ((origin p A).rep d).Like D (origin p (copies d A)) := by
  apply Eventually.of_forall; intro n ι a
  rw [bill_rep, bill_origin, bill_origin, repeatBy_stamp]
  rfl

lemma like_repeatGate (d : ℕ → ℕ) (g : A.Gate B) (x : Vox p A) :
    ((x.rep d).act (repeatGate d g)).Like D ((x.act g).rep d) := by
  apply Eventually.of_forall; intro n ι a
  rw [bill_act, bill_rep, bill_rep, bill_act]
  simp only [repeatBy_apply, map_sum, pre_pre]
  rfl

lemma like_zip {C : Rows ℕ} (d : ℕ → ℕ) (g : (A.prod B).Gate C)
    (x : Vox p A) (y : Vox p B) :
    (((x.rep d).tensor (y.rep d)).act (zip d g)).Like D (((x.tensor y).act g).rep d) := by
  apply Eventually.of_forall; intro n ι a
  simp only [bill_act, bill_tensor, bill_rep, repeatBy_apply, map_add, map_sum, pre_pre]
  rfl

lemma like_split (x : Vox p A) {d d₁ d₂ : ℕ → ℕ} (h : ∀ n, d n = d₁ n + d₂ n) :
    ∃ g : ((copies d₁ A).prod (copies d₂ A)).Gate (copies d A),
      (((x.rep d₁).tensor (x.rep d₂)).act g).Like D (x.rep d) := by
  let e (n : ℕ) : Fin (d₁ n) ⊕ Fin (d₂ n) ≃ Fin (d n) :=
    finSumFinEquiv.trans (finCongr (h n).symm)
  refine ⟨fun n => (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((e n).arrowCongr (.refl _)), Eventually.of_forall ?_⟩
  intro n ι a
  simp only [bill_act, bill_tensor, bill_rep, repeatBy_apply, map_add, map_sum, pre_pre]
  rw [← Equiv.sum_comp (e n), Fintype.sum_sum_type]
  rfl

end Vox
end OAI.NumberTheory.BSD.RADCOM.Rays
