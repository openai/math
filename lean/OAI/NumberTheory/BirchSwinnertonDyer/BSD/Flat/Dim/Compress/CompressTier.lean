module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Board
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Rules

/-!
# Term-style tier calculus

A source `s` on Ω gives an input view `s.key`.
On board `b`, use tier t to budget circuits of cost
`b.tier t`. Ideally t a constant or cheap max-plus expression.

* `s.Got t y`: recover y (given source), cost tier t,
  i.e. `Reads` judgement.
* `s.Reg t y`: register array of finite scalar
  values, i.e. Got t array of their standard rank numbers `num`.

We use term style:
```
   have hx := s.input.fst.snd
   have haddr : s.Reg 0 y := s.input.snd
   have h := (hx.zip haddr.got).pair ...
   ...
   exact (...).up
```

When constructing `Reads` proof,
```
   let s := Source.of b input
   change s.Got 10000 _
   ...
```

For registers and array operations, see TierOps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

structure Source (b : Board) (Ω : Type) where
  α : Type
  [view : View α]
  key : Ω → α

attribute [instance] Source.view

variable {Ω Θ I J α β γ : Type} {b : Board}

@[instance_reducible] def Source.of (b : Board) [View α] (key : Ω → α) : Source b Ω where
  α := α
  key := key

def Source.Got (s : Source b Ω) (t : ℕ) [View α] (x : Ω → α) : Prop :=
  Reads (b.tier t) s.key x


opaque numEquiv (α : Type) [Finite α] : α ≃ Fin (Nat.card α) :=
  letI := Fintype.ofFinite α
  Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

open Classical in
/-- Rank in a finite type (junk otherwise). -/
def num (x : α) : ℕ :=
  if _h : Finite α then numEquiv α x else 0

section
variable [Finite α]
lemma num_eq (x : α) : num x = (numEquiv α x : ℕ) := by rw [num, _root_.dite_eq_left (inferInstance : Finite α)]
lemma num_lt (x : α) : num x < Nat.card α := (num_eq x).trans_lt (numEquiv α x).isLt
lemma num_inj : Function.Injective (@num α) := by
  intro x y h
  rw [num_eq, num_eq] at h
  exact (numEquiv α).injective (Fin.ext h)
end

def Source.Reg (s : Source b Ω) (t : ℕ) (x : Ω → I → α) : Prop :=
  s.Got t (fun ω i => num (x ω i))

variable {t u : ℕ}
namespace Board
variable (b)


private lemma pow_le (x : ℕ) (hx : 0 < x) (n m : ℕ) (h : n ≤ m) :
    x^n ≤ x^m := Nat.pow_le_pow_right hx h

lemma le10000 (n : ℕ) (h : n ≤ 10000) : b.H^n ≤ b.H^10000 :=
  pow_le b.H (b.one 1) n 10000 h

lemma tier_add (t u : ℕ) : b.tier t + b.tier u ≤ b.tier (max t u + 1) := by
  rw [tier_step]
  have hp : 2 ≤ b.H^10000 := (by simpa using b.H_big : 2 ≤ b.H^1).trans (b.le10000 _ (by decide))
  exact (Nat.add_le_add (b.tier_mono (le_max_left ..)) (b.tier_mono (le_max_right ..))).trans
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hp)


lemma low_pay : b.W 127 ≤ b.H^10000 :=
  b.low.trans_le (b.le10000 127 (by decide))

lemma tier_mul {m : ℕ} (hm : m ≤ b.W 127) (t : ℕ) :
    m * b.tier t ≤ b.tier (t+1) := by
  rw [tier_step, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (hm.trans b.low_pay)

lemma tier_low {m k : ℕ} (hm : m ≤ b.L) (hk : k ≤ b.W 127) :
    m*k ≤ b.tier 0 := by
  rw [tier_zero]
  exact Nat.mul_le_mul hm (hk.trans b.low_pay)

end Board

namespace Source

theorem input (s : Source b Ω) : s.Got 0 s.key :=
  (Reads.id _).mono (Nat.zero_le _)

theorem const (s : Source b Ω) [View α] (x : α) : s.Got 0 (fun _ => x) :=
  (Reads.const _ x).mono (Nat.zero_le _)

variable {s : Source b Ω}

namespace Got
variable [View α] [View β] [View γ] {x : Ω → α} {y : Ω → β}

theorem reads (hx : s.Got t x) : Reads (b.tier t) s.key x := hx

theorem up (hx : s.Got t x) (bound : t ≤ u := by tier_le) : s.Got u x :=
  hx.reads.mono (b.tier_mono bound)

theorem cong (hx : s.Got t x) {z : Ω → α} (h : ∀ ω, x ω = z ω) : s.Got t z :=
  (funext h) ▸ hx

theorem trans (hx : s.Got t x) (hy : Reads (b.tier u) x y) : s.Got (max t u + 1) y :=
  (hx.reads.trans hy).mono (b.tier_add t u)


theorem step (hx : s.Got t x) (hy : Reads (b.tier 0) x y) : s.Got (t+1) y :=
  (hx.trans hy).up

theorem map (hx : s.Got t x) {f : α → β} (hf : Wired f) :
    s.Got t (fun ω => f (x ω)) := hx.reads.map hf

theorem pair (hx : s.Got t x) (hy : s.Got u y) :
    s.Got (max t u + 1) (fun ω => (x ω, y ω)) :=
  (hx.reads.pair hy.reads).mono (b.tier_add ..)

theorem fst {z : Ω → α × β} (h : s.Got t z) : s.Got t (fun ω => (z ω).1) :=
  h.map Wired.id.fst

theorem snd {z : Ω → α × β} (h : s.Got t z) : s.Got t (fun ω => (z ω).2) :=
  h.map Wired.id.snd

theorem zip {x : Ω → I → α} {y : Ω → I → β}
    (hx : s.Got t x) (hy : s.Got u y) :
    s.Got (max t u + 1) (fun ω i => (x ω i, y ω i)) :=
  (hx.pair hy).map (Wired.pi (fun i => (Wired.id.fst.app i).pair (Wired.id.snd.app i)))

theorem zip_fst {z : Ω → I → α × β} (h : s.Got t z) :
    s.Got t (fun ω i => (z ω i).1) :=
  h.map (Wired.pi (fun i => (Wired.id.app i).fst))


theorem zip_snd {z : Ω → I → α × β} (h : s.Got t z) :
    s.Got t (fun ω i => (z ω i).2) :=
  h.map (Wired.pi (fun i => (Wired.id.app i).snd))

theorem repeatOn (hx : s.Got t x) (I : Type) : s.Got t (fun ω (_ : I) => x ω) :=
  hx.map (Wired.pi (fun _ => Wired.id))

theorem split {z : Ω → I ⊕ J → α}
    (hi : s.Got t (fun ω i => z ω (.inl i))) (hj : s.Got u (fun ω j => z ω (.inr j))) :
    s.Got (max t u + 1) z := by
  apply ((hi.pair hj).map (f := fun p => Sum.elim p.1 p.2) ?_).cong
  · intro ω; funext i; cases i <;> rfl
  exact Wired.pi (fun
    | .inl i => Wired.id.fst.app i
    | .inr j => Wired.id.snd.app j)

variable {δ : I → Type} [∀ i, View (δ i)] {z : Ω → ∀ i, δ i}

theorem pi [Finite I] (h : ∀ i, s.Got t (fun ω => z ω i))
    (size : Nat.card I ≤ b.W 127 := by board_size) :
    s.Got (t+1) z := by
  let := Fintype.ofFinite I
  exact (Reads.pi_const (fun i => (h i).reads)).mono
    (b.tier_mul (Board.card_as_nat size) t)

theorem app (hz : s.Got t z) (i : I) : s.Got t (fun ω => z ω i) :=
  hz.map (Wired.id.app i)

theorem reindex (hz : s.Got t z) (f : J → I) :
    s.Got t (fun ω j => z ω (f j)) :=
  hz.map (Wired.pi (fun _ => Wired.id.app _))


theorem curry {x : Ω → I × J → α} (hx : s.Got t x) :
    s.Got t (fun ω i j => x ω (i,j)) :=
  hx.map (Wired.pi fun _ => Wired.pi fun _ => Wired.id.app _)

theorem uncurry {x : Ω → I → J → α} (hx : s.Got t x) :
    s.Got t (fun ω (p : I × J) => x ω p.1 p.2) :=
  hx.map (Wired.pi fun _ => (Wired.id.app _).app _)

theorem mapRows {x : Ω → I → α} (hx : s.Got t x) {f : I → α → β}
    (hf : ∀ i, Wired (f i)) : s.Got t (fun ω i => f i (x ω i)) :=
  hx.map (Wired.pi fun i => (hf i).comp (Wired.id.app i))

theorem each {x : Ω → I → α} (hx : s.Got t x) {f : α → β} (hf : Wired f) :
    s.Got t (fun ω i => f (x ω i)) := hx.mapRows (fun _ => hf)

end Got

section
variable {x : Ω → I → α}

theorem Reg.got (hx : s.Reg t x) : s.Got t (fun ω i => num (x ω i)) := hx

theorem Got.reg (hx : s.Got t (fun ω i => num (x ω i))) : s.Reg t x := hx

theorem Reg.up (hx : s.Reg t x) (bound : t ≤ u := by tier_le) : s.Reg u x :=
  hx.got.up bound

theorem Reg.cong (hx : s.Reg t x) {z : Ω → I → α} (h : ∀ ω i, x ω i = z ω i) :
    s.Reg t z :=
  (funext fun ω => funext (h ω)) ▸ hx

theorem static (s : Source b Ω) (f : I → α) : s.Reg 0 (fun _ => f) :=
  s.const _


theorem Reg.reindex (hx : s.Reg t x) (f : J → I) : s.Reg t (fun ω j => x ω (f j)) :=
  hx.got.reindex f

theorem Reg.split {z : Ω → I ⊕ J → α}
    (hi : s.Reg t (fun ω i => z ω (.inl i))) (hj : s.Reg u (fun ω j => z ω (.inr j))) :
    s.Reg (max t u + 1) z :=
  Got.split hi.got hj.got

theorem Reg.pi [Finite J] {z : Ω → J × I → α}
    (h : ∀ j, s.Reg t (fun ω i => z ω (j,i)))
    (size : Nat.card J ≤ b.W 127 := by board_size) : s.Reg (t+1) z :=
  (Got.pi (fun j => (h j).got) size).uncurry
end

/-! Iteration when each step is charged a fixed level (useful for loops that depend on
planner parameters). Fix step Γ, write `key i` to include all information
one wants when passing to the next step. -/

theorem Got.chain {δ : ℕ → Type} [∀ i, View (δ i)]
    (x : ∀ i, Ω → δ i) (n : ℕ)
    (init : s.Got t (x 0))
    (step : ∀ i < n, Reads (b.tier u) (x i) (x (i+1)))
    (size : n ≤ b.W 127 := by board_size) :
    s.Got (max t u + 2) (x n) := by
  have aux (m : ℕ) (hm : m ≤ n) : Reads (m * b.tier u) (x 0) (x m) := by
    induction m with
    | zero => simpa using Reads.id (x 0)
    | succ m ih =>
      rw [Nat.succ_mul]
      exact (ih (by omega)).trans (step m (by omega))
  exact (init.trans ((aux n le_rfl).mono (b.tier_mul size u))).up


theorem Got.pull [View α] {x : Ω → α} (hx : s.Got t x) (p : Θ → Ω) :
    (Source.of b (fun θ => s.key (p θ))).Got t (fun θ => x (p θ)) :=
  hx.reads.pull p

/-- Cost principle for pointwise operations. -/
theorem Got.each_step [Finite I] [View α] [View β]
    {x : Ω → I → α} {y : Ω → I → β}
    (hx : s.Got t x)
    {k : ℕ} (h : ∀ i : I, Reads k (fun ω => x ω i) (fun ω => y ω i))
    (cost : k ≤ b.W 127 := by board_size)
    (size : Nat.card I ≤ b.L := by board_size) : s.Got (t+1) y := by
  let := Fintype.ofFinite I
  refine hx.step ((Reads.pi_const (c := k) (fun i => ?_)).mono
    (b.tier_low (Board.card_as_nat size) cost))
  exact ((Reads.wired x (Wired.id.app i)).trans (h i)).mono (by simp)

/-- Recovery via other tests: if conditional conclusions and premises
of a test judgement close this Reads step, use it at the same tier. -/
theorem Got.via_tests [View α] {x : Ω → α}
    {P : Fake Ω → Prop} {V : Fake Ω → Ω → Prop}
    (h : Tests (b.tier t) P V)
    (sound : ∀ f, P f → ∀ ω, f.Sees s.key (s.key ω) → f.Sees x (x ω) ∧ V f ω) :
    s.Got t x :=
  h.weaken fun f hf => ⟨fun ω k => (sound f hf ω k).1, fun ω k => (sound f hf ω k).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source
