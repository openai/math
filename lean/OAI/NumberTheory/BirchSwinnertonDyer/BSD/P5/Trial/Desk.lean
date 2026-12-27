module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable

/-!
# Price accounting

At a fixed size `v`, charge a unit of work per primitive. The unit at
precision `t` allows log radius `cash t`, at least `v`. Along a branch
work adds; parallel work is charged at max + 1.

An outer bridge involves a possibly large sum, but each branch of
the computation encounters this at most once. We track this by a
one-off increase of the loss tolerance, or move to the `broad` desk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C]

namespace Kit.Laws
variable {K : Kit C} {x y : K.Axis} {X Y : C} {f : X ⟶ Y}

theorem supp_nsmul (h : K.Laws) (hf : K.Supp x y f) (n : ℕ) :
    K.Supp x y (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact h.supp_zero ..
  | succ n ih => rw [succ_nsmul]; exact h.supp_add ih hf

theorem supp_sum (h : K.Laws) {ι : Type*} (F : ι → (X ⟶ Y)) (hF : ∀ i, K.Supp x y (F i))
    (s : Finset ι) : K.Supp x y (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.supp_zero ..
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact h.supp_add (hF i) ih

end Kit.Laws

/-- Pointwise data for tracking work. The pair of axes and the test
are also recorded here. -/
structure Desk (K : Kit C) where
  laws : K.Laws
  x : K.Axis
  y : K.Axis
  pair : K.Pair x y
  N : K.Test
  v : ℝ
  large : 1 ≤ v
  cash : ℝ → ℝ
  cash_ge (t) : v ≤ cash t
  overhead : ℝ
  nonneg : 0 ≤ overhead

namespace Desk
variable {K : Kit C} (D : Desk K)

theorem cash_nonneg (t) : 0 ≤ D.cash t :=
  zero_le_one.trans (D.large.trans (D.cash_ge t))

/-- Raise the overhead. -/
def broad : Desk K :=
  { D with overhead := D.overhead + D.v, nonneg :=
      add_nonneg D.nonneg (zero_le_one.trans D.large) }

/-- Swap the two axes. -/
def swap : Desk K :=
  { D with x := D.y, y := D.x, pair := D.laws.pair_symm D.pair }

variable [Price C] {X Y Z : C}

/-- The arrow takes at most `w` units of work. -/
structure Ticket (f : X ⟶ Y) (w : ℝ) : Prop where
  one_le : 1 ≤ w
  supp : K.Supp D.x D.y f
  cost (t : ℝ) : price f (w * D.cash t) (exp (w + D.overhead - t))

namespace Ticket
variable {D} {f g : X ⟶ Y} {w w' : ℝ}

omit [Price C] in
private theorem exp_add_le {a b c : ℝ} (h : a + 1 ≤ c) (h' : b + 1 ≤ c) :
    exp a + exp b ≤ exp c := by
  have half {a : ℝ} (h : a + 1 ≤ c) : exp a ≤ exp c / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans _ (exp_le_exp.mpr h)
    rw [exp_add]
    gcongr
    linarith [add_one_le_exp 1]
  linarith [half h, half h']

theorem mono (hf : D.Ticket f w) (h : w ≤ w') : D.Ticket f w' where
  one_le := hf.one_le.trans h
  supp := hf.supp
  cost t := price_mono (hf.cost t) (mul_le_mul_of_nonneg_right h (D.cash_nonneg _)) (by gcongr)

theorem broad (hf : D.Ticket f w) : D.broad.Ticket f w where
  one_le := hf.one_le
  supp := hf.supp
  cost t := price_mono (hf.cost t) le_rfl (exp_le_exp.mpr (by
    change _ ≤ w + (D.overhead + D.v) - t
    linarith [D.large]))

theorem unswap (hf : D.swap.Ticket f w) : D.Ticket f w where
  one_le := hf.one_le
  supp := D.laws.supp_symm hf.supp
  cost := hf.cost

theorem of_price (hs : K.Supp D.x D.y f) (h : ∀ t, price f (D.cash t) (exp (-t))) :
    D.Ticket f 1 where
  one_le := le_rfl
  supp := hs
  cost t := price_mono (h t) (one_mul _).ge (exp_le_exp.mpr (by linarith [D.nonneg]))

theorem zero : D.Ticket (0 : X ⟶ Y) 1 where
  one_le := le_rfl
  supp := D.laws.supp_zero ..
  cost _ := price_mono (price_zero _) le_rfl (exp_pos _).le

theorem neg (hf : D.Ticket f w) : D.Ticket (-f) w where
  one_le := hf.one_le
  supp := D.laws.supp_neg hf.supp
  cost t := price_neg (hf.cost t)

theorem comp (hf : D.Ticket f w) {g : Y ⟶ Z} (hg : D.Ticket g w') :
    D.Ticket (f ≫ g) (w + w') where
  one_le := by linarith [hf.one_le, hg.one_le]
  supp := D.laws.supp_comp hf.supp hg.supp
  cost t := price_mono (price_comp (hf.cost t) (hg.cost t)) (add_mul ..).ge
    (exp_add_le (by linarith [hg.one_le]) (by linarith [hf.one_le]))

theorem add (hf : D.Ticket f w) (hg : D.Ticket g w') :
    D.Ticket (f + g) (max w w' + 1) := by
  let m := max w w'
  replace hf : D.Ticket f m := hf.mono (le_max_left ..)
  replace hg : D.Ticket g m := hg.mono (le_max_right ..)
  change D.Ticket _ (m + 1)
  refine ⟨by linarith [hf.one_le], D.laws.supp_add hf.supp hg.supp, fun t => ?_⟩
  refine price_mono (price_add (hf.cost t) (hg.cost t) ?_) le_rfl ?_
  · have h : m * D.cash t + 1 ≤ (m + 1) * D.cash t := by
      rw [add_mul, one_mul]
      gcongr
      exact D.large.trans (D.cash_ge _)
    exact exp_add_le h h
  · exact exp_add_le (by linarith) (by linarith)

theorem sub (hf : D.Ticket f w) (hg : D.Ticket g w') :
    D.Ticket (f - g) (max w w' + 1) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem nsmul (hf : D.Ticket f w) {b : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hn : (n : ℝ) ≤ exp (b * D.v)) :
    D.Ticket (n • f) (w + b) where
  one_le := by linarith [hf.one_le]
  supp := D.laws.supp_nsmul hf.supp n
  cost t := by
    have : price (n • 𝟙 Y) (b * D.cash t) 0 := by
      simpa using price_sum (F := fun _ => 𝟙 Y) (S := Finset.range n)
        (t := b * D.cash t) (s := fun _ => 0) (b := fun _ => 0)
        (fun _ _ => price_id _) (by
          simpa using hn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (D.cash_ge _) hb)))
    rw [show n • f = f ≫ (n • 𝟙 Y) by rw [Preadditive.comp_nsmul, Category.comp_id], add_mul]
    exact price_mono (price_comp (hf.cost t) this) le_rfl
      (by rw [add_zero]; exact exp_le_exp.mpr (by linarith))

/-- A large parallel sum (passes to broad desk). -/
theorem sum {ι : Type*} [Fintype ι] {F : ι → (X ⟶ Y)}
    (hw : 0 ≤ w) (hF : ∀ i, D.Ticket (F i) w) (hc : Fintype.card ι ≤ exp D.v) :
    D.broad.Ticket (∑ i, F i) (w + 1) where
  one_le := le_add_of_nonneg_left hw
  supp := D.laws.supp_sum F (fun i => (hF i).supp) Finset.univ
  cost t := by
    change price _ (_ * D.cash t) (exp (w + 1 + (D.overhead + D.v) - t))
    refine price_mono (price_sum (s := fun _ => w * D.cash t)
      (b := fun _ => exp (w + D.overhead - t)) (fun i _ => (hF i).cost t) ?_) le_rfl ?_
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [D.cash_ge t])
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)

/-- Final cost, shifting the precision to leave room for all losses. -/
theorem export_bound (hf : D.Ticket f w) {a t : ℝ} (ha : w + D.overhead ≤ a) :
    price f (w * D.cash (t + a)) (exp (-t)) :=
  price_mono (hf.cost (t + a)) le_rfl (exp_le_exp.mpr (by linarith))

end Ticket
end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
