module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock

/-!
# Paying for stock at outer-limit prices

There are two different limit procedures in the manuscript's proof rules.
Each kit is priced using its inner scale. A fixed good kit contains arbitrarily
many offers in stock, and can have arbitrarily many immediately available.
To that system we add an outer ultrapower (worlds). A basket is held (`Has`)
if stock addition has vanishing limiting cost.

Here is a convenient filter for arguments over a world. We allow ourselves
to eventually cash in any basket we have, i.e. actually add it to stock.
Then in a single component one has access to that basket at immediate
zero cost. One may do this for arbitrarily many line items in a proof,
using filter logic. To conclude a cost bound it suffices to have it
eventually after such purchases. The filter on purchased worlds is countably
closed (`cash`); for pointwise arguments `market` also includes the
component choice.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}

theorem Cost.of_gt (h : ∀ r, a < r → u.Cost v r) : u.Cost v a := by
  intro r hr
  obtain ⟨s,hs,h'⟩ := exists_between hr
  exact h s hs r h'

theorem Cost.trans_free (h : u.Cost v a) (h' : v.Free w) : u.Cost w a :=
  (h.trans h').mono (by simp)

theorem Free.trans_cost (h : u.Free v) (h' : v.Cost w a) : u.Cost w a :=
  (Cost.trans h h').mono (by simp)

theorem Afford.of_gt (h : ∀ r, a < r → w.Afford S r) : w.Afford S a := by
  intro r hr
  obtain ⟨s,hs,h'⟩ := exists_between hr
  exact h s hs r h'

theorem Afford.of_charge (h : ∀ᶠ n in D.U, Charge (D.c n) (D.bg n) (w.k n) (S n) a) :
    w.Afford S a :=
  fun _ hr => h.mono fun _ h => h.mono hr.le

theorem Has.countable {ι : Type*} [Countable ι] {S : ι → D.Basket} (h : ∀ i, w.Has (S i)) :
    ∃ R, w.Has R ∧ ∀ i, ∀ᶠ n in D.U, S i n ≤ R n := by
  classical
  obtain ⟨s,hs⟩ : ∃ s : ℕ → Finset ι, ∀ i, ∀ᶠ j in atTop, i ∈ s j := by
    cases isEmpty_or_nonempty ι
    · exact ⟨fun _ => ∅, fun i => isEmptyElim i⟩
    · obtain ⟨f,hf⟩ := exists_surjective_nat ι
      refine ⟨fun j => (Finset.range j).image f, ?_⟩
      rintro i
      obtain ⟨k,rfl⟩ := hf i
      exact (eventually_gt_atTop k).mono fun _ h =>
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)
  let A j := (s j).sup S
  have : ∀ᶠ g in D.diagonal, w.Has (splice g A) := by
    simpa only [diag_const] using diag_afford (u := fun _ => w) (S := A) (a := 0)
      (.of_forall fun _ => has_finset _ (fun i _ => h i))
  have le : ∀ᶠ g in D.diagonal, ∀ i, ∀ᶠ n in D.U, S i n ≤ splice g A n :=
    eventually_countable_forall.mpr fun i => eventually_slow <|
      (hs i).mono fun _ h => .of_forall fun n => Finset.le_sup (f := S) h n
  obtain ⟨_,ha,hb⟩ := (this.and le).exists
  exact ⟨_,ha,hb⟩

/-- Cash in any basket. -/
def cash (w : World D) : Filter (World D) :=
  Filter.ofCountableInter
    {B | ∃ S, w.Has S ∧ ∀ R, ∀ h : w.Has R,
      (∀ᶠ n in D.U, S n ≤ R n) → w.add R h.legal ∈ B}
    (by
      intro G hg h
      have := hg.to_subtype
      choose S hS hG using fun i : G => h i.property
      obtain ⟨T,hT,le⟩ := Has.countable hS
      refine ⟨T,hT,fun R hR hle B hb => hG ⟨B,hb⟩ R hR ?_⟩
      exact ((le _).and hle).mono fun _ h => h.1.trans h.2)
    (fun _ _ ⟨_,ha,hb⟩ h => ⟨_,ha,fun _ hR hle => h (hb _ hR hle)⟩)

instance : CountableInterFilter (cash w) := by unfold cash; infer_instance

theorem exists_cash {P : World D → Prop} (h : ∀ᶠ v in w.cash, P v) :
    ∃ S, ∃ h : w.Has S, P (w.add S h.legal) := by
  obtain ⟨S,hS,h⟩ := h
  exact ⟨S,hS,h S hS (.of_forall fun _ => le_rfl)⟩

instance : w.cash.NeBot := by
  constructor
  intro he
  have h : ∀ᶠ _ in w.cash, False := by simp [he]
  obtain ⟨_,_,h⟩ := exists_cash (P := fun _ => False) h
  exact h

theorem cash_free (w : World D) : ∀ᶠ v in w.cash, w.Free v :=
  ⟨_,has_bot,fun _ h _ => h.add⟩

theorem cash_le (w : World D) : ∀ᶠ v in w.cash, w ≤ v := w.cash_free.mono fun _ => Cost.le

theorem Afford.of_cash (h : ∀ᶠ v in w.cash, v.Afford S a) : w.Afford S a := by
  obtain ⟨_,hR,h⟩ := exists_cash h
  exact ((hR.trans h).subset le_sup_right).mono (by simp)

theorem Has.stock (h : w.Has S) :
    ∀ᶠ v in w.cash, ∀ᶠ n in D.U, S n ⊆ (v.k n).stock :=
  ⟨_,h,fun _ _ hle => hle.mono fun _ h _ ha => .inr (h ha)⟩

variable (D) in
/-- Observation at a component. -/
structure Visit where
  n : Ω
  k : Kit (D.c n).s p N (Ls n)

/-- Flatten: cash in any basket, then visit a sufficiently typical component. -/
def market (w : World D) : Filter (Visit D) :=
  w.cash.bind fun v => D.U.toFilter.map (fun n => ⟨n,v.k n⟩)

theorem market_iff {P : Visit D → Prop} :
    (∀ᶠ i in w.market, P i) ↔ ∀ᶠ v in w.cash, ∀ᶠ n in D.U, P ⟨n,v.k n⟩ :=
  Iff.rfl

theorem visit (w : World D) {p : Ω → Prop} (h : ∀ᶠ n in D.U, p n) :
    ∀ᶠ i in w.market, p i.n :=
  market_iff.mpr (.of_forall fun _ => h)

theorem market_good (w : World D) : ∀ᶠ i in w.market, i.k.Good :=
  market_iff.mpr (.of_forall good)

theorem market_sub (w : World D) : ∀ᶠ i in w.market, (w.k i.n).Sub i.k :=
  market_iff.mpr w.cash_le

theorem Afford.of_market
    (h : ∀ᶠ i in w.market, Charge (D.c i.n) (D.bg i.n) i.k (S i.n) a) :
    w.Afford S a :=
  .of_cash ((market_iff.mp h).mono fun _ => Afford.of_charge)

theorem Has.market_stock (h : w.Has S) : ∀ᶠ i in w.market, S i.n ⊆ i.k.stock := h.stock

theorem Has.market (h : w.Has S) :
    ∀ᶠ i in w.market, Charge (D.c i.n) (D.bg i.n) i.k (S i.n) 0 := by
  filter_upwards [w.market_good,h.market_stock] with _ hg hs
  exact .of_stock hg hs

theorem Has.market_step (h : w.Has (D.step x Z b q)) :
    ∀ᶠ i in w.market, Available (D.c i.n) (D.bg i.n) i.k
      (.step (D.c i.n).frame x (Z i.n) b q) :=
  h.market

theorem Has.market_full (h : w.Has (D.full x Z b)) :
    ∀ᶠ i in w.market, Supply (D.c i.n) (D.bg i.n) i.k x (Z i.n) b :=
  h.market

theorem has_step
    (h : ∀ᶠ i in w.market, Available (D.c i.n) (D.bg i.n) i.k
      (.step (D.c i.n).frame x (Z i.n) b q)) :
    w.Has (D.step x Z b q) :=
  Afford.of_market h

theorem has_full
    (h : ∀ᶠ i in w.market, Supply (D.c i.n) (D.bg i.n) i.k x (Z i.n) b) :
    w.Has (D.full x Z b) :=
  Afford.of_market h

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
