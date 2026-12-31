module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldConvex

/-!
Raw bits: to hold is equivalent to reading at any finite intercept.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace Raw

@[simp] theorem bit_empty : (bit κ ∅ : Raw p Ls) = 0 := funext fun _ => Vertical.bit_empty p

@[simp] theorem bit_univ : (bit κ Set.univ : Raw p Ls) = 1 := funext fun _ => Vertical.bit_univ p

theorem bit_compl (e : Set L) : (bit κ (eᶜ) : Raw p Ls) = 1 - bit κ e :=
  funext fun _ => Vertical.bit_compl p _

theorem bit_inter (e f : Set L) : (bit κ (e ∩ f) : Raw p Ls) = bit κ e * bit κ f :=
  funext fun _ => Vertical.bit_inter p _ _

theorem bit_mul_self (e : Set L) : (bit κ e : Raw p Ls) * bit κ e = bit κ e := by
  rw [← bit_inter,Set.inter_self]

@[simp] theorem rename_bit (r : Perms Ω) (e : Set L) : rename r (bit κ e : Raw p Ls) = bit κ e :=
  funext fun _ => funext fun _ => Vertical.rename_bit p _ _ _

@[simp] theorem pull_bit {Ls' : Ω → Type} (g : ∀ n, Ls' n → Ls n) (e : Set L) :
    pull g (bit κ e : Raw p Ls) = bit (fun n => κ n ∘ g n) e :=
  rfl

end Raw

namespace World

open scoped NNRat
variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {a b d t : ℝ} {S R : D.Basket}
variable {x : Book N} {Y Z : Raw p Ls} {q : ℚ≥0}
variable {e f : Set L}

theorem Holds.market_stock (h : w.Holds x e) :
    ∀ᶠ i in w.market, Offer.record x (κ i.n ⁻¹' e) ∈ i.k.stock :=
  h.has.market_stock.mono fun _ h => h rfl

theorem holds_of_stock (h : ∀ᶠ n in D.U, Offer.record x (κ n ⁻¹' e) ∈ (w.k n).stock) :
    w.Holds x e :=
  Afford.of_stock (h.mono fun _ h => Set.singleton_subset_iff.mpr h)

variable [Process] [Helpers]

theorem Holds.has_full (h : w.Holds x e) : w.Has (D.full x (Raw.bit κ e) 0) :=
  World.has_full (h.has.market.mono fun _ h => supply_bit.mpr h)

theorem Holds.full (h : w.Holds x e) : w.Full x (Raw.bit κ e) 0 := h.has_full.full

theorem Holds.read (h : w.Holds x e) : w.Read x (Raw.bit κ e) 0 := h.full.read

theorem Read.holds (h : w.Read x (Raw.bit κ e) b) : w.Holds x e := by
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, d < b ∧ d < 0 := by
    obtain ⟨_,h⟩ := exists_lt (min b 0)
    exact ⟨_,lt_min_iff.mp h⟩
  refine Afford.of_gt fun r hr => ?_
  obtain ⟨q,hq,hqr⟩ := small_step (-d) hr
  apply Afford.of_market
  filter_upwards [(h d hd q).market_step] with _ h
  exact (Charge.recover_bit hq hd'.le h).mono (by simpa using hqr.le)

theorem live_bit (h : ∀ᶠ n in D.U, Offer.record (0,t) (κ n ⁻¹' e) ∈ (w.k n).stock) :
    w.Live t (Raw.bit κ e) :=
  (holds_of_stock h).full.live (h.mono fun _ => Kit.live_bit)

theorem Holds.cash_live (h : w.Holds (0,t) e) :
    ∀ᶠ v in w.cash, v.Live t (Raw.bit κ e) :=
  (market_iff.mp h.market_stock).mono fun _ => live_bit

theorem Holds.realize (h : w.Holds (0,t) e) :
    ∃ v, w.Free v ∧ v.Live t (Raw.bit κ e) :=
  (w.cash_free.and h.cash_live).exists

theorem holds_empty : w.Holds x ∅ := by
  apply Read.holds (b := 0)
  rw [Raw.bit_empty]
  exact read_zero

theorem holds_univ : w.Holds x Set.univ := by
  apply Read.holds (b := 0)
  rw [Raw.bit_univ]
  exact read_one

theorem Holds.of_control (h : ∀ᶠ i in w.market, i.k.Control x (bitOf (κ i.n ⁻¹' e))) :
    w.Holds x e := by
  apply Afford.of_market
  filter_upwards [w.market_good,h] with _ hg h
  exact Available.of_control hg h

theorem Holds.compl (h : w.Holds x e) : w.Holds x eᶜ := by
  apply Holds.of_control
  filter_upwards [h.market_stock] with _ h _ _ hr
  exact bitOf_eq.mpr (not_congr (hr _ h))

theorem Holds.inter (h : w.Holds x e) (h' : w.Holds x f) : w.Holds x (e ∩ f) := by
  apply Read.holds (b := 0+0)
  rw [Raw.bit_inter]
  exact h.read.mul h'.read

theorem convex_holds (w : World D) (A : Apt N) (e : Set L) : Convex ℝ {v | w.Holds (A.site v) e} := by
  intro v hv u hu s r hs hr hsr
  obtain rfl : s = 1-r := by linarith
  exact ((Holds.read hv).interpolate (Holds.read hu) ⟨hr,by linarith⟩).holds

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
