module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Gain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Lower

/-!
Lower fee certificate over a cloth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter
open _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable {J : Type} [Finite L] [∀ n, Finite (Ls n)] [Fintype J]
variable {D : Stage p N κ} {w v : World D} {f : Loom J}

open Literal

namespace Cloth

variable (C : Cloth w f)

/-- Lower bound on excess price over the independent strip fee. -/
def Floor (S : D.Basket) (r : ℝ) : Prop :=
  ∀ r' : ℝ, r' < r → ∀ᶠ n in D.U,
    Lower (D.c n) (D.bg n) (w.k n) (((C.over 0).k n).add (S n)) (C.fee n + r')

variable {C} {S S' : D.Basket} {b r : ℝ} {d : J → ℝ}

lemma Floor.limit (h : ∀ r' < r, ∃ t > r', C.Floor S t) : C.Floor S r := by
  intro r' hr'
  obtain ⟨t,ht,h⟩ := h r' hr'
  exact h r' ht

variable [Nontrivial N] [Process] [Helpers] [StripAPI] [GateAPI]

lemma Floor.free (h : C.Floor S r) (hi : (C.over 0).Afford S r) :
    w.Free ((C.over 0).add S hi.legal) := by
  intro ε hε
  filter_upwards [C.bounded 0,hi (r + ε/2) (by linarith),h (r - ε/2) (by linarith)]
    with n base cost lower
  exact (lower.bounded (base.trans cost.bounded)).spend (by linarith)

lemma floor [Pad.Law]
    (hs : (C.over 0).Legal S)
    (hs' : (C.over b).Legal S')
    (htax : ∀ᶠ n in D.U, (C.pad n).Taxes (D.c n) b (S n) (S' n))
    (h : ((C.over b).add S' hs').Afford (C.center d) r) :
    C.Floor S ((∑ j, (d j - (f.d j + b)) * f.mass j) - r) := by
  intro y hy
  have hy' := lt_sub_iff_add_lt.mp hy
  obtain ⟨x,hx,hr'⟩ := exists_between hy'
  let r' := x - y
  have hr : r < r' := by unfold r'; linarith
  filter_upwards [hs,hs',htax,h _ hr,w.good,C.pad_good,C.pad_fresh,C.upgrade_good b d,
    (C.tendsto_price b d).eventually_const_le hr']
    with n ls ls' tax cost hk hp hf hu he
  rw [over_k_zero] at ls ⊢
  refine Pad.lower_tax hp hk hf ls ls' tax ?_
  have he' : C.fee n + y ≤ C.price b d n - r' := by linarith
  refine Lower.mono (Lower.deduct ?_ cost ((Pad.sub_over ..).trans Kit.sub_add)) he'
  refine Lower.stock (hu.bounded _ _ hk hf).lower rfl ?_
  exact Set.union_subset (fun _ h => .inl (.inl (.inl h))) (fun _ h => .inr h)

end Cloth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
