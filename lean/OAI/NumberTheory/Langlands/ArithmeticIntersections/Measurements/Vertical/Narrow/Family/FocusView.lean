module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Unit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Base
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Offer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Bits

/-!
Further restrict policy to seeing a single label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

/-- Focus the family on a single label. The price systems and scale
data are unchanged; only the robustness tests are restricted. -/
abbrev spot (A : Family p N κ) (l : L) : Family p N κ := { A with
  policy n i := {
    allows := fun g bg H T => (A.policy n i).allows g bg H T ∧ ∀ k, κ n (g k) = l
    closed := fun hg hl hs hj ha h => ⟨(A.policy n i).closed hg hl hs hj ha h.1, h.2⟩
  }
}

namespace World

variable {A : Family p N κ} {u v w : A.World}
variable {b : ℝ}

abbrev zoom (w : A.World) (l : L) : (A.spot l).World :=
  ⟨w.k, w.good, w.safe⟩

lemma Cost.zoom (h : u.Cost v b) (l) : (u.zoom l).Cost (v.zoom l) b := by
  intro z hz
  filter_upwards [h z hz] with n h
  obtain ⟨a, h⟩ := h
  refine ⟨a, fun i => ?_⟩
  obtain ⟨s, t, k, l, r⟩ := h i
  exact ⟨s, t, k, l, fun g => r ⟨g.pins, g.allows.1, g.good, g.legal, g.sub⟩⟩

lemma Pointed.active {l} (pnt : w.Pointed l) : (w.zoom l).Active := by
  filter_upwards [pnt] with n h
  obtain ⟨i, d, hd, lo, hi, g⟩ := h
  exact ⟨i, d, ⟨hd.pins, ⟨hd.allows, g⟩, hd.good, hd.legal, hd.sub⟩, lo, hi⟩

variable {x : Book N}

private lemma buy_congr {c : LocalScene p N} {K : Kit c.s p N M}
    {B : Set Var} {P : Policy c M} {X Y : Signal p M} {x a b q}
    (h : Buy P B K {Offer.step c.frame x X a q} b)
    (hy : K.Open Y)
    (g : ∀ d : Desk c M, d.Tests P B K → ∀ k, Y (d.g k) = X (d.g k)) :
    Buy P B K {Offer.step c.frame x Y a q} b := by
  have hw := Band.source h
  refine Buy.of_bound hw (hw.add hy.legal_step) (.add (.step _ hy _ _)) fun d hd => ?_
  refine le_trans (le_of_eq ?_) (h.bound hd)
  change (total c d.bg _ d.T).price = (total c d.bg _ d.T).price
  simp only [Desk.image, Kit.rename_add, Kit.pull_add, Set.image_singleton, Offer.rename_step,
    Offer.pull_step]
  rw [show (fun l => MvPolynomial.rename d.e (Y l)) ∘ d.g =
        (fun l => MvPolynomial.rename d.e (X l)) ∘ d.g
      from funext fun k => congrArg (MvPolynomial.rename d.e) (g d hd k)]

/-- Readings of two signals agree if they match on all tested labels. -/
lemma Read.congr {X Y : Raw p Ls} (h : w.Read x X b) (hy : w.Open Y)
    (g : ∀ᶠ n in A.U, ∀ i, ∀ d : Desk (A.scene n i) (Ls n),
      d.Tests (A.policy n i) (A.pins n) (w.k n) → ∀ k, Y n (d.g k) = X n (d.g k)) :
    w.Read x Y b := by
  intro a ha q z hz
  filter_upwards [h a ha q z hz, hy, g] with n h hy g i
  exact buy_congr (h i) hy (g i)

variable [Engine] [Nontrivial N]
attribute [local instance] baseLaw

lemma open_one : w.Open 1 :=
  Live.isOpen (t := 0) (Assembly.Data.live_one (d := A.data))

/-- Under the narrowed policy, can buy readings at every height
for bits vanishing at l (the zero signal prices apply). -/
lemma read_spot {l} (u : (A.spot l).World) {e : Set L} (he : l ∉ e)
    (x : Book N) (b) : u.Read x (Raw.bit κ e) b := by
  refine Read.congr (Assembly.Data.read_zero (d := (A.spot l).data))
    open_bit (.of_forall fun n i d hd k => ?_)
  have h : κ n (d.g k) = l := hd.allows.2 k
  simp [Raw.bit, Vertical.bit, h, he]
  rfl

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
