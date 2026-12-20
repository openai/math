module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Blank
public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w) {α : Shape P.g}

include hw

theorem tap_const (c : Ctx P.W.Sym) (h : w.Has c.toSlotList) (v)
    {X : Type} (a : ℝ) (f : c.Ω → X) (hf : ∀ u v, f u = f v) :
    w.q.cost v (c.tap a f) = 0 :=
  ((Block.Same.tap_noop a f hf).cost hw.invariant).trans ((hw.core _ h).zero _)

theorem ent_diff (x y : Bundle P.W α) :
    w.q.ent (x.ctx.prod y.ctx) (Bundle.Delta α) = w.q.diff x y :=
  Block.Same.cost (v := none) (Bundle.diff_tap x y).symm hw.invariant

/-- Wallet version of `dpi`. Bound read price by another in same mode plus a premium.
Per unit depth: joint-context entropy of g, less rate-minus-error on second context. -/
theorem exchange {c : Ctx P.W.Sym} (y : Bundle P.W α)
    (avail : w.Has (c.toSlotList.prod y.slots)) (v) {X Y Z : Type}
    (z : c.Ω → Z) (f : (c.prod y.ctx).Ω → X) (g : (c.prod y.ctx).Ω → Y)
    (recall : ∀ u v, f u = f v → g u = g v → z u.1 = z v.1)
    (inj : ∀ u v, g u = g v → u.1 = v.1 → u.2 = v.2)
    (a : ℝ) (ha : 0 ≤ a) :
    w.q.cost v (c.tap a z) ≤ w.q.cost v ((c.prod y.ctx).tap a f) +
      a * (w.q.ent (c.prod y.ctx) g - wr y + we y) := by
  have j := hw.core (c.prod y.ctx) avail

  have h := j.dpi v z f g recall inj a ha
  rw [hw.zero_right v _ (d := y.ctx) avail, hw.zero_left _ _ (c := c) avail, j.fare_tap a ha] at h
  have r : w.q.fare none (.step y.ctx (-a)) ≤ -a * wr y + a * we y := by
    have t := hw.step_upper y.ctx avail.right (-a)
    rw [abs_neg,abs_of_nonneg ha] at t
    exact t
  change w.q.fare v (.tap c a z) ≤ w.q.fare v (.tap (c.prod y.ctx) a f) + _
  cash only [h,r]

/-- Substitute y for x; contaminate by difference of labels. -/
theorem contaminate (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) (v)
    {X : Type} (f : α.Label → X)
    (add : ∀ x₁ x₂ y₁ y₂ : α.Label, f y₁ = f y₂ → x₁-y₁ = x₂-y₂ → f x₁ = f x₂)
    (a : ℝ) (ha : 0 ≤ a) :
    w.q.cost v (x.read a f) ≤ w.q.cost v (y.read a f) +
      a * (w.q.diff x y - wr y + we y) := by
  have inj (u v : α.Label × α.Label)
      (e : Bundle.Delta α u = Bundle.Delta α v) (l : u.1 = v.1) : u.2 = v.2 := by
    unfold Bundle.Delta at e
    rw [l] at e
    exact sub_right_injective e
  have t := hw.exchange (c := x.ctx) y h v f (f ∘ Prod.snd) (Bundle.Delta α)
    (fun _ _ => add _ _ _ _) inj a ha
  rw [hw.ent_diff, (Block.Same.tap_snd x.ctx (d := y.ctx) a f).cost hw.invariant] at t

  exact t.trans_eq (congrArg (· + _)
    (hw.zero_left v (.tap y.ctx a f) (c := x.ctx) h))

/-- Thus difference entropy covers even the second rate (less error). -/
theorem diff_lower (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    wr y - we y ≤ w.q.diff x y := by
  let f : α.Label → Unit := fun _ => ()
  have t := hw.contaminate x y h none f (fun _ _ _ _ _ _ => rfl) 1 zero_le_one
  have e : w.q.cost none (x.read 1 f) = 0 :=
    hw.tap_const x.ctx h.left _ 1 f (fun _ _ => rfl)
  have e' : w.q.cost none (y.read 1 f) = 0 :=
    hw.tap_const y.ctx h.right _ 1 f (fun _ _ => rfl)
  cash only [t,e,e']

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
