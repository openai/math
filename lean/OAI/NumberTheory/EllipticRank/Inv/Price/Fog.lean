module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Exchange
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

/-- Pay to substitute even in the presence of another context. -/
theorem Sound.fog (hw : Sound E w) {α : Shape P.g} (x y : Bundle P.W α)
    (d : Ctx P.W.Sym)
    (h : w.Has ((x.slots.prod y.slots).prod d.toSlotList))
    {X : Type} (f : α.Label × d.Ω → X)
    (recall : ∀ (u v : α.Label × d.Ω) a b,
      f (a,u.2) = f (b,v.2) → u.1 - a = v.1 - b → f u = f v) :
    w.q.ent (x.ctx.prod d) f ≤ w.q.ent (y.ctx.prod d) f +
      (w.q.diff x y - wr y + we y) := by
  have h' : w.Has ((x.slots.prod d.toSlotList).prod y.slots) :=
    h.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  have h'' : w.Has ((y.slots.prod d.toSlotList).prod x.slots) :=
    h.of_bag (by simp only [SlotList.bag_prod]; ac_rfl)
  let c := (x.ctx.prod d).prod y.ctx
  let z (u : c.Ω) := f (u.2,u.1.2)
  let g (u : c.Ω) := Bundle.Delta α (u.1.1,u.2)
  have inj (u v : (α.Label × d.Ω) × α.Label) (e : g u = g v) (l : u.1 = v.1) :
      u.2 = v.2 := by
    change u.1.1 - u.2 = v.1.1 - v.2 at e
    rw [l] at e; exact sub_right_injective e

  let r : c.Reindex (x.ctx.prod (y.ctx.prod d)) :=
    (Ctx.Reindex.assoc ..).trans (.prod (.refl _) (.swap d y.ctx))
  have hz : w.q.cost none (c.tap 1 z) = w.q.ent (y.ctx.prod d) f :=
    (Block.Same.tap r 1 z (f ∘ Prod.snd) (fun _ _ => Iff.rfl) |>.trans
      (Block.Same.tap_snd x.ctx (d := y.ctx.prod d) 1 f)).cost (v := none) hw.invariant |>.trans
      (hw.zero_left none (.tap (y.ctx.prod d) 1 f) (c := x.ctx) h''.swap)
  let r' : c.Reindex ((x.ctx.prod y.ctx).prod d) :=
    r.trans (Ctx.Reindex.assoc ..).symm
  have hg : w.q.ent c g = w.q.diff x y :=
    (Block.Same.tap r' 1 g (Bundle.Delta α ∘ Prod.fst) (fun _ _ => Iff.rfl) |>.trans
      (Block.Same.tap_fst (c := x.ctx.prod y.ctx) 1 (Bundle.Delta α) d)).cost
      (v := none) hw.invariant |>.trans (hw.noop _ _ _ h) |>.trans (hw.ent_diff _ _)
  have t := hw.exchange (c := x.ctx.prod d) y h' none f z g
    (fun u v => recall u.1 v.1 u.2 v.2) inj 1 zero_le_one
  rw [hz,hg,one_mul] at t
  exact t

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Inv.Coupon
open Gems OAI.NumberTheory.RankCircuits.Flow
open scoped BigOperators

variable {g : Grid} {C : Catalog.{0,0} g} {r : Roll}
variable {W : Catalog g}

/-- Coupon read block at one roll. -/
@[implicit_reducible] def saw (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : Bundle W d.src) (t : r.Ω) : Block W.Sym Clock.dry :=
  (x.ctx.prod (ρ.ctx d.noise.ctx)).tap 1 (fun u j => d.test t (u.1 j, u.2 j))

@[slot_simp] theorem slots_saw (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : Bundle W d.src) (t : r.Ω) :
    (d.saw ρ x t).slots = x.slots.prod (d.noise.slots.map ρ.slot) := rfl

theorem ask_eq {K : Clock} (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (p : Db W.Sym K) (x : Bundle W d.src) :
    d.ask ρ p x = 𝔼 t, p.cost none (d.saw ρ x t) :=
  rfl

end OAI.NumberTheory.EllipticRank.Inv.Coupon

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

/-- Substitution for coupon ask, via linearity of measurement then averaging. -/
theorem ask (hw : Sound E w) (d : Coupon P.C P.roll) (x y : Bundle P.W d.src)
    (h : w.Has (x.slots.prod y.slots)) :
    d.ask P.supply w.q x ≤ d.ask P.supply w.q y + (w.q.diff x y - wr y + we y) := by
  unfold Coupon.ask
  rw [← Finset.expect_const (s := (Finset.univ : Finset P.roll.Ω)) Finset.univ_nonempty
    (w.q.diff x y - wr y + we y), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun t _ =>
    hw.fog x y _ (h.fresh d.noise.slots) _ ?_
  let f (u : d.src.Label × d.fog.Label) (j) := d.test t (u.1 j, u.2 j)

  have sub (u v) : f (u-v) = f u - f v :=
    funext fun j => map_sub (d.test t) (u.1 j,u.2 j) (v.1 j,v.2 j)
  change ∀ (u v : d.src.Label × d.fog.Label) a b,
    f (a,u.2) = f (b,v.2) → u.1 - a = v.1 - b → f u = f v
  intro u v a b h1 h2
  have e : u - (a,u.2) = v - (b,v.2) :=
    Prod.ext h2 (by simp)
  have h := congrArg f e
  rw [sub,sub,h1] at h
  exact sub_left_injective h

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
