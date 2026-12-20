module

public import OAI.NumberTheory.EllipticRank.Inv.API.Distribute
public import OAI.NumberTheory.EllipticRank.Inv.Price.Fog

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Coupon
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {g : Grid} {C : Catalog.{0,0} g} {r : Roll} {ι : Type} [Fintype ι]
variable {W : Catalog g}

/-- Context including noise keys. -/
abbrev view (d : Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : Bundle W d.src) :=
  x.ctx.prod (ρ.ctx d.noise.ctx)

/-- Measured label. -/
@[implicit_reducible] def see (d : Coupon C r) (t : r.Ω)
    (u : d.src.Label × d.fog.Label) : (d.dst t).Label :=
  fun j => d.test t (u.1 j,u.2 j)

theorem saw_pi (d : ι → Coupon C r) (ρ : Rename C.Sym W.Sym)
    (x : ∀ i, Bundle W (d i).src) (t : r.Ω) :
    ((pi d).saw ρ (.pi x) t).Same (.pi fun i => (d i).saw ρ (x i) t) := by
  let c i := (d i).view ρ (x i)
  let f (i) : (c i).Ω → _ := (d i).see t
  let reind : ((pi d).view ρ (.pi x)).Reindex (.pi c) :=
    .trans (.prod (Bundle.piView x) (.trans
      ((Bundle.piView fun i => (d i).noise).map ρ) (.mapPi ..)))
      (.distribute ..)
  refine (Block.Same.tap reind 1 ((pi d).see t) (fun u i => f i (u i)) ?_).trans
    (Block.Same.tap_pi 1 c f)
  intro u v
  constructor
  · intro h
    exact funext fun i => funext fun j => congrFun (congrFun h j) i
  · intro h
    exact funext fun j => funext fun i => congrFun (congrFun h i) j

end OAI.NumberTheory.EllipticRank.Inv.Coupon

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
open Gems
variable {P : Palette} {E : P.Extra} {w : P.Wallet}
variable {ι : Type} [Fintype ι]

/-- Joint ask at most sum: use cold subadditivity roll-by-roll. -/
theorem ask_pi (hw : Sound E w) (d : ι → Coupon P.C P.roll)
    (x : ∀ i, Bundle P.W (d i).src) (h : w.Has (Bundle.pi x).slots) :
    (Coupon.pi d).ask P.supply w.q (.pi x) ≤
      ∑ i, (d i).ask P.supply w.q (x i) := by
  simp_rw [Coupon.ask_eq]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun t _ => ?_
  have same := Coupon.saw_pi d P.supply x t
  rw [same.cost (v := none) hw.invariant]
  exact hw.cold_pi _ ((h.fresh (Coupon.pi d).noise.slots).of_bag same.symm.bag)

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet.Sound
