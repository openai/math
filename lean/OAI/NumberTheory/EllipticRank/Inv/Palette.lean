module

public import OAI.NumberTheory.EllipticRank.Inv.Bundle
public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv
open Gems
open scoped BigOperators

/-- Finite random seed (with fair bit for padding). -/
structure Roll where
  Ω : Type
  [fintype : Fintype Ω]
  [nonempty : Nonempty Ω]
  bit : Ω → Bool
  fair (f : Bool → ℝ) : 2 * (𝔼 t, f (bit t)) = f false + f true

attribute [instance] Roll.fintype Roll.nonempty

variable {g : Grid}

/-- A cash coupon. Its applications/tests always use fresh instances of the noise keys.
The same random choice is used in joint coupons. -/
structure Coupon (C : Catalog.{0,0} g) (r : Roll) where
  src : Shape g
  fog : Shape g
  noise : Bundle C fog
  dst : r.Ω → Shape g
  test : (t : r.Ω) → (src.prod fog).Hom (dst t)
  S : ℝ

namespace Coupon

variable {C : Catalog.{0,0} g} {r : Roll}

abbrev pi {ι : Type} [Fintype ι] (d : ι → Coupon C r) : Coupon C r where
  src := .pi fun i => (d i).src
  fog := .pi fun i => (d i).fog
  noise := .pi fun i => (d i).noise
  dst t := .pi fun i => (d i).dst t
  test t := {
    toFun x i := (d i).test t (x.1 i, x.2 i)
    map_add' x y := funext fun i => map_add ((d i).test t) (x.1 i, x.2 i) (y.1 i, y.2 i)
    map_smul' a x := funext fun i => map_smul ((d i).test t) a (x.1 i, x.2 i) }
  S := ∑ i, (d i).S

/-- Padding for unused cargo: read it half the time (designed for nominal cash value zero). -/
abbrev pad (C : Catalog.{0,0} g) (r : Roll) (α : Shape g) : Coupon C r where
  src := α
  fog := .empty g
  noise := .nil C
  dst _ := α
  test t := if r.bit t then LinearMap.fst _ _ _ else 0
  S := 0

/-- Roll-averaged entropy of coupon measurement. Input bundle from the target catalog;
noise keys mapped there by renaming. -/
def ask {K : Clock} {W : Catalog g} (d : Coupon C r)
    (ρ : Rename C.Sym W.Sym) (p : Db W.Sym K) (x : Bundle W d.src) : ℝ :=
  𝔼 t, p.ent (x.ctx.prod (ρ.ctx d.noise.ctx)) (fun u j => d.test t (u.1 j, u.2 j))

end Coupon

/-- Palette of primitives and coupons, with scale bound constraints.
Includes primitive rates and costs and enough free keys of rate zero.
`accept` specifies the coupons the bank needs to honor. -/
structure Palette where
  g : Grid
  C : Catalog.{0,0} g
  K : Clock
  s : Scale
  rate : C.Slot → ℝ
  cost : C.Slot → ℝ
  roll : Roll
  accept : Coupon C roll → Prop
  pads (α : Shape g) (h : α.vol ≤ s.M) : accept (.pad C roll α)

  wt_nn (v) : 0 ≤ K.wt v
  wt_le : ∑ v, K.wt v ≤ s.l

  vol_le (k) : (C.shape k).vol ≤ s.M
  rate_nn (a) : 0 ≤ rate a
  rate_le (a) : rate a ≤ (s.M : ℝ) ^ 4
  cost_nn (a) : 0 ≤ cost a
  cost_le (a) : cost a ≤ (s.M : ℝ) ^ 4

  zero (α : Shape g) (h : α.vol ≤ s.M) : ∃ k : C.Key,
    Nonempty ((C.shape k).Iso α) ∧ rate (.key k) = 0 ∧ cost (.key k) = 0

  src_le {d} (h : accept d) : d.src.vol ≤ s.M
  noise_le {d} (h : accept d) : d.noise.l.size ≤ s.M
  S_le {d} (h : accept d) : |d.S| ≤ (s.M : ℝ) ^ 5

end OAI.NumberTheory.EllipticRank.Inv
