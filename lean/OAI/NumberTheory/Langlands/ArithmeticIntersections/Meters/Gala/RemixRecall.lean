module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Valid.Oak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixListen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Balcony

/-!
# Recall in every basis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Node Selection _root_.NumberField

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun] [VerticalSystem]

namespace Gala
variable {E : Finset Nat.Primes} {g : Gala B E}
variable {T : PlaceTower} {s : Story.Schedule} {a : Archive B}

open BX Ordinary
open scoped Troupe NNReal

variable [Troupe] {u : Basis} (hg : g.Valid s T a)
    (full : g.FullHouse) (h : g.d.U = u.U)
variable {K : Type} [Fintype K]

include hg full

theorem remix_recall (o : Frame u) (t) (p : E) (i : (agenda o T s E).shots.Name)
    (b : Module.Basis K ℤ (𝓞 i.val.F)) (soft) (r : ℝ≥0) :
    g.Recall p ((Remix.remix (drum o t) i.val b soft).glimpse p r)
      ((((ord s T h o).tape.run t).casting p).shot i r) := by
  have k := hg.air (h.trans o.prop.symm)
  exact hg.request full _ (Remix.illum (drum o t) _ b soft i.prop).sailed
    (Remix.listed (drum o t) i.val b soft)
    (Remix.projected (drum o t) _ b soft i.prop k (ready.filmed k i t)) p r.prop

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
