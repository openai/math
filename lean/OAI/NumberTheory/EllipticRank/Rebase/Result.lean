module
public import OAI.NumberTheory.EllipticRank.Rebase.Sync
public import OAI.NumberTheory.EllipticRank.Rebase.Offer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

variable {plain : Bool}

/-- Intermediate-cut condition after rebasing;
like `Sync` without plus slots, also calibrates a hot image. -/
structure GoodCut (z : Plates plain) (g : GridAction z.toSheets) (U : z.C.Zone z.w) : Prop where
  den_le : z.den ≤ U
  ht : z.height U = 0
  track (A) : U.image (z.track A) ≤ U
  strut (M) : U.image (g.strut M) ≤ U
  dim_restrict {x} :
    z.Width x → (z.restrict U x).dim = z.mass U * z.G.res x
  ev {s x} :
    z.Live s → z.Width x →
    (z.ev s x).image (z.restrict U x) ≤ z.restrict U s.mu
  br {s A} :
    z.Live s → z.CheapB A →
    (z.br s A).image (z.restrict U s.mu) ≤ z.restrict U s.mu
  ey_image_dim {s p x} :
    z.Live s → z.Has p → z.Wide x →
    ((z.ey s p x).image (z.onMiddle p (z.restrict U x))).dim =
      z.B * (z.mass U * z.G.res s.mu)

/-- Totalization: control operations even on inputs outside usual validity. -/
structure Total (z : Plates plain) : Prop where
  ey₂_all (s p) : (z.ey₂ s p z.floorWide).Surjective
  pour_all {s} : z.Live s → ∀ p m, (z.pour s p 0 m).Surjective
  lo_all (s t p) : (z.lo s t p).Surjective
  cost_all (s p m) : |z.cost s p m| ≤ z.unit * z.B^2

/-- Upper bound even for numerators of sections formed outside width range;
calibration by total width `W`. -/
structure Bounded (z : Plates plain) (g : GridAction z.toSheets) (W : ℕˢ)
    (top : z.C.Zone z.w) : Prop where
  v_le (x) : z.v x ≤ top
  zero : z.height top = 0
  den_track (A) : z.den.image (z.track A) ≤ z.den
  top_track (A) : top.image (z.track A) ≤ top
  top_strut (M) : top.image (g.strut M) ≤ top
  dimension : top.dim - z.den.dim = z.unit * z.G.res W

namespace Params

@[internal] def limit (z : Params) (c : Quote) :=
  c.y*c.s.nu + z.K0*c.s.self

end Params

/-- On the price mesh already suffices. Includes A = 0 (for single masks). -/
def MeshSale (z : Plates plain) (q : QuoteSheet) : Prop :=
  ∀ (j : q.J), let c : Quote := q.ask j;
      z.Wide c.x → z.Wide c.y → ∀ A, z.Buys c A →
      (z.height (z.MM c.s c.x c.y A) / z.unit).val ≤ₐ[Slack 600000000] z.limit c

end OAI.NumberTheory.RankCircuits.Square
