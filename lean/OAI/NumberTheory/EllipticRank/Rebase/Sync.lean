module
public import OAI.NumberTheory.EllipticRank.Rebase.Raw
public import OAI.NumberTheory.EllipticRank.Dense.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

namespace Sheets
variable {plain : Bool} (z : Sheets plain)

/-- Cut once on common wire (`U`), forming induced subobject on any section. -/
def restrict (U : z.C.Zone z.w) (x : ℝˢ) : (z.V x).Sub :=
  (z.V x).hull U

@[legal] theorem legal_restrict : Legal z.restrict := by unfold restrict; legal

/-- Mass on width one. -/
abbrev mass (U : z.C.Zone z.w) := (z.restrict U 1).dim

end Sheets

/-- Synchronized cold cut on a raw station:
flat, everywhere proportional dimension (in width range),
stable for selected operations, including some plus slots. -/
structure Sync (z : Plates true) (U : z.C.Zone z.w) : Prop where
  ht : z.height U = 0
  track (A) : U.image (z.track A) ≤ U
  dim_restrict {x} :
    z.Width x → (z.restrict U x).dim = z.mass U * z.G.res x
  ev {s x} :
    z.Live s → z.Width x →
    (z.ev s x).image (z.restrict U x) ≤ z.restrict U s.mu
  ev_extra {s x} :
    z.Extra s → 0 ≤ x → x ≤ z.loft^2 →
    (z.ev s x).image (z.restrict U x) ≤ z.restrict U s.mu
  br {s A} :
    z.Live s → z.CheapB A →
    (z.br s A).image (z.restrict U s.mu) ≤ z.restrict U s.mu

/-- Stronger variant also testing grid structure at total width `W`. -/
structure RadixSync {z : Plates true} (g : GridAction z.toSheets)
    (W : ℕˢ) (U : z.C.Zone z.w) : Prop extends Sync z U where
  dim : U.dim = z.G.res W * z.mass U
  strut (M) : U.image (g.strut M) ≤ U

end OAI.NumberTheory.RankCircuits.Square
