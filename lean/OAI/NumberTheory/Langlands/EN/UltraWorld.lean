module

public import OAI.NumberTheory.Langlands.EN.UltraGeo
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import Mathlib.Data.EReal.Inv

/-!
# Ultralimit relation for worlds

Height is the lower-relaxed ultralimit. `WorldUL` specifies both the bound for
arbitrary reps and the existence of recovery sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I} {V : Type}

/-- Compatibility of a solar specialization with ultralimits. -/
def SolarUL {Gs Hs : (i : I) → Geo (F.K i)} {G H : Geo K}
    (L : GeoUL E s Gs G) (M : GeoUL E s Hs H)
    (Rs : (i : I) → Solar (Gs i) (Hs i)) (R : Solar G H) : Prop :=
  ∀ ⦃A : Lab K⦄ ⦃c : E.Cursor A⦄ ⦃xs x⦄, L.RepAt c xs x →
    M.RepAt c (fun i => Rs i (xs i)) (R x)

/-- Realization of a world ultralimit. Height scaled by dividing by
`s.H` (temperature divisor squared times rate divisor). -/
structure WorldUL (E : LabLens F K) (s : ULScale I)
    (Ws : (i : I) → World (F.K i) V) (W : World K V) where
  gen : GeoUL E s (fun i => (Ws i).gen) W.gen
  loc : (v : V) → GeoUL E s (fun i => (Ws i).loc v) (W.loc v)
  sun (v : V) : SolarUL gen (loc v) (fun i => (Ws i).sun v) (W.sun v)
  wt (v : V) : Tendsto (fun i => (Ws i).wt v) F.U.f (𝓝 (W.wt v))
  height_le {A} {c : E.Cursor A} {xs x} (hx : gen.RepAt c xs x) :
    W.height x ≤ limUnder F.U.f (fun i => (Ws i).height (xs i) / (s.H i : EReal))
  recoverAt {A} (c : E.Cursor A) (x) :
    ∃ xs, gen.RepAt c xs x ∧
      Tendsto (fun i => (Ws i).height (xs i) / (s.H i : EReal)) F.U.f (𝓝 (W.height x))

namespace WorldUL

variable {Ws : (i : I) → World (F.K i) V} {W : World K V} (L : WorldUL E s Ws W)

/-- Either generic or local geometry ultralimit. -/
abbrev geo : (p : RefSite V) → GeoUL E s (fun i => (Ws i).geo p) (W.geo p)
  | .gen => L.gen
  | .loc v => L.loc v

lemma sunAt (p : RefSite V) :
    SolarUL L.gen (L.geo p) (fun i => (Ws i).sunAt p) (W.sunAt p) := by
  cases p with
  | gen => intro _ _ _ _ hx; exact hx
  | loc v => exact L.sun v

lemma recover {A} (x : State W.gen A) :
    ∃ xs, L.gen.Rep xs x ∧
      Tendsto (fun i => (Ws i).height (xs i) / (s.H i : EReal)) F.U.f (𝓝 (W.height x)) :=
  L.recoverAt (E.base A) x

end WorldUL

end OAI.NumberTheory.Langlands.EN
