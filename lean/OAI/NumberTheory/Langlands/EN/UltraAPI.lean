module

public import OAI.NumberTheory.Langlands.EN.UltraWorld
public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-!
# API for ultralimits in entropy geometry

Use `[UltraResults]` when consuming; closure theorem `ultraResults`.
`UltraResults` provides `[ULResults E s]` for any fixed label lens and scales.
Proofs separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit}

/-- Bound needed for existence. -/
def RateBound (E : LabLens F K) (s : ULScale I)
    (Gs : (i : I) → Geo (F.K i)) : Prop :=
  ∀ A : Lab K, ∃ C : ℝ, ∀ᶠ i in F.U.f, rate (Gs i) (E.seq A i) / s.R i ≤ C

variable {E : LabLens F K} {s : ULScale I}

/-- Consequences for a geometric ultralimit (pure geometry). -/
class GeoULResults {Gs : (i : I) → Geo (F.K i)} {G : Geo K}
    (L : GeoUL E s Gs G) : Prop where
  interp {A} {c : E.Cursor A} {xs x ys y} (hx : L.RepAt c xs x) (hy : L.RepAt c ys y) (t : ℝ) :
    L.RepAt c (fun i => interp (xs i) (ys i) t) (interp x y t)
  dilate [∀ i, IsCone (Gs i)] {A} {c : E.Cursor A} {xs x} (hx : L.RepAt c xs x) (t : ℝ) :
    L.RepAt c (fun i => dilate t (xs i)) (dilate t x)
  splitAt {A B} (c : E.Cursor A) (d : E.Cursor B) {xs x} (hx : L.RepAt (c.prod d) xs x) :
    L.RepAt c (fun i => (split (xs i)).1) (split x).1 ∧
    L.RepAt d (fun i => (split (xs i)).2) (split x).2
  heat_fstAt {A B} (c : E.Cursor A) (d : E.Cursor B) {xs x}
      (hx : L.RepAt (c.prod d) xs x) {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.RepAt (c.prod d) (fun i => heat (.fst _ _) (xs i) (ts i)) (heat (.fst _ _) x t)
  entropy_fstAt {A B} (c : E.Cursor A) (d : E.Cursor B) {xs x}
      (hx : L.RepAt (c.prod d) xs x) :
    Tendsto (fun i => entropy (.fst _ _) (xs i) / s.L i) F.U.f (𝓝 (entropy (.fst _ _) x))

/-- Consequences for world ultralimits. -/
class WorldULResults (E : LabLens F K) (s : ULScale I)
    {V : Type} (Ws : (i : I) → World (F.K i) V) (W : World K V) : Prop where
  law (L : WorldUL E s Ws W) [∀ i, WorldLaw (Ws i)] [∀ i, SplitCost (Ws i)] : WorldLaw W
  splitCost (L : WorldUL E s Ws W) [∀ i, WorldLaw (Ws i)] [∀ i, SplitCost (Ws i)] : SplitCost W
  good (L : WorldUL E s Ws W) [∀ i, GoodWorld (Ws i)] : GoodWorld W
  minimizer_limAt (L : WorldUL E s Ws W) [∀ i, WorldLaw (Ws i)] [WorldLaw W]
      (S : RefSpec V) (hS : S.Valid W.wt) (hSs : ∀ᶠ i in F.U.f, S.Valid (Ws i).wt)
      {A} {c : E.Cursor A} {zs : (i : I) → (Ws i).Refs S (c.seq i)} {z : W.Refs S A}
      (hz : ∀ j, (L.geo (S.site j)).RepAt c (fun i => zs i j) (z j)) :
    L.gen.RepAt c (fun i => (Ws i).minimizer S (zs i)) (W.minimizer S z) ∧
    Tendsto (fun i => (Ws i).height ((Ws i).minimizer S (zs i)) / (s.H i : EReal))
      F.U.f (𝓝 (W.height (W.minimizer S z)))

class ULResults (E : LabLens F K) (s : ULScale I) : Prop where
  geoResults {Gs G} (L : GeoUL E s Gs G) : GeoULResults L
  worldResults {V Ws W} : WorldULResults (V := V) E s Ws W
  cone {Gs G} (L : GeoUL E s Gs G) [∀ i, IsCone (Gs i)] : IsCone G
  split {Gs G} (L : GeoUL E s Gs G) [∀ i, Split (Gs i)] : Split G
  control {Gs G} (L : GeoUL E s Gs G) [∀ i, Control (Gs i)] : Control G
  solar {Gs G Hs H} (L : GeoUL E s Gs G) (M : GeoUL E s Hs H)
      (Rs : (i : I) → Solar (Gs i) (Hs i)) :
    ∃ R, SolarUL L M Rs R
  J {Gs G Hs H} [∀ i, IsCone (Gs i)] {L : GeoUL E s Gs G} {M : GeoUL E s Hs H}
      {Rs R} (h : SolarUL L M Rs R)
      {A} {c : E.Cursor A} {xs x zs z} (hx : L.RepAt c xs x) (hz : M.RepAt c zs z) :
    Tendsto (fun i => (Rs i).J (xs i) (zs i) / s.H i) F.U.f (𝓝 (R.J x z))

attribute [instance] ULResults.geoResults ULResults.worldResults

/-- API for producing ultralimits and passing structure. No countable
incompleteness is needed. -/
class UltraResults : Prop where
  results {I : Type} {F : LabelFamily I} {K} (E : LabLens F K) (s : ULScale I) : ULResults E s
  geo {I : Type} {F : LabelFamily I} {K} (E : LabLens F K) (s : ULScale I)
      (Gs) (h : RateBound E s Gs) :
    ∃ G, Nonempty (GeoUL E s Gs G)
  world {I : Type} {F : LabelFamily I} {K} (E : LabLens F K) (s : ULScale I)
      {V} (Ws : (i : I) → World (F.K i) V) [∀ i, WorldLaw (Ws i)] (wt : V → ℝ)
      (h : RateBound E s (fun i => (Ws i).gen))
      (hw : ∀ v, Tendsto (fun i => (Ws i).wt v) F.U.f (𝓝 (wt v))) :
    ∃ W, Nonempty (WorldUL E s Ws W) ∧ W.wt = wt

attribute [instance] UltraResults.results

alias GeoUL.RepAt.interp := GeoULResults.interp
alias GeoUL.RepAt.dilate := GeoULResults.dilate
alias GeoUL.RepAt.splitAt := GeoULResults.splitAt
alias GeoUL.RepAt.heat_fstAt := GeoULResults.heat_fstAt
alias GeoUL.RepAt.entropy_fstAt := GeoULResults.entropy_fstAt
alias WorldUL.law := WorldULResults.law
alias WorldUL.splitCost := WorldULResults.splitCost
alias WorldUL.good := WorldULResults.good
alias WorldUL.minimizer_limAt := WorldULResults.minimizer_limAt
alias GeoUL.cone := ULResults.cone
alias GeoUL.split := ULResults.split
alias GeoUL.control := ULResults.control
alias GeoUL.solar := ULResults.solar
alias SolarUL.J := ULResults.J

lemma WorldUL.minimizer {V : Type} {Ws : (i : I) → World (F.K i) V} {W : World K V}
    (L : WorldUL E s Ws W) [WorldULResults E s Ws W] [∀ i, WorldLaw (Ws i)] [WorldLaw W]
    (S : RefSpec V) (hS : S.Valid W.wt) (hSs : ∀ᶠ i in F.U.f, S.Valid (Ws i).wt)
    {A} {zs : (i : I) → (Ws i).Refs S (E.seq A i)} {z : W.Refs S A}
    (hz : ∀ j, (L.geo (S.site j)).Rep (fun i => zs i j) (z j)) :
    L.gen.Rep (fun i => (Ws i).minimizer S (zs i)) (W.minimizer S z) :=
  (L.minimizer_limAt S hS hSs hz).1

end OAI.NumberTheory.Langlands.EN
