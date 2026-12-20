module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomLaws
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Exit
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Bud
public import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open C09 Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}

class Rounded (r : Room W G a) : Prop where
  query_volume {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) :
    len (r.query x t A p) = r.sky.v (A.leafEdges x) (A.leafWidths x p)

  /-- Degree estimate from loss bound uniform in probe width. -/
  query_deg {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I) (p) {c : ℝ}
      (hc : ∀ u, 0 ≤ u →
        r.sky.probeLoss (A.leafEdges x) (A.leafWidths x p) (A.probe x p) u ≤ c) :
    -c ≤ W.deg ((r.kit x).board t A).widen (r.query x t A p) +
      r.due x p * len (r.query x t A p)

  /-- Exact kernel volume on an individual. -/
  ker_volume {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (k : A.K) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ (A.ind k).h) :
    len ((r.kit x).atom t A ⊓ ((r.kit x).exitInd t A k l u).ker) =
      r.sky.v (A.leafEdges x) (A.leafWidths x 0 - atOne (.inr k) (u-l))

  /-- Spread kernel bound by shortening on each remaining system. -/
  ker_sweep {I : Type} [Fintype I] (x) (t : I ↪ ℕ) (A : Atom I)
      (q : A.spr.J) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    len ((r.kit x).atom t A ⊓ ((r.kit x).exitSpr t A q u).ker) ≤
      ∑ i : Fin x.n, r.sky.v ((A.leafEdges x).submatrix Subtype.val)
        (A.leafCap x.n ∘ Subtype.val - atOne (A.lastLeaf q i) (Sweep.length a u i))

export Rounded (query_volume query_deg ker_volume ker_sweep)

end OAI.NumberTheory.BSD.RADCOM.C10.Room
