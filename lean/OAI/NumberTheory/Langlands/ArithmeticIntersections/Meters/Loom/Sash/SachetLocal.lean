module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Branch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.Sachet
public import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Loom: locally constant chain embeddings for test entries
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}

namespace Sash

abbrev hopper (c : Conservatory B) (p : Nat.Primes) (s) (u : c.space p s) : Hopper p :=
  ((c.X s).path p (((c.X s).world p).eval u)).emb

abbrev angle (c : Conservatory B) (p : Nat.Primes) (F : GField) (s) (u : c.space p s) :=
  (hopper c p s u).ang F

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

lemma angle_lc (F : GField) (u : c.space p s) :
    ∀ᶠ v in 𝓝 u, angle c p F s v = angle c p F s u := by
  let X := c.X s
  obtain ⟨n,h⟩ := X.T.cofinal F
  filter_upwards [((X.world p).continuous_eval.tendsto u).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp (B.isLocallyConstant_sector p (X.T.K n).toLField) _)]
    with v hv
  ext x
  refine (path_branchEmb X.T h _ x).trans (Eq.trans ?_ (path_branchEmb X.T h _ x).symm)
  refine congrArg (fun a => branchEmb X.T h a x) (Subtype.ext ?_)
  rwa [← B.sector_eq_iff.mpr (X.picks p _ n), ← B.sector_eq_iff.mpr (X.picks p _ n)]

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
