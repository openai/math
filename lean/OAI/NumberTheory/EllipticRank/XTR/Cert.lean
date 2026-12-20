module
public import OAI.NumberTheory.EllipticRank.XTR.Tape
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Leaf.NormalResidue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj Growth

set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Internal temperature vectors indexed by bits. -/
abbrev Temp (I : NSA.Obj.{0}) := I ⟶ᵢ fixed ℝ

variable {I : NSA.Obj.{0}}

@[internal] def tempZero (I : NSA.Obj.{0}) : Temp I :=
  ★(fun _ => (0:ℝ))

open Classical in
@[internal] def indicator (s : HFinset I) (c : ℝˢ := 1) : Temp I :=
  ★(fun i => if i ∈ s then c else (0:ℝ))

/-- Reindex: bit at i moves to g i. -/
@[internal] def spin (g : HPerm I) (v : Temp I) : Temp I :=
  ★(fun i => v (g.symm i))

/-- Gaussian SD of score displacement. -/
@[internal] def sigma (v w : Temp I) : ℝˢ :=
  ★(Real.sqrt (Real.log 2 * ∑' i, (v i - w i)^2))

/--
Through f, Gaussian flag field. Temperature index over all internal
vectors, statistics accurate for moderate inputs and shifts.
`rms` bound is a box radius, separately specified.
-/
structure Cert (V : C.Obj) [HFinite I] (f : Scale) (rms : ℝˢ) (n : ℕˢ) (menu : Menu I) where
  flag : Temp I → Lane I n → V.Flag
  legal : Legal flag
  zero (l) : flag (tempZero I) l = 0
  box (v l) : (flag v l).box rms
  law {v w : Temp I} {a : ℝˢ}
      (mv : ∀ i, f.Mod (v i)) (mw : ∀ i, f.Mod (w i)) (ma : f.Mod a) :
    ((ravg fun l => ((flag v l).tail (flag w l) (G.res a))^2) / V.dim).val
      =ₐ[f.v] Normal.htail (sigma v w) a ^ 2
  cov {v : Temp I} (mv : ∀ i, f.Mod (v i)) (g : HPerm I) :
    f.Tiny ((ravg fun l =>
      ((flag (spin g v) (relay (sew g) l)).d (flag v l))^2) / V.dim).val
  keep_pos (s g) (want : g ∈ menu) (k : Preserves g s) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s) (relay g l)).d (flag (indicator s) l))^2) / V.dim).val
  keep_neg (s g) (want : g ∈ menu) (k : Preserves g (oppSet s)) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s (-1)) (relay g l)).d (flag (indicator s (-1)) l))^2) / V.dim).val

attribute [legal] Cert.legal

end OAI.NumberTheory.RankCircuits.XTR
