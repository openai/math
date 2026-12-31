module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chromatic.MeshChromatic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Duet

/-!
# Setting for the Kummer comparison

Primitive geometry of a stage, including guards, and the compatible
clock on digit towers at a given prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]


structure Angle where
  x : ℕ
  y : ℕ
  ne : x ≠ y

abbrev Angle.cut (a : Angle) : Seam K →+ Paint K := seam a.x a.y

structure Fray {K : Type} [Group K] [TopologicalSpace K] (e : Seam K) : Prop where
  nn : 0 ≤ e
  compact : HasCompactSupport e

omit [MeasurableSpace K] [BorelSpace K] in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Sash.fray {e : Seam K} {l h b}
    (he : e.Sash l h b) : Fray e :=
  ⟨he.nonneg, he.compact⟩

variable (K p) in
structure Base where
  S : Stage K
  g : Gleam p (S.spools.warp p) (tack K)
  vertical : S.spools.Vertical
  loom (n) : (S.F (digit p n)).Loom S.bed (shortRoad K)
  boost (n) : (S.F (digit p n)).Boost S.bed (shortRoad K)
  polished (n) : (S.F (digit p n)).Polished
  chrom (n) : (S.F (digit p n)).Chromatic
  guard (n) : DisplacementGuard (S.F (digit p n))
  xy (n) (a : Angle) {e : Seam K} (he : Fray e) :
    (S.F (digit p n)).CoTimer (timer p (tack K a.x)) (timer p (tack K a.y)) {a.cut e}
  yx (n) (a : Angle) {e : Seam K} (he : Fray e) :
    (S.F (digit p n)).CoTimer (timer p (tack K a.y)) (timer p (tack K a.x)) {a.cut e}
  natural {m n} (f : digit p m →+ digit p n) (i) {s d}
      (src : (S.F (digit p m)).Seen (timer p (tack K i)) s d)
      (tgt : (S.F (digit p n)).Seen (timer p (tack K i)) s d) (r z) :
    (S.spools.slot f s d).f (((g.lit m i).act src r).f z) =
      ((g.lit n i).act tgt r).f ((S.spools.slot f s d).f z)

namespace Base

variable (B : Base K p)

abbrev W := B.S.spools.warp p
abbrev F (n) := B.S.F (digit p n)
abbrev E := B.S.E
abbrev tick (_ : Base K p) (x : ℕ) := timer p (tack K x)

abbrev cuts (a : Angle) (e : Seam K) (t : ℝ) : Set (Paint K) :=
  {B.tick a.x t, a.cut e}

abbrev slot (a : Angle) (e : Seam K) (n t d) :=
  (B.F n).slot (B.cuts a e t) d

abbrev H (a : Angle) (e : Seam K) (n t d) :=
  (B.slot a e n t d).cycles 0

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
