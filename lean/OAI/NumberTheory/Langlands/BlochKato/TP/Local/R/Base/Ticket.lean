module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Box
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Digit

/-!
# From a Base to a Rhythm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


abbrev V (e) := B.g.venue a.x a.y e

lemma cap_kill (n S k d) :
    (p : End ((B.F n).cap S k d))^n = 0 := by
  rw [← Nat.cast_pow, ← nsmul_one]
  ext z t ht
  simpa only [Hom.nsmul_f, Hom.one_f, Hom.zero_f, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply,map_zero,map_nsmul] using DFunLike.congr_fun
    (congrArg Hom.f (B.kill n _ _)) (((B.F n).capEval S k d t ht).f z)

lemma rhythm (he : Fray e) : (B.V a e).Rhythm where
  ne := a.ne
  nn := he.nn
  lxReg n := B.tick_reg a he n a.x
  lyReg n := B.tick_reg a he n a.y
  xy n := B.xy n a he
  yx n := B.yx n a he
  lxSpeed n := (B.g.clock n).speed a.x
  lySpeed n := (B.g.clock n).speed a.y
  comm n := (B.g.clock n).comm a.x a.y
  cap_kill _ _ := B.cap_kill ..
  leftDown _ _ h := B.g.down h a.x _ _
  rightDown _ _ h := B.g.down h a.y _ _

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
