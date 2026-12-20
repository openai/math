module
public import OAI.NumberTheory.EllipticRank.Low.Amounts
public import OAI.NumberTheory.RankCircuits.NSA.ResidueLaw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

namespace Tune
variable {G L : Scale} {t : Tune G L} {X Y : G.R} {x y : L.R}

def Fits (t : Tune G L) (X : G.R) := L.Mod (X / t.unit).val

def score (t : Tune G L) (X : G.R) : L.R := L.res (X / t.unit).val

theorem Fits.span (h : t.Fits X) : t.Span X (t.score X) :=
  Scale.res_approx h

theorem Span.fits (h : t.Span X x) : t.Fits X := by
  unfold Span Fits at *
  rtrop

theorem Span.score (h : t.Span X x) : t.score X = x :=
  Scale.res_eq h

theorem Fits.of_le (h : t.Fits X) (p : 0 ≤ Y) (e : Y ≤ X) : t.Fits Y := by
  unfold Fits at *
  have : Y / t.unit ≤ X / t.unit := by gcongr; exact t.pos.le
  have : 0 ≤ Y / t.unit := div_nonneg p t.pos.le
  rtrop [t.le]

theorem legal_score {P : Probe} {X : P → G.R} (h : Legal X) (k : ∀ p, t.Fits (X p)) :
    Legal (fun p => t.score (X p)) := by
  obtain ⟨g,hg⟩ := (show Legal (fun p => X p / t.unit) from by legal).approxRes
  refine legal_of_approx (fun p => g p) (by legal) (fun p => ?_)
  have hp := (k p).span
  unfold Span at hp
  rtrop [t.le,hg p]

abbrev zoom (t : Tune G L) (s : Obs L) : Obs G where
  q := s.q
  le := s.le.trans t.le
  unit := G.res s.unit.val * t.unit
  pos := mul_pos (by rtrop [t.le]) t.pos

theorem zoom_top_unit : (t.zoom ⊤).unit = t.unit := by
  change G.res (1 : L.R).val * t.unit = _
  simp

theorem Span.vanish (h : t.Span X x) (s : Obs L) :
    (t.zoom s).Vanish X ↔ s.Vanish x := by
  have v : (t.zoom s).Vanish X ↔
      (X / t.unit).val ≺ₐ[s.q.v] (G.res s.unit.val).val := by
    change X.val ≺ₐ[s.q.v] (G.res s.unit.val * t.unit).val ↔ _
    rtrop [t.le]
  rw [v]
  unfold Span at h
  rtrop [t.le]

end Tune
