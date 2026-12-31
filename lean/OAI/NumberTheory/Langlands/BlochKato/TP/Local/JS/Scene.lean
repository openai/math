module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Couple
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.FrameVibrato
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vibrato.LocalVibrato

/-!
# Scene: contact setup
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]

variable (p) in
/-- Contact pair setup. -/
structure Scene (F : Fabric E.R (Paint K)) where
  x : ℕ
  y : ℕ
  ne : x ≠ y
  l : ℝ
  h : ℝ
  b : ℝ
  lh : l ≤ h
  thick : 0 ≤ b
  wrap : Paint K → Prop
  clock : Clock p F (tack K)
  clear : Clear F (tack K x)
  vibrato : F.Vibrato
  modp (K d) : (p : Module.End E.R ((F.slot K d).cycles 0)) = 0

namespace Scene

variable {F : Fabric E.R (Paint K)} (s : Scene p F)

abbrev tx := timer p (tack K s.x)
abbrev ty := timer p (tack K s.y)

abbrev zone (e : Seam K) : Prop := e.Sash s.l s.h s.b

abbrev u (e : Seam K) : Paint K := seam s.x s.y e

abbrev edge (e : Seam K) : Set (Paint K) := {s.u e}
abbrev window (e : Seam K) (t : ℝ) := insert (s.tx t) (s.edge e)

abbrev V (e : Seam K) (d : Paint K) (t : ℝ) := SectionOf F s.tx (s.edge e) d t

abbrev lx := s.clock.lit s.x
abbrev ly := s.clock.lit s.y

structure Runs : Prop where
  trackX {e d} : s.zone e → s.wrap d → Track F s.tx (s.edge e) d
  trackY {e d} : s.zone e → s.wrap d → Track F s.ty (s.edge e) d
  stone {e} (he : s.zone e) (d) {t} : 0 ≤ t → E.Stone (s.V e d t)
  monic {e} (he : s.zone e) {t} : 0 ≤ t → F.Monic {s.tx t} (s.u e)
  sub {d} (hd : s.wrap d) (e : Seam K) : s.wrap (d - s.u e)

lemma couple : Couple s.lx s.ly where
  speedX := s.clock.speed _
  speedY := s.clock.speed _
  comm := s.clock.comm _ _
  modp := s.modp

abbrev fee : ℝ := exp s.h * s.b

variable {e : Seam K}

lemma link (he : s.zone e) :
    Link F s.tx s.ty (s.edge e) s.l s.h s.b s.fee where
  fx0 := s.thick
  fy0 := mul_nonneg (Real.exp_pos _).le s.thick
  guardX ht := by
    rw [edge,Set.pair_comm]
    exact s.vibrato.timer p s.ne he ht
  guardY ht := by
    rw [edge,Set.pair_comm,fee,← mul_add]
    exact s.vibrato.timer_flip p s.ne he ht

def run (he : s.zone e) (d) {t} (ht : 0 ≤ t) :
    DuoLight p →+* Module.End E.R (s.V e d t) :=
  s.couple.act (s.link he).over d ht

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
