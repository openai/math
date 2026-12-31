module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Good.Flame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour.Good.Trot

/-!
# Meter bells and chords for twinkles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


namespace Tour.Good

variable (h : t.Good δ)
variable (i : c.D.Input a) (j : c.D.Input o)
    (b : PairCell t.wx.low (decode i) (decode j))
    {v w} (k : t.Harness v w)

open Hall

section
variable (A : t.left.HarpS) (B : t.right.HarpS)
    (m : c.X)

omit [GeneralizedBooleanAlgebra M] [Fuel] [S.Pulls] [a.U.CI] [o.U.CI] in
lemma stopS :
    (high (N := (pairPier e y.F).raise (shape ℚ (x.deg s d)))
      (e := e) (t.left.stageS A) (t.right.stageS B) m m).Fits :=
  Leg.fits_viewAt (pairPier e y.F) (point m)

lemma chordS :
    chord (t.left.stageS A) (t.right.stageS B) (LegsS t) i j b m m (h.mark k)
      = h.light k b m := rfl

include h

lemma tuneY : t.ay.antenna.Ready t.wy.top 1 :=
  t.ay.antenna.tune _ (h.left.dy.opens .big) (h.right.dy.opens .big) (bay_one _)


abbrev bellY (n : c.Y) := (t.ay.antenna.view t.wy.top 1 (c.yline n)).tag

lemma meterS (n : c.Y) :
    (meterLeg (N := (pairPier e y.F).raise (shape ℚ (x.deg s d)))
      (e := e) (g := g) (t.left.stageS A) (t.right.stageS B) n n (bellY (t := t) n)).Fits :=
  h.tuneY.view_fits _

end

variable (A : t.left.HarpT) (B : t.right.HarpT)

omit [Fuel] [S.Pulls] [a.U.CI] [o.U.CI] in
lemma stopT :
    (high (N := pairPier e x.F) (e := e) (h.left.stageT A) (h.right.stageT B) () ()).Fits :=
  Leg.fits_refl (pairPier e x.F)

lemma chordT :
    chord (h.left.stageT A) (h.right.stageT B) (LegsT t) i j b () () (h.mark k)
      = tip (h.legT k) (largeVert (decode i)) b.puff.signal := by
  rw [chord,tip_comp]
  exact tip_refl _ _

include h

lemma tuneX : t.ax.antenna.Ready t.wx.top 1 :=
  t.ax.antenna.tune _ (h.left.dx.opens .big) (h.right.dx.opens .big) (bay_one _)

abbrev bellX (n : c.X) := (t.ax.antenna.view t.wx.top 1 (c.xline n)).tag

lemma meterT (n : c.X) :
    (meterLeg (N := pairPier e x.F)
      (e := e) (g := g) (h.left.stageT A) (h.right.stageT B) n n (bellX (t := t) n)).Fits :=
  h.tuneX.view_fits _

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
