module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.PairGood.PairRed
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul

/-!
# Tag equality and cancellation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


namespace Scene

variable (s : Scene p W ι)
  {n : ℕ} {D D' : Paint K}

open Function

lemma injective_due (n D) : Injective (s.zine n D).due.f :=
  (s.g.red_R (s.S.red_B_ne_zero _) n D).comp (s.g.red_L (s.S.red_Q_ne_zero _) n D)

variable (o : Readout s.S n)

abbrev Same (x y : s.V.cap n D) : Prop :=
  (s.tag o D).f x = (s.tag o D).f y

lemma detect {x y : s.V.cap n D} (h : ∀ o, s.Same o x y) : x = y := by
  obtain ⟨F,hF⟩ := Readout.encode s.good n
  apply s.g.detect_tags F
  intro σ r t
  obtain ⟨L,hL⟩ := hF σ r t
  exact h ⟨F,σ,r,t,L,hL⟩

lemma tag_X (x z) :
    (s.tag o D).f ((s.X n D x).f z) =
      ((s.V.part o.F o.σ).capL n D x).f ((s.tag o D).f z) :=
  s.g.tag_left ..

lemma tag_Y (x z) :
    (s.tag o D).f ((s.Y n D x).f z) =
      ((s.part o.F o.σ).Ract n D x).f ((s.tag o D).f z) :=
  s.g.tag_right ..

lemma cancel_B {x y : s.V.cap n D}
    (h : s.Same o ((s.zine n D).B.f x) ((s.zine n D).B.f y)) :
    s.Same o x y := by
  let r := s.S.B s.ay
  change s.Same o ((s.Y n D r).f x) ((s.Y n D r).f y) at h
  rw [Same,tag_Y,tag_Y] at h
  exact (s.part o.F o.σ).red_R (s.S.red_B_ne_zero _) n D h

/-- Preserves all tag kernels; commutes with Light actions. -/
structure Central (s : Scene p W ι) {n : ℕ} {D : Paint K}
    (f : End (s.V.cap n D)) : Prop where
  x (a) : Commute (s.X n D a) f
  y (a) : Commute (s.Y n D a) f
  same (o : Readout s.S n) {x y} : s.Same o x y → s.Same o (f.f x) (f.f y)

lemma central_x (n D a) : s.Central (s.X n D a) where
  x _ := (Commute.all ..).map _
  y _ := (s.g.cap_comm ..).symm
  same _ _ _ h := by rw [Same,tag_X,tag_X,h]

lemma central_y (n D a) : s.Central (s.Y n D a) where
  x _ := s.g.cap_comm ..
  y _ := (Commute.all ..).map _
  same _ _ _ h := by rw [Same,tag_Y,tag_Y,h]

variable {s} {f : End (s.V.cap n D)}

lemma Central.due (h : s.Central f) (z) :
    (s.zine n D).due.f (f.f z) = f.f ((s.zine n D).due.f z) :=
  DFunLike.congr_fun (congrArg Hom.f (s.comm h.x h.y).1.eq) z

lemma Central.amount (h : s.Central f) (L i j z) :
    ((s.zine n D).amount L i j).f (f.f z) = f.f (((s.zine n D).amount L i j).f z) :=
  DFunLike.congr_fun (congrArg Hom.f ((s.comm h.x h.y).2 L i j).eq) z

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
