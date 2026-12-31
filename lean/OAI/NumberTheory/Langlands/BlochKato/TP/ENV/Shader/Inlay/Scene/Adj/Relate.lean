module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Verify

/-!
# Actions across an adjugate entry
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

namespace Adj

variable {s} {i j : ι} {k : s.Map} (hk : s.Adj i j s.up k)

include hk

lemma high (o : Readout s.S n) (h : s.d' ≤ D) (z) :
    s.Same o ((s.zine n D).due.f ((s.V.up n h).f ((k.f n).f z)))
      (((s.zine n D).amount o.L i j).f ((s.V.up n (s.le.trans h)).f z)) := by
  rw [← s.V.up_trans n s.le h]
  exact hk o h z

lemma low (o : Readout s.S n) (z) :
    s.Same o ((s.zine n s.d').due.f ((k.f n).f z))
      (((s.zine n s.d').amount o.L i j).f ((s.up n).f z)) := by
  have h := hk.high o le_rfl z
  have e (x : s.V.cap n s.d') : (s.V.up n le_rfl).f x = x :=
    ((W.F n).capUpTo _ _ le_rfl).map_self x
  rw [e] at h
  exact h

lemma low_mul (o : Readout s.S n) {f : End (s.V.cap n s.d')} (hf : s.Central f) (z) :
    s.Same o ((s.zine n s.d').due.f (f.f ((k.f n).f z)))
      (((s.zine n s.d').amount o.L i j).f (f.f ((s.up n).f z))) := by
  rw [hf.due,hf.amount]
  exact hf.same o (hk.low o z)

lemma commute (a : End (s.V.cap n s.d)) {f : End (s.V.cap n s.d')} (hf : s.Central f)
    (nat : ∀ z, (s.up n).f (a.f z) = f.f ((s.up n).f z)) :
    (k.f n).comp a = f.comp (k.f n) := by
  ext z : 1
  apply s.injective_due
  refine s.detect (fun o => ?_)
  have h := hk.low o (a.f z)
  rw [nat] at h
  exact h.trans (hk.low_mul o hf z).symm

lemma commute_x (n a) :
    (k.f n).comp (s.X n s.d a) = (s.X n s.d' a).comp (k.f n) :=
  hk.commute _ (s.central_x ..) (s.V.up_left n s.le a)

lemma commute_y (n a) :
    (k.f n).comp (s.Y n s.d a) = (s.Y n s.d' a).comp (k.f n) :=
  hk.commute _ (s.central_y ..) (s.g.up_right n s.le a)

lemma formula {b : ℝ} (N : TestAct s.V b I J w) {ax cx ay cy}
    (fr : s.Frozen I J ax cx ay cy)
    {c : N.A} {M : Matrix ι ι N.A} (q : s.S.Quotes N.T w ax cx ay cy c M) :
    let run := N.warpCap (fun n => s.over n s.d')
    (run c).comp k = (run (M i j)).comp (s.V.towerUp s.le) := by
  dsimp only
  ext n z : 3
  apply s.injective_due n s.d'
  refine s.detect (fun o => ?_)
  exact (hk.low_mul o (s.central_run N n s.d' c) z).trans
    (s.verify N o fr q i j ((s.up n).f z)).symm

end Adj
end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
