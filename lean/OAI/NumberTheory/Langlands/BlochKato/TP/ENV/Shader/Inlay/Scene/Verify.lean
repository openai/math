module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Witness

/-!
# Reading quoted entries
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

variable {b : ℝ} (N : TestAct s.V b I J w)

lemma tag_run (o : Readout s.S n) (a z) :
    (s.tag o D).f ((s.run N n D a).f z) =
      (N.capAct (s.g.over_cap_piece o.F o.σ n D) a).f ((s.tag o D).f z) := by
  have hp := s.pass N n D
  have hc : Commute (s.run N n D a) (s.g.badges o.F o.r o.s n D) :=
    (hp.left ..).mul_right (hp.right ..)
  have hc : (s.g.badges o.F o.r o.s n D).f ((s.run N n D a).f z) =
      (s.run N n D a).f ((s.g.badges o.F o.r o.s n D).f z) :=
    DFunLike.congr_fun (congrArg Hom.f hc.symm.eq) z
  simp only [tag,Venue.PairGood.tag, Hom.comp_f, LinearMap.comp_apply,hc]
  exact N.cap_natural _ _ (s.V.piece_capTo s.g.sash.nonneg o.F o.σ n D) a _

lemma central_run (n D a) : s.Central (s.run N n D a) where
  x _ := ((s.pass N n D).left ..).symm
  y _ := ((s.pass N n D).right ..).symm
  same _ _ _ h := by rw [Same,tag_run,tag_run,h]

lemma same_run (o : Readout s.S n) (u v : N.A)
    (h : (p : N.T.S)^n ∣ N.T.mask o.zone * (N.T.loc u - N.T.loc v))
    (z : s.V.cap n D) :
    s.Same o ((s.run N n D u).f z) ((s.run N n D v).f z) := by
  have guard : s.V.Tagged n {s.V.pc o.F o.σ} o.F o.σ :=
    (W.F n).guard_mem (Set.mem_singleton _) (seam_nonneg (s.g.sash.piece ..).nonneg)
  have hr := N.capReads (s.g.over_cap_piece o.F o.σ n D) guard
  rw [Same, tag_run, tag_run, tag, s.g.tag_swap _ _ _ _ _ (s.part o.F o.σ)]
  have eq := hr.eq o.r o.s o.zone (fun _ => o.mem_zone.mpr) h
  exact DFunLike.congr_fun (congrArg Hom.f eq) _

lemma verify (o : Readout s.S n) {ax cx ay cy}
    (fr : s.Frozen I J ax cx ay cy)
    {c : N.A} {M : Matrix ι ι N.A} (q : s.S.Quotes N.T w ax cx ay cy c M)
    (i j) (z : s.V.cap n D) :
    s.Same o ((s.zine n D).due.f ((s.run N n D (M i j)).f z))
      (((s.zine n D).amount o.L i j).f ((s.run N n D c).f z)) := by
  have h := s.same_run N o _ _ (debt s.good q o i j) z
  have m := s.models (s.pass N n D) fr
  rw [m.due, m.amount] at h
  exact h

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
