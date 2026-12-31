module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Adj.Relate
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul

/-!
# Ethicality from adjugate equations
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

private lemma inv_mat (v : ι → s.V.cap n D) (i : ι) :
    matVec (s.zine n D).U (matVec ((s.S.P s.ay).map (s.Y n D)) v) i =
      (s.zine n D).B.f (v i) := by
  change matVec ((s.S.U s.ay).map (s.Y n D)) _ i =
    (s.Y n D (s.S.B s.ay)).f _
  rw [← action_mul_matVec,s.good.U_mul_P,← action_matVec,Matrix.map_one (s.Y n D)
    (map_zero _) (map_one _),one_matVec]

lemma bill_sum (o : Readout s.S n)
    (u v : ι → s.V.cap n D)
    (hu : ∀ i, matVec ((s.S.P s.ay).map (s.Y n D)) u i = (s.zine n D).y.f (v i))
    (i) :
    (∑ j, ((s.zine n D).amount o.L i j).f (v j)) =
      (s.zine n D).B.f (matVec (s.zine n D).P (matVec (Ledger.text o.L) u) i) := by
  let t := s.zine n D
  change matVec (t.page o.L) (fun j => t.y.f (v j)) i = _
  rw [← funext hu, Ledger.page, mul_matVec,mul_matVec]
  have cp i j : Commute (t.P i j) t.B := s.g.cap_comm ..
  have ct i j : Commute (Ledger.text o.L i j) t.B := Commute.intCast_left ..
  exact matVec_congr t.B t.B cp (matVec_congr t.B t.B ct (s.inv_mat u)) i

variable (M : Matrix ι ι s.Map) (hk : ∀ i j, s.Adj i j s.up (M i j))
include hk

lemma ethical (o : Readout s.S n) (h : s.d' ≤ D)
    (u : ι → s.V.cap n D) (v : ι → s.V.cap n s.d)
    (hu : ∀ i, matVec ((s.S.P s.ay).map (s.Y n D)) u i =
      (s.zine n D).y.f ((s.V.up n (s.le.trans h)).f (v i))) (i) :
    s.Same o (matVec (s.zine n D).P (matVec (Ledger.text o.L) u) i)
      ((s.zine n D).x.f ((s.V.up n h).f (matVec (M.map (·.f n)) v i))) := by
  apply s.cancel_B o
  rw [← s.bill_sum o u _ hu]
  simp only [Same, matVec_apply, Matrix.map_apply, map_sum]
  exact Finset.sum_congr rfl (fun j _ => ((@hk i j).high o h (v j)).symm)

lemma hop : s.S.Hop s.V s.ax s.cx s.ay s.cy M where
  le := s.le
  comm_left i j := (@hk i j).commute_x
  comm_right _ i j := (@hk i j).commute_y
  ethical _ _ _ _ h F σ r t L lab :=
    s.ethical M hk ⟨F,σ,r,t,L,lab⟩ h
  formula N _ _ _ _ _ ax cx ay cy _ _ q i j :=
    (@hk i j).formula N ⟨ax,cx,ay,cy⟩ q

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
