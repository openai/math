module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# Quote availability at fixed cost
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


open Filter

def Price (S : Shader p ι) (T : ℝ) : Prop :=
  ∀ (I : Gap p) {b}, 0 < b → ∀ (N : Trial p (b/I.slow))
    {w x y z v k}, S.Via w x y z v k → b/I.slow < (p:ℝ)^k →
    ∃ (a : TiltO p) (M : Matrix ι ι N.A), a ≠ 0 ∧ tv a < T*b ∧
      S.Quotes N.T w x y z v (N.T.x (WittVector.teichmuller p a)) M

lemma price (g : S.Good) : ∃ T : ℝ, 0 < T ∧ Price S T := by
  obtain ⟨F,hF⟩ := (eventually_all.mpr (fun i : S.colors => eventually_ico i.val)).exists
  let t := F.toll ⟨p,Fact.out⟩
  have ht : 0 ≤ t := F.toll_nonneg _
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨(3+4*t)*p, by positivity, ?_⟩
  intro I b hb N w x y z v k via hi
  let H := b/I.slow
  have h : 0 < H := div_pos hb I.slow_pos
  obtain ⟨d,hd,jd,kd⟩ := exists_tv_between p h.le (lt_add_of_pos_right _ h)
  obtain ⟨c,hc,jc,kc⟩ := exists_tv_between p (show 0 ≤ 4*H*t by positivity)
    (lt_add_of_pos_right _ h)
  obtain ⟨M,hm⟩ := g.quotes N.T N.sound via (N.clean hi)
    (N.ratio hd jd) (N.mask F (fun U h => hF ⟨U,h⟩) hc jc) (dvd_refl _)
  rw [← map_mul, ← map_mul] at hm
  refine ⟨_,_,mul_ne_zero hd hc,?_,hm⟩
  have hi : H ≤ b*p := calc
    _ ≤ b/(p:ℝ)⁻¹ := div_le_div_of_nonneg_left hb.le (by positivity) I.inv_le_slow
    _ = _ := div_inv_eq_mul ..
  rw [tv_mul hd hc,mul_assoc,mul_comm (p:ℝ)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hi (by positivity))
  linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
