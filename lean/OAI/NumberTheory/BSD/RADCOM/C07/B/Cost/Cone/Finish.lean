module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Arrows
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Cone-cost theorem

The case of a single offset uses horizontal simplex cost
and the general case with unit spectator.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof

open Sheet

private theorem paired_unit {W : Coh} [W.Core] {Λ : Type} [Add Λ] (l : Loom W Λ)
    (B : Box) (w : ℝ) (I : Finset ℕ) (j : ℕ → ℕ)
    (τ : ℕ → Λ) (t L : ℝ) :
    l.pairedTest B w I j 1 {()} (fun _ => τ) (fun _ => ⊥) t L =
      (l.net B w).cone B (.offset I j τ) (.const I t L) := by
  rw [Loom.pairedTest]
  rw [fmeet_singleton, Ob.cross_unit_right, mul_one]
  refine inf_eq_left.mpr ?_
  unfold Net.cone Net.span
  exact csInf_le (by bddDefault) (Set.mem_insert _ _)

public theorem provide
    [SlotTheory] [SpectralSwitch.{0}] [Coh.MarkerAPI] [Coh.HJetAPI]
    [PacketRF.RetrofitTheory] [LoomTheory] [PairedThm.{0, 1}] [Coh.FeeTheory] [JetLaw] :
    CostTheory := by
  constructor
  · intro W _ _ _ Ps _ E good q y c K full G retro I z j B A A' C L T N prm
      M neutral ι s τ U cuts F nn fee
    exact Case.result
      (⟨y, c, K, q, G, I, z, j, B, A, A', C, L, T, N, M, s, τ, U, F,
          good, full, retro, prm, neutral, cuts, nn, fee⟩ :
        Case W Ps E ι)
  · intro W _ _ _ Ps _ E good q y c K full G retro I z j B A A' C L T N prm τ
    let F := horizontalFee E C z τ
    let k : Case W Ps E Unit :=
      ⟨y, c, K, q, G, I, z, j, B, A, A', C, L, T, N, 1, {()}, fun _ => τ,
        fun _ => ⊥, F, good, full, retro, prm,
        W.neutral_one, fun _ _ => (fee_bot W.neutral_one le_rfl).reg,
        horizontalFee_nn prm.horiz _, by
          intro t _
          rw [mul_one, W.η.ob_one, Loom.horizontalTest, Ob.horizontalTest_unit]
          exact simplexFee W prm.horiz prm.axes τ t⟩
    let X := (G A).S B B.mass * W.horiz E C
    have h : W.MeanFee T (X * 1)
        (fun t => (q.loom E .E A C).pairedTest B B.mass I j (W.η.ob 1)
          {()} (fun _ => τ) (fun _ => ⊥) t L)
        (costBound K I B A A' T N F * W.r (X * 1)) := k.result
    simp only [mul_one, W.η.ob_one, paired_unit] at h
    exact h

end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof
