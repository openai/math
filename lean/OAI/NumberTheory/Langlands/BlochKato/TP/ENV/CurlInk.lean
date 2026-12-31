module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wingspan
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing.WingInk

/-!
# Wing crossing formula in terms of Ink
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF

theorem curl_lens {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {K : Kit p I} {W : K.Wing} (w : W.Sound.{0})
    {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
    (res : ∀ v, ρ ((base p).galMap v) = K.ρ v)
    (g h : AbsGal ℚ) :
    curl W ρ g h = ρ g * (W.ink ρ).lens g h := by
  let a := speaker p g
  let z := a * (speaker p h)⁻¹
  have k : W.cocycle (a⁻¹ * z) = K.ρ a⁻¹ * W.cocycle z + W.cocycle a⁻¹ := by
    rw [Kit.Wing.cocycle, map_mul,w.ρ,w.ρ,Matrix.fromBlocks_multiply]
    simp
  have l : (W.ink ρ).lens g h = K.ρ a⁻¹ * W.cocycle z := by
    rw [show a⁻¹ * z = (speaker p h)⁻¹ by simp [z]] at k
    exact sub_eq_iff_eq_add.mpr k
  rw [l,← Matrix.mul_assoc,← res,← map_mul,map_inv]
  simp [curl,a,z,galMap_speaker,side]

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
