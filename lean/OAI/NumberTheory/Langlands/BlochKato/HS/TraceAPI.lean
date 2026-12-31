module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Replay

/-! # Public statements: transferring trace bounds -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

class TraceAPI : Prop where
  of_dense {X H : Type} [MetricSpace X] [CompleteSpace X] [CAT0 X]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {D : DegreePair X} {w : X → H} {c : ℝ} {s : Set X} :
    Dense s → D.HasReserve c → Stable D w c → Pays D w c s →
    Trace D w c

  mono {X H : Type} [MetricSpace X] [CompleteSpace X] [CAT0 X]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {D : DegreePair X} {w : X → H} {c c' : ℝ} :
    Trace D w c → c' ≤ c → Trace D w c'

  /-- Also useful with H'=H, L=id. -/
  post {X H H' : Type} [MetricSpace X] [CompleteSpace X] [CAT0 X]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
      {D : DegreePair X} {w : X → H} {w' : X → H'} {c : ℝ}
      (L : H →ₗ[ℝ] H') :
    Trace D w c → (∀ v, ‖L v‖ ≤ ‖v‖) →
    (∀ x ∈ D.dom, ∀ y ∈ D.dom, w' x - w' y = L (w x - w y)) →
    Trace D w' c

  replay {I X H : Type} {Y : I → Type}
      [MetricSpace X] [CompleteSpace X] [CAT0 X]
      [∀ i, MetricSpace (Y i)] [∀ i, CompleteSpace (Y i)] [∀ i, CAT0 (Y i)]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {U : UFrame I} [U.CI] {D : DegreePair X} {F : ∀ i, DegreePair (Y i)}
      (R : Replay U D F) {W : ∀ i, Y i → H} {c : ℝ} :
    R.Ready W c → ∃ w : X → H, R.Playback w W c

end OAI.NumberTheory.Langlands.BlochKato.HS
