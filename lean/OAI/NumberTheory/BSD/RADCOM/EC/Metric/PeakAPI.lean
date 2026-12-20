module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.KbI

/-! # Unary peaks at archimedean embeddings (signature) -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.RankCircuits.EC

class PeakAPI : Prop where
  exists_peak (E : Curve) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
    ∀ n : ℕ, 8 ∣ n → ∀ (σ : Emb KB none) (F : NF), kbRootI.val ∈ F →
    ∃ (A B : Matrix (Fin n) (Fin n) KB) (a : Fin n → Pt),
      A * B = 1 ∧
      B * A = 1 ∧
      (∀ i j, A i j ∈ F) ∧
      (∀ i j, B i j ∈ F) ∧
      (∀ i j, σ.av.abs (A i j) ≤ Real.exp (C * Real.sqrt n)) ∧
      (∀ i j, σ.av.abs (B i j) ≤ Real.exp (C * Real.sqrt n)) ∧
      ∀ i (P : E.Point KB),
        (n • E.theta KB).size σ.av (E.bandSec KB n (fun j => A j i)) P.toProj ≤
          10 * Real.exp (-c * n * dist (E.arch σ P) (a i) ^ 2)

end OAI.NumberTheory.BSD.RADCOM
