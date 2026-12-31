module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.ChannelTable

/-!
# From sigma-wrapped pins to circuits
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Tunes

open Matrix Filter

variable {K I : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {D : Hub} {P : Pattern C D} {U : UFrame I} {k : I → ℕ}
    {pick : ∀ i, ℂ → D.W (k i)} {L : LegList C k}
    {F : P.Channels U k}
    (h : Tunes P U k pick L F)
    {g : ∀ i, C.A (k i)} {z : TimeGroup C.base.G}
    (m : L g z)

include h m

lemma sigma_col
    (c : ∀ i, (Σ r, Sq (P.n r)) → D.W (k i))
    (w : (Σ r, Sq (P.n r)) → ℂ)
    (hc : ∀ r, ∃ b : D.R,
      (∀ᶠ i in U.f, ∀ a t, c i ⟨r,a,t⟩ = D.red (k i) b * (P.τ r).V (k i) (g i) a t) ∧
      ∀ a t, w ⟨r,a,t⟩ = D.active b * (P.τ r).U z a t) :
    F (P.stamp .source 1) (Stack.sigma fun r => P.stamp (.c r P.j₀) 1)
      (fun i => replicateCol (Sq 1) (c i)) (replicateCol (Sq 1) w) := by
  rw [F.row_blocks]
  intro _ e
  obtain ⟨r, a, ha, rfl⟩ := Stack.mem_sigma.mp e
  obtain rfl := (Stack.mem_single ..).mp ha
  obtain ⟨b, hb, hw⟩ := hc r
  have f := F.mul (h.fixed (.c r P.j₀) 1 1 b)
    (F.mul (h.op m r P.j₀ 1 1) (h.base.column r))
  refine F.congr f ?_ ?_
  · filter_upwards [hb] with i hi
    rw [smul_mul, Matrix.one_mul, ← colPin_mul, Matrix.mul_one]
    ext ⟨a, t⟩
    exact (hi a t).symm
  · rw [smul_mul, Matrix.one_mul, ← colPin_mul, Matrix.mul_one]
    ext ⟨a, t⟩
    exact (hw a t).symm

lemma sigma_row
    (c : ∀ i, (Σ r, Sq (P.n r)) → D.W (k i))
    (w : (Σ r, Sq (P.n r)) → ℂ)
    (hc : ∀ r, ∃ b : D.R,
      (∀ᶠ i in U.f, ∀ a t, c i ⟨r,a,t⟩ = D.red (k i) b * (P.τ r).V (k i) (g i)⁻¹ t a) ∧
      ∀ a t, w ⟨r,a,t⟩ = D.active b * (P.τ r).U z⁻¹ t a) :
    F (Stack.sigma fun r => P.stamp (.c r P.j₀) 1) (P.stamp .target 1)
      (fun i => replicateRow (Sq 1) (P.wr P.j₀ (g i) • c i))
      (replicateRow (Sq 1) (P.glow P.j₀ z • w)) := by
  rw [F.col_blocks]
  intro _ e
  obtain ⟨r, a, ha, rfl⟩ := Stack.mem_sigma.mp e
  obtain rfl := (Stack.mem_single ..).mp ha
  obtain ⟨b, hb, hw⟩ := hc r
  have f := F.mul (h.fixed .target 1 1 b) ((h.leg m).row r P.j₀)
  refine F.congr f ?_ ?_
  · filter_upwards [hb] with i hi
    rw [smul_mul, Matrix.one_mul, smul_comm]
    ext j ⟨a, t⟩
    exact congrArg (_ * ·) (hi a t).symm
  · rw [smul_mul, Matrix.one_mul, smul_comm]
    ext j ⟨a, t⟩
    exact congrArg (_ * ·) (hw a t).symm

end OAI.NumberTheory.Langlands.BlochKato.Cal.Tunes
