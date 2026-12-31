module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Measured
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output.Close

/-!
# From spectral extension to a padding stage
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Pad

theorem Engine.stage {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
    {Good : (A : Type) → [Ring A] → Prop} (eng : Engine Good)
    {A : Chart P} {s : Pad.Script P} {n : ℕ} {b : s.T → Plain (Axes n)}
    (hn : 0 < n) (F : Frame (Axes n) (Local P n)) (width : F.width = A.lw)
    (cofinal : ∀ p, ∃ q, p ≤ F.j q)
    (real : Realizable Good b (s.eqnAt n))
    (up : ∀ O : Output (Frame.plain (Axes n)) b (s.eqnAt n) False,
      O.M.B.Closed → Nonempty (Upgrade F (restrict n ∘ s.charge) O))
    (motion : ∀ O : Output F (restrict n ∘ s.charge) (s.eqnAt n) True, O.Motion) :
    Nonempty (Stage A s n) := by
  have : Nonempty (Axes n) := ⟨.inl ⟨0,hn⟩⟩
  obtain ⟨O⟩ := eng F _ real (Output.upgrade_of_closed up)
  obtain ⟨O',closed⟩ := O.close cofinal
  have v : F.vol = @Chart.localVol _ _ _ _ A n := by funext; simp [Frame.vol,Chart.localVol,width]
  refine ⟨{
    R := O'.X
    reduced := O'.isReduced
    E := O'.E
    B := O'.M.B
    resonates := O'.resonates
    finiteLength := O'.finiteLength cofinal
    volume := v ▸ (motion O').volume
    negative := ?_
    shimmers := O'.shimmers cofinal
    letter := O'.M.actor
    singing := ⟨O'.valid.static,fun t m => O'.actor_fixed m t,O'.valid.actor_mem,O'.valid.solves⟩
    closed := closed
  }⟩
  intro c i h I
  rw [← width] at h
  exact le_bot_iff.mp fun x hx => O'.valid.kill i c h x hx.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
