module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotSolver

/-!
# Slot interface errors over the whole window

In `Tie` we want **exact** connections (not just equal up to the
seminorm), as in raw deployment. `TieError` is an estimate, for
applying stability.

`Calibration.stableAfter`: tightening on chains of slot inputs
with small tie errors, by transposing and applying epoch stability.
For long chords in the comparison of histories (V §§11–12).
-/

open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.RawSlot

variable {w m : ℕ} {C : Type} (s : RawSlot w m C)

@[expose] public section

/-- Exact matching over the shared interface (parent slot x to child y). -/
structure Tie (x y : s.Row) : Prop where
  k : y.1.k = (s.supply x).k
  j : x.1.j = (s.supply y).j
  b : y.1.b = (s.supply x).b

/-- Error at most δ in those equations. -/
structure TieError (δ : ℝ) (x y : s.Row) : Prop where
  k : ‖y.1.k - (s.supply x).k‖ ≤ δ
  j : ‖x.1.j - (s.supply y).j‖ ≤ δ
  b : ‖y.1.b - (s.supply x).b‖ ≤ δ

/-- Tolerance δ on each shared interface suffices to tighten
the port bound on any chain, after waiting for n slots. -/
def StableAfter (R δ : ℝ) (n : ℕ) : Prop :=
  ∀ x : ℕ → s.Row, (∀ b, ‖(x b).1‖ ≤ R) → (∀ b, s.TieError δ (x b) (x (b + 1))) →
    ∀ b ≥ n, ‖(x b).1‖ ≤ R / 100

end

variable {s} {r : ℝ}

public theorem Script.tie {cs} (h : s.Script cs r) (ca : s.Causal) (b : ℕ) :
    s.Tie (s.rows cs b) (s.rows cs (b + 1 : ℕ)) where
  k := by
    funext a
    simpa [← sub_sub] using h.k ca (b + 1 + a.val) a
  j := by
    funext a
    simpa [← sub_sub] using h.j ca (b + 1 + a.val) a
  b := by simpa using h.b ca (b + 1)

/-! ## Stability after waiting -/

open SlotShape

variable (ep : ℤ → s.Row) {R δ : ℝ}

/-- After a full window, epoch residuals are small. -/
lemma near (ca : s.Causal)
    (h : ∀ b ≥ 0, s.TieError δ (s.slots ep b) (s.slots ep (b + 1)))
    (e : ℤ) (he : w + 1 ≤ e) :
    dist (ep e).1 (s.give (through ep e)) ≤ δ := by
  have tie (a : Fin (w + 1)) :
      s.TieError δ (s.slots ep (e - (a.val + 1 : ℕ))) (s.slots ep (e - a.val)) := by
    rw [show e - a.val = e - (a.val + 1 : ℕ) + 1 by omega]
    exact h _ (by omega)
  rw [due ep ca, dist_eq_norm, ZPort.norm_le]
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · have := pi_norm_le_iff_of_nonempty _ |>.mp (tie a).k a
    rw [Pi.sub_apply, slots_k] at this
    exact this
  · have := pi_norm_le_iff_of_nonempty _ |>.mp (tie a).j a
    rw [Pi.sub_apply, slots_j] at this
    exact this
  · have := (tie 0).b
    rw [Fin.val_zero, Nat.cast_zero, sub_zero] at this
    exact this

lemma Bounds.stableAfter {η L} (bd : s.Bounds R δ η L) (ca : s.Causal) :
    s.StableAfter R δ (L + (w + 1)) := by
  intro x small tie b hb
  -- Extend to the left and put in epoch coordinates.
  obtain ⟨ep, rows⟩ := s.surj_slots (fun z => x z.toNat)
  have norm := norm_ep ep (by rw [rows]; exact fun _ => small _)
  have res := near ep ca (by
    rw [rows]
    intro z hz
    simpa [Int.toNat_add hz] using tie z.toNat)
  -- Epoch tightening suffices from b onward.
  suffices h : ∀ e : ℤ, b ≤ e → ‖(ep e).1‖ ≤ R / 100 by
    simpa [rows] using norm_slots ep b h
  intro e he
  have : ep e = through ep e 0 := by simp [through]
  rw [this]
  refine bd.interior _ (fun j => norm _) fun j hj => ?_
  have shift : (fun i => through ep e (i + j)) = through ep (e - j) :=
    funext fun _ => congrArg ep (by omega)
  rw [shift]
  exact res _ (by omega)

end OAI.MathematicalPhysics.NavierStokes.StableCascade.RawSlot

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFamily
open Analysis.AsymptoticField

variable [Scale] {w : ℕ} {K J B : Type}
  [NormedAddCommGroup K] [NormedAddCommGroup J] [NormedAddCommGroup B]
  [IsUltrametricDist (ZPort w K J B)]
  {F : SlotFamily w} {enc : F.Ports → ZPort w K J B → Prop}
  {r : ℝ} {S : ZPort w K J B → ZPort w K J B}

public theorem Calibration.stableAfter (h : F.Calibration enc S r) :
    Ev i, (F.slot i).Causal →
      (F.slot i).StableAfter (scalePower (-r) i) (scalePower (-3 * r / 2) i) (i + (w + 1)) :=
  h.certified.mono fun _ ⟨_, bd⟩ => bd.stableAfter

end OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFamily
