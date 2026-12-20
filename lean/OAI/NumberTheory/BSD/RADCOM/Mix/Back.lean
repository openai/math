module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.Mix.Basic

/-!
# Shortening in mixed systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- The dual generic fiber. -/
abbrev H (b : Frame a) (Q : HMat ℕ) := W.H (M.obj b Q)

/-- Shortening from Q to Q-d. -/
def short (b : Frame a) (Q d : HMat ℕ) (m : LitMult T.E) : W.G.Back.Arr :=
  (M.mult b Q d m).back

variable [BackAPI]

@[simp] lemma src_short (b Q d m) : (M.short b Q d m).src = M.H b Q := by
  rw [short, Arr.src_back, tgt_mult]; rfl

@[simp] lemma tgt_short (b Q d m) : (M.short b Q d m).tgt = M.H b (Q-d) := by
  rw [short, Arr.tgt_back, src_mult]; rfl

lemma short_on (b Q d m) : M.short b Q d m :ₒ M.H b Q ⟶ M.H b (Q-d) :=
  ⟨M.src_short .., M.tgt_short ..⟩

end OAI.NumberTheory.BSD.RADCOM.Mix
