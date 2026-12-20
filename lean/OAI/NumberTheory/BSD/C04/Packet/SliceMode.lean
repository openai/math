module
public import OAI.NumberTheory.BSD.C04.Wall.Slice
public import OAI.NumberTheory.BSD.C04.Packet.Mode

/-!
# Packet modes under slicing
-/

public noncomputable section
namespace OAI.NumberTheory.BSD

variable {ι κ α : Type*} [Finite ι] [Finite κ]

namespace Herm.Slice.Good

variable {s : Herm.Slice ι κ ℚ} {k : ℚ} (hs : s.Good k) (m : PktMode)
include hs

lemma width (A) : m.Width (s.w A) ↔ m.Width A := by
  cases m <;> simp [hs.diag]

lemma modePD (A) : m.PD (s.w A) ↔ m.PD A :=
  ⟨fun h => ⟨(hs.width m _).mp h.width, (hs.pd _).mp h.pd⟩,
   fun h => ⟨(hs.width m _).mpr h.width, (hs.pd _).mpr h.pd⟩⟩

lemma modeDelta (A) : m.delta (s.w A) = k * m.delta A := by
  by_cases h : m.Width A
  · rw [h.delta, ((hs.width m _).mpr h).delta, hs.delta]
  · rw [PktMode.delta_non_width h, mul_zero,
        PktMode.delta_non_width ((hs.width m _).not.mpr h)]

lemma frame {A} {v : α → Col ι} (h : m.Frame A v) :
    m.Frame (s.w A) (fun i => (v i).pad s.e) :=
  ⟨(hs.modePD m _).mpr h.pd,
   (ValidFrame.pad_iff _ (hs.diag A).symm).mpr h.valid,
   fun i => (m.column_pad _).mpr (h.column i)⟩

end Herm.Slice.Good

open ShaFiniteness Stage
variable {s : Herm.Slice ι κ ℚ} {k : ℚ} {m : PktMode}

lemma PktMode.WallOK.slice {C : Stage} {X : Herm κ ℚ → C.Obj} {D : WallAct WallPos.weight X}
    {c : ℝ} (h : m.WallOK D c) (hs : s.Good k) :
    m.WallOK (D.slice s) (c * k) where
  vol A := by rw [h.vol, hs.modeDelta, Rat.cast_mul, mul_assoc]
  cover ha hab A := (WallAct.coverAt_slice hs.toOk ..).mpr
    (h.cover ((m.ray_wall_pad s.e _).mpr ha) ((Wall.pad_alt_pad ..).mpr hab) _)

lemma Herm.Slice.Ok.span_col (hs : s.Ok k) (A) (v : Col ι) :
    (s.w A).span ((v.pad s.e).vec ℚ) = A.span (v.vec ℚ) := by
  have : (v.pad s.e).vec ℚ = vecPad s.e (v.vec ℚ) :=
    eq_vecPad (fun _ => by simp [Col.vec]) (fun _ h => by simp [Col.vec, v.pad_apply_of_notMem _ h])
  rw [this, hs.span]

end OAI.NumberTheory.BSD
