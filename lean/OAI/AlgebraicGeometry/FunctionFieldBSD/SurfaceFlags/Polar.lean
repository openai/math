module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized

/-! # Polarizations on a panel -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

lemma reg_x_H : P.F.H.Reg P.F.x := by
  rw [← P.surface.hx_eq]
  exact P.F.reg_x

lemma polarized_X : P.F.H.Polarized := P.surface.ample.polarized P.π

lemma polarized_D (m : ℕ) : (P.HD m).Polarized := P.polarized_X.pull (P.ι m)

lemma nonempty_D {m : ℕ} (hm : 0 < m) : Nonempty (P.D m) :=
  ⟨P.pointD hm (.Y, ⟨0, by have := P.surface.two_le; omega⟩)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
