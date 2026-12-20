module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.Mix.Word
import OAI.NumberTheory.BSD.RADCOM.Mix.Lift
import OAI.NumberTheory.BSD.RADCOM.Mix.Algebra
import OAI.NumberTheory.BSD.RADCOM.Mix.TensorAction

/-!
# Construction from seed
-/

namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable [Coh.MarkerAPI] [Tower.BaseMultAPI] [Pen.Laws]

lemma Interpolated.core {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] {a : ℕ}
    (M : Mix T W a) [M.Interpolated] : M.Core where
  pen_marker {b} hb he := by
    simpa only [show b.front = b from Frame.ext rfl he.symm] using M.pen_front hb
  mult_marker := Interpolated.marker M
  mult_baseMult := Interpolated.baseMult M
  integral := Interpolated.cost
  mult_congr := Interpolated.congr M
  mult_one := Interpolated.one M
  mult_mul := Interpolated.mul M
  mult_zero := Interpolated.zero M
  mult_add := Interpolated.add M
  mult_natural := M.gm_mult
  mult_tensor := Interpolated.tensor M

public theorem construction [Pen.WordService] : Construction where
  extend A h := by
    obtain ⟨M,_,e⟩ := h.exists_preliminary
    obtain ⟨N,eq,_⟩ := Lift.interpolate M
    exact ⟨N, Interpolated.core N, eq.symm ▸ e⟩

end OAI.NumberTheory.BSD.RADCOM.Mix
