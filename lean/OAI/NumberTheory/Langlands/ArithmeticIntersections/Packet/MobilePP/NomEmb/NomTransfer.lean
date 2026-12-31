module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb

variable {R : Type} [CommRing R] [LinearOrder R] {S T : MobilePP R} (f : S.NomEmb T)

include f

theorem hasLocal (h : T.HasLocal) : S.HasLocal := by
  intro a p
  simpa using h (f p)

theorem hasRectLen (h : T.HasRectLen) : S.HasRectLen := by
  intro a b p q hpq
  have hr := h (f p) (f q) (by simpa)
  rwa [← f.app_rect, f.len_app, f.len_app, f.len_app] at hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
