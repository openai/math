module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.NomMetric
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge

variable {S T : Space}

/-- Restriction of gauge along equivariant embedding. -/
def comp (h : T.Gauge) (f : S.NomEmb T) : S.Gauge where
  toHeight := h.toHeight.comp f
  lsc := by
    intro a
    exact (h.lsc a).comp f.continuous
  val_smul := by simp
  rect_le p q hpq := by
    simpa using h.rect_le (f p) (f q) (by simpa)
  corect_le {a b} p q hpq := by
    have e (c) : T.len (⊤ : T.pred c) = S.len (⊤ : S.pred c) := by simpa using f.len_app (⊤ : S.pred c)
    simpa [e] using h.corect_le (f p) (f q) (by simpa)

@[simp] theorem comp_val (h : T.Gauge) (f : S.NomEmb T) {a} (p : S.pred a) :
    h.comp f p = h (f p) := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge
