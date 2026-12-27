module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {F : Level}

namespace Rx

/-- Horizontal regular prescription. -/
structure Reg (F : Level) (P : Rx) : Prop where
  nonneg : 0 ≤ P
  pin : P.x.IsPin
  y : P.y = 0
  reg : P.seam.Regular F
  level : P.AtLevel F

namespace Reg

variable {P Q : Rx}

theorem x (h : P.Reg F) : 0 ≤ P.x := h.nonneg.2.1
theorem mu_nonneg (h : P.Reg F) : 0 ≤ P.mu := Rx.mu_nonneg h.nonneg

theorem zero : Reg F 0 := ⟨le_rfl, by simp, rfl, .zero, .zero⟩

theorem ofSeam {p : Profile} (h : p.Regular F) : (ofSeam p).Reg F :=
  ⟨⟨h.nonneg, le_rfl, le_rfl⟩, by simp, rfl, h, by simpa using h.atLevel⟩

theorem ofX {V : Pole} (hV : 0 ≤ V) (pV : V.IsPin) (lV : V.AtLevel F) :
    (ofX V).Reg F :=
  ⟨⟨le_rfl, hV, le_rfl⟩, pV, rfl, .zero, by simpa using lV⟩

theorem mono (h : P.Reg F) {E : Level} (le : F ≤ E) : P.Reg E :=
  ⟨h.nonneg, h.pin, h.y, h.reg.mono le, h.level.mono le⟩

theorem smul (h : P.Reg F) {r : ℝ} (hr : 0 ≤ r) : (r • P).Reg F :=
  ⟨smul_nonneg hr h.nonneg, h.pin.smul _, by simp [h.y], h.reg.smul hr, h.level.smul _⟩

theorem add (h : P.Reg F) (k : Q.Reg F) : (P + Q).Reg F :=
  ⟨add_nonneg h.nonneg k.nonneg, h.pin.add k.pin, by simp [h.y, k.y],
    h.reg.add k.reg, h.level.add k.level⟩

theorem inf (h : P.Reg F) (k : Q.Reg F) : (P ⊓ Q).Reg F :=
  ⟨le_inf h.nonneg k.nonneg, h.pin.inf k.pin, by simp [h.y, k.y],
    h.reg.inf k.reg, h.level.inf k.level⟩

theorem sup (h : P.Reg F) (k : Q.Reg F) : (P ⊔ Q).Reg F :=
  ⟨h.nonneg.trans le_sup_left, h.pin.sup k.pin, by simp [h.y, k.y],
    h.reg.sup k.reg, h.level.sup k.level⟩

end Reg
end Rx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
