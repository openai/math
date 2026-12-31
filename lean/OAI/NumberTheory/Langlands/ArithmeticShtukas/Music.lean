module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Playbill

/-! # Guests with their music -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Athena

open CategoryTheory.Langlands

variable (W : Athena g) (d : Donor W.T.K)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [TensorMeasured (FG C)]
variable {V : TFun W.B.R.N (FB C)}

structure Music (h : d.p ∉ g.S₀)
    (v : Vocal (W.f.rep.seq V.core) (W.geo d)) (w : W.Welcome d V) : Prop where
  bravo : Bravo d W.f V w.still w.cantata w.mixer d.eval v
  playbill : v.Playbill (W.choir d) w.mixer
  runs : v.Runs (W.choir d)
  invited (S hs) : Bandstand.Invited W.T W.f g S (w.mic v h S hs)

end Athena
namespace Pallas

variable (W : Pallas g)

class Musical : Prop where
  music (d h) : W.Music d h (W.vocal d.p d.eval) (W.welcome d h)

variable [W.Musical] (d : Donor W.T.K) (h : d.p ∉ g.S₀)

theorem music : W.Music d h (W.vocal d.p d.eval) (W.welcome d h) :=
  Musical.music d h

theorem bravo : Bravo d W.f (W.o d h).cast (W.still d h) (W.cantata d h) (W.mixer d h)
    d.eval (W.o d h).vocal := (W.music d h).bravo

theorem playbill : (W.o d h).vocal.Playbill (W.choir d) (W.mixer d h) :=
  (W.music d h).playbill

theorem invited (S hs) : Bandstand.Invited W.T W.f g S (W.mic d h S hs) :=
  (W.music d h).invited S hs

theorem box_subset (S) : W.box S ⊆ Bandstand.crowd W.T W.f g S := by
  rintro _ ⟨d, h, hs⟩
  exact W.invited d h S hs

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
