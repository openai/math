module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

abbrev Index := Bool × Bool
def sign (i : Bool) : ℝ := if i then 1 else -1

variable {L : Type*} [RankLat L]

structure Regular (b : Deg L ℝ) : Prop where
  full : b.Full
  mono {x y} : b.Reg x → b.Reg y → x ≤ y → b.deg x ≤ b.deg y
  full_neg : (b.map (-·)).Full
  closed : IsClosed {x | b.Reg x}
  continuous : ContinuousOn b.deg {x | b.Reg x}

structure Exposed (b d : Deg L ℝ) (i : Bool) : Prop where
  reg {x} : b.Reg x → d.Reg x
  agree {x} : b.Reg x → d.deg x = sign i * b.deg x
  max {x c} : b.Reg x → 0 ≤ c → ∀ t, ∃ y, b.Reg y ∧
    ∀ z, d.Reg z →
      (d.charge (indic x) c).score t z ≤ (d.charge (indic x) c).score t y

noncomputable def prod {B : Blocks} {v : Dims B} (D : Index → Deg L (Form v)) :
    Deg (RProd fun _ : Index => L) (Form v) :=
  Deg.wprod _ D

structure Quartet (b : Deg L ℝ) {B : Blocks} {v : Dims B}
    (D : Index → Deg L (Form v)) (X Y : Form v) : Prop where
  base i : (D i).EBase
  xpos : 0 ≤ X
  ypos : 0 ≤ Y
  first i : Exposed b ((D i).test X) i.1
  second i : Exposed b ((D i).test Y) i.2
  good : (∀ i, ((D i).test (X + Y)).Small) → (prod D).EIGood 0

def Four (b : Deg L ℝ) : Prop :=
  ∃ (B : Blocks) (v : Dims B) (D : Index → Deg L (Form v)) (X Y : Form v),
    Quartet b D X Y

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] {W : C.Ob}

structure Resolution (b : Deg W.Lat ℝ) (J : Label W.End ℝ) : Prop where
  integrable : Integrable id J.law
  event E : ∃ x, (x : W.Lat).val = J.cut E ∧ b.Reg x
  stable {x} : b.Reg x → J.Stable x
  integral {x} : b.Reg x → b.deg x = ∫ y, y ∂(J.sub x).law

class Theorem : Prop where
  resolve {C : Sheet} [C.Ab] [C.Length] [C.Complete] {W : C.Ob}
    {b : Deg W.Lat ℝ} : Regular b →
    (∀ {x y} [Fact (x ≤ y)], b.Reg x → b.Reg y → Four (b.interval x y)) →
    ∃ J, Resolution b J

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
