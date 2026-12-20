module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelService
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear

/-!
# Calibration on profile pixels at matched cones

The starting calibration concerns only a unary matched pair (and identical labels).
Here we transfer it to the cones actually used in translation: the full simultaneous
matching, with offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Sheet Cones
open scoped Quaternion

/-- Fixed vertical markers, reference calibration, profiles and test parameters. -/
structure Bank where
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  [bridge : T.Bridge]
  W : Coh
  [coords : W.Coords]
  [complete : W.TorComplete]
  Ps : GoodSet
  [regular : W.RRegular Ps]
  G : QGroup
  y : Finset ℕ
  K : ℝ
  v : PhaseV T W Ps G
  Y : Tests T W.N
  good (p) : p ∈ Ps → T.E.Good p
  valid : v.Valid y 1 K
  masks : v.Masks y
  tests : Y.Good
  cal : v.Calibration Y y 1
  B : Box
  w : ℝ
  f : Profile G
  g : Profile G
  le : f ≤ g
  le_top : g ≤ B.profile
  e : ℝ
  L : ℝ
  nonneg : 0 ≤ e
  slope : B.nuHi ≤ L

attribute [scoped instance] Bank.laws Bank.levels Bank.bridge Bank.coords Bank.complete
    Bank.regular

/-- Phase approximation on the pixel. -/
def Bank.Close (b : Bank) (q : ℍ) (ε : ℝ) : Prop :=
  ∀ z, b.f z < b.g z → ‖z.s - q‖ ≤ ε

structure Target (b : Bank) where
  z : Finset ℕ
  p : Pairing b.T.E.dyadic
  room : VMark.Room .E b.y z
  valid : p.Valid b.y z
  signed : p.Signed

namespace Target

variable {b : Bank} (x : Target b)

abbrev axes := b.y ∪ x.z
abbrev ev := Event.coneConst x.p.s b.e b.L
abbrev tail := x.ev.tail x.axes b.B x.p
abbrev F := (b.v.eventSlot x.z b.B b.w x.p x.ev).gen

abbrev X := b.v.eventKer x.z b.B b.w x.p x.ev
abbrev pre := b.v.preKer x.z b.B b.w
abbrev l := x.pre b.f
abbrev r := x.pre b.g

abbrev rank := rk x.X x.l x.r
abbrev H := gram x.F b.Y.g x.X x.l x.r
abbrev layer := Calibration.layer x.F b.Y.g x.l x.r

structure Pair (i j : ℕ) : Prop where
  mem : i ∈ x.p.s
  mate : x.p.j i = j

structure Spot (a : HMat ℕ) : Prop where
  dp : a.DP x.axes
  legal : x.ev.Legal b.B x.p a

structure Law : Prop where
  fine : x.F.Fine
  supp : x.F.supp = x.axes
  dom : x.F.dom = x.tail
  pixel : Pixel x.F x.X x.l x.r
  homogeneous {a i j} : x.Pair i j → x.Spot a →
    x.rank a = a.diagonal i * (x.H a).diagonal i + a.diagonal j * (x.H a).diagonal j
  bound {a i j q ε} : x.Pair i j → x.Spot a → j % 8 = 0 →
    (∃ t, ∀ g, x.p.tag i g = g + t) →
    b.Close q ε →
    Conservation.deficit (x.H a) i j q ≤ ε ^ 2 * (x.layer a).diagonal j

end Target
end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
