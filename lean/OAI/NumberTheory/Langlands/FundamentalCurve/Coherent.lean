module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# Vertical jets and their integral extension (AJ:integral)

The generic assertions mostly use the existing
Window statement `HaveVertical`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Vertical Tower
open scoped Ac

namespace AJ

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    (A : T.Atlas) [A.Valid]

open Filter Topology in
/-- Supplements to `HaveVertical`. All positions lifted. -/
structure VerticalMore (y : ι) (L : T.Level) : Prop where
  stage {X} {x : (T.prod ι).pred X} (hx : (T.stages fun _ => L).mem x)
      (w : NNReal) :
    (T.stages fun _ => L).mem (A.sections y w.property x) ∧
      (T.const y).mem (A.sections y w.property x)
  mono (w : NNReal) (X) : Monotone (A.sections y w.property (X := X))
  clear {X} {x : (T.prod ι).pred X} (hx : (T.const y).mem x)
      (w : NNReal) :
    A.sections y w.property x = (T.prod ι).ten.cyl (A.tapeWire w) x
  exhaust {X} (x : (T.prod ι).pred X) (hx : T.d y x ≠ ⊥)
      {a b : Profile T.K} (hab : a ≤ b) :
    let j := A.vertical y
    Tendsto (fun w => dist (j.gCut w a b x)
        ((A.sections y w.property x ⊓ j.den w a X) ⊔ j.den w b X)) atTop (𝓝 0)
  dense {X} {u x v : (T.prod ι).pred X} (hx : (T.stages fun _ => L).mem x)
      (hu : (T.stages fun _ => L).mem u) (hv : (T.stages fun _ => L).mem v)
      (cu : (T.const y).mem u) (cv : (T.const y).mem v)
      (hux : u ≤ x) (hxv : x ≤ v) (ε : ℝ) (hε : 0 < ε) :
    ∃ t, (T.stages fun _ => L).mem t ∧ u ≤ t ∧ t ≤ v ∧ T.d y t ≠ ⊥ ∧ dist x t < ε

variable (S : Scene y L .bare)

/-- Slots to which we apply the integral theorem. -/
structure Date (A : T.Atlas) (L : T.Level) (w : NNReal) where
  f : Profile L.K
  broad : f.mass < w
  regular : (A.proj L).Regular f
  lsc : ∃ g : Profile L.K, dist f g = 0 ∧ LowerSemicontinuous g.toFun

abbrev batch (V : S.R.Bundle) : AF B.R.N S.R.B :=
  S.F.toAF.seq (tRight V.inB)

section
variable {A} {w u : NNReal}

def Lower {R : Arith} (V : R.Bundle) (x : V.Cut) (h : ℝ) : Prop :=
  ∃ u ≤ x, V.Clear u ∧
    ∀ z, V.sat u ≤ z → z ≤ V.sat x →
      R.deg z.obj + h * R.rk z.obj ≤ R.deg (V.sat x).obj + h * R.rk (V.sat x).obj

structure Slot (d : Date A L w) where
  V : S.R.Bundle
  π : Mor (S.bundle (A.tapeWire w)).obj V.obj
  J : BasedAddMap S.F.toAF (batch S V)
  /-- Projection formula, horizontal on the left. -/
  pf (H : S.seat.H) (E : S.R.C) :
    IsoA (J.c (S.seat.i H ⊗ₒ E)) (S.seat.i H ⊗ₒ J.c E)

namespace Slot

variable {S} {d : Date A L w} (j : Slot S d)

/-- Tape evaluation. -/
def ev (X) : Mor (S.bundle (X ⊗ₒ A.tapeWire w)).obj
    ((batch S j.V).bundle X).obj :=
  S.R.obj.map (S.F.mul _ _).inv ≫ₐ (S.bundle X).obj ◁ₐ j.π

structure Good : Prop where
  epic : j.π.Epic
  kernel : ∃ k,
    S.see k = A.kernel y w.property (d.f.pull L.proj) ∧
    (S.bundle (A.tapeWire w)).Rational k ∧
    j.π.ker = (S.bundle (A.tapeWire w)).sat k
  rank (E) : S.R.rk (j.J.c E) = d.f.mass * S.R.rk E
  degree (E) : S.R.deg (j.J.c E) =
    S.R.rk E * j.V.deg + d.f.moment * S.R.deg E
  /-- Generic jet read via slot, lifted to the tape. -/
  read {X} (x : (S.bundle X).Cut) :
    let f := (S.bundle (X ⊗ₒ A.tapeWire w)).map ((batch S j.V).bundle X) (j.ev X)
    S.see (f.pull (j.J.cut x)) =
      A.jet y w (d.f.pull L.proj) (S.see x)
  sections {X} {x : (S.bundle X).Cut} (hx : (S.bundle X).Rational x) :
    let W := S.bundle (X ⊗ₒ A.tapeWire w)
    ∃ g : W.Cut, S.see g = A.sections y w.property (S.see x) ∧
      W.Clear g ∧
      (j.ev X).push (W.sat g) ≤ j.J.sub ((S.bundle X).sat x) ∧
      ∀ h, 0 ≤ h → Lower (S.bundle X) x h → d.f.mass + h < w →
        (j.ev X).push (W.sat g) = j.J.sub ((S.bundle X).sat x)
  natural {H K} (f : Mor H K) {E E'} (g : Mor E E') :
    j.J.c.map (S.seat.i.map f ⊗ₐ g) ≫ₐ (j.pf K E').hom =
      (j.pf H E).hom ≫ₐ S.seat.i.map f ⊗ₐ j.J.c.map g
  canonical (X Y) :
    let h := (S.bundle X).obj
    let e := (S.bundle Y).obj
    let c := (S.seat.ciso X).hom
    let m := S.R.obj.iso (S.F.mul X Y)
    (j.pf _ e).hom ≫ₐ c ⊗ₐ (j.J.ciso Y).hom =
      j.J.c.map (c ▷ₐ e ≫ₐ m.hom) ≫ₐ (j.J.ciso _).hom ≫ₐ
        m.inv ▷ₐ j.V.obj ≫ₐ (tAssoc h e j.V.obj).hom

end Slot

section
variable {S} {a : Date A L w} {c : Date A L u}

def Date.Earlier (a b : Date A L w) : Prop :=
  a.f.toFun ≤ᵐ[TimeGroup.kappa L.K] b.f.toFun

def Date.Narrower (a : Date A L w) (c : Date A L u) : Prop :=
  w ≤ u ∧ a.f = c.f

structure Between (j : Slot S a) (k : Slot S c)
    (r : Mor (A.tapeWire w) (A.tapeWire u)) where
  map : AT j.J.c k.J.c
  base : Mor j.V.obj k.V.obj
  lift : j.π ≫ₐ base = S.R.obj.map (S.F.map r) ≫ₐ k.π
  fits (X) :
    map.app (S.bundle X).obj ≫ₐ (k.J.ciso X).hom =
    (j.J.ciso X).hom ≫ₐ (S.bundle X).obj ◁ₐ base
  pf (H E) :
    map.app _ ≫ₐ (k.pf H E).hom =
    (j.pf H E).hom ≫ₐ S.seat.i H ◁ₐ map.app E

variable {b : Date A L w}

/-- Kernel grade. -/
structure Grade (j : Slot S a) (k : Slot S b) (h : a.Earlier b) where
  restrict : Between k j (aid _)
  J : AF S.R.C S.R.C
  incl : AT J k.J.c
  exact : J.Exact
  epic : restrict.base.Epic
  short (E) : ShortExactA (incl.app E) (restrict.map.app E)
  rank (E) : S.R.rk (J E) = (b.f - a.f).mass * S.R.rk E
  degree (E) : S.R.deg (J E) =
    S.R.rk E * S.R.deg restrict.base.ker.obj + (b.f - a.f).moment * S.R.deg E

end

end

structure Series where
  slot {w} (a : Date A L w) : Slot S a
  good {w} (a : Date A L w) : (slot a).Good
  shift (p) {w u} {a : Date A L w} {c : Date A L u} (h : Date.Narrower a c) :
    Between (slot a) (slot c) (A.rad p _ _)
  grade {w} {a b : Date A L w} (h : Date.Earlier a b) : Grade (slot a) (slot b) h
  /-- Wire detection for compatibility diagrams. -/
  rigid {w u} {a : Date A L w} {b : Date A L u} (g h : AT (slot a).J.c (slot b).J.c) :
    (∀ X, g.app (S.bundle X).obj = h.app (S.bundle X).obj) → g = h
  shift_grade (p) {w u} {a b : Date A L w} {c d : Date A L u}
      (h : Date.Earlier a b) (k : Date.Earlier c d)
      (hac : Date.Narrower a c) (hbd : Date.Narrower b d) :
    (∀ E, (shift p hbd).map.app E ≫ₐ (grade k).restrict.map.app E =
      (grade h).restrict.map.app E ≫ₐ (shift p hac).map.app E) ∧
    ∃ g : AT (grade h).J (grade k).J, ∀ E,
      (grade h).incl.app E ≫ₐ (shift p hbd).map.app E =
      g.app E ≫ₐ (grade k).incl.app E

end AJ

class HaveSeries : Prop extends HaveVertical where
  more {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      (A : T.Atlas) [A.Valid] [A.Unit] {ι : Type} [Finite ι] (y : ι)
      (L : T.Level) :
    AJ.VerticalMore A y L
  series {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      (A : T.Atlas) [A.Valid] [A.Unit] {ι : Type} [Finite ι] {y : ι}
      (q : LieQuotient T.K)
      (S : Scene y (Level.lie (T := T) q) .bare) (hs : S.Good) :
    Nonempty (AJ.Series A S)

end OAI.NumberTheory.Langlands.FundamentalCurve
