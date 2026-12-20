module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Base
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Focus

/-!
# Crossing test context and vertical interface

A pin is a vertical system set up to test one axis: all other widths
frozen.
We separate out a single-box interaction ("port") supplied by
calibration. It is phrased without any crossings.

The `VerticalTheory` then links two horizontal rails via a shuttle,
using a witness for the two-box phase condition.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet

section
variable [EvalTheory]

structure Setup (T : Tower) (W : Coh) [W.Coords] (P : GoodSet) where
  Y : Tests T W.N
  K : ℝ
  p : Nat.Primes
  d : ℝ
  ω : (W.place p).Ev

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet}

namespace Setup
variable (Γ : Setup T W P)

structure Valid : Prop extends PhaseV.CalibrationInput P Γ.Y Γ.K where
  mem : Γ.p ∈ P
  pos : 0 < Γ.d

structure Run : Prop extends Γ.Valid where
  motor : Motor Γ.d Γ.ω Γ.Y.c

theorem Valid.good_p {Γ : Setup T W P} (h : Γ.Valid) : T.E.Good Γ.p :=
  h.primes .E Γ.p h.mem

abbrev place : W.Place := W.place Γ.p

section
variable [W.RRegular P]

structure Pin (_Γ : Setup T W P) where
  S : Finset ℕ
  v : PhaseV T W P ⊤
  y : ℕ
  D : HMat ℕ
  w : ℝ

namespace Pin
variable {Γ} (s : Γ.Pin)

structure Valid [T.CoreBridge] : Prop extends Γ.Run where
  axes : PhaseV.Axes s.S
  memY : s.y ∈ s.S
  prep : s.v.Prepared s.S Γ.K Γ.Y
  fixed : s.D.DP (s.S.erase s.y)

def vertPen (B : Box) : Pen T W.C :=
  ((s.v.vertical B s.w).red Γ.place Γ.d).slice {s.y} s.D

def cable (B : Box) : Cable T W.C :=
  Cable.fromPen {s.y} (s.vertPen B)

def width (c : Widths) : HMat ℕ :=
  diag {s.y} c + s.D

abbrev phase (c : Widths) : PhaseRF W P ⊤ := s.v.phase (s.width c)

/-- Also the cable object on the positive grid. -/
abbrev obj (B : Box) (c : Widths) : W.C.Ob :=
  Γ.place.red Γ.d ((s.phase c).fam.S B s.w)

def pkt (B : Box) (g : T.E.dyadic) (c : Widths) : W.C.Cut :=
  (s.phase c).fam.specPacket Γ.p Γ.d (s.v.q.axes (s.width c) s.y) B s.w g 1

abbrev proj (B : Box) (g : T.E.dyadic) (c : Widths) : W.C.Arr :=
  (s.obj B c).proj (s.pkt B g c)

abbrev loc (B : Box) (m : Mask) (c : Widths) : W.C.Arr :=
  (s.phase c).loc Γ.p Γ.d B s.w (Z.s ⁻¹' m)

def Lit (B : Box) (a b : Z ⊤) : Prop :=
  ∃ c, Above 0 c ∧ (s.phase c).Witness Γ.ω Γ.d B s.w a b

end Pin
end

/-- High packet label maps to low packet label by Frobenius,
on some zone in focus. -/
structure Adjacent (lo hi : T.E.dyadic → T.E.dyadic) : Prop where
  injective : Function.Injective lo
  sector (j) : ∃ S : Zone Γ.p, Γ.ω.focus ∈ S ∧ S.Sends 1 (hi j) (lo j)

section
variable [T.CoreBridge] [W.RRegular P]

abbrev horiz (z : ℕ) := line T W Γ.p Γ.d z

abbrev hproj (z : ℕ) (g : T.E.dyadic) (c : Widths) : W.C.Arr :=
  ((Γ.horiz z).obj c).proj (hPkt T W Γ.p Γ.d z g c)

structure HasPorts : Prop where
  offer {s : Γ.Pin} (hs : s.Valid) (B : Box) {z : ℕ} (hz : z % 8 = 0) :
    ∀ᶠ b : ℚ in Filter.atTop, ∃ f : Mask → Port T W.C,
      (∀ m, MeasurableSet m → (f m).Valid Γ.place Γ.d b {s.y,z} (s.cable B * Γ.horiz z)) ∧
      SmallCost f Γ.ω Γ.Y.c b {s.y,z} s.y z ∧
      ∀ {c}, Above b c → ∀ {m}, MeasurableSet m → ∀ g,
        ((f m).q c).ker ≤ ((s.proj B g c ⊚ s.loc B m c) * Γ.hproj z g c).ker

structure HasShuttle : Prop where
  get {s : Γ.Pin} (hs : s.Valid) {B : Box} {a b : Z ⊤} (hw : s.Lit B a b)
      {lo hi} (ha : Γ.Adjacent lo hi)
      {x z : ℕ} (hx : x % 8 = 0) (hz : z % 8 = 0)
      {L H : Rail T W.C T.E.dyadic}
      (hl : L.Horizontal Γ.d Γ.ω x lo) (hh : H.Horizontal Γ.d Γ.ω z hi) :
    ∃ S : Shuttle T W.C T.E.dyadic,
      S.Valid Γ.d Γ.ω s.y ∧ S.Visible Γ.ω s.y a.s b.s ∧
      Linked Γ.d Γ.ω Γ.Y.c s.y x S L Prod.fst ∧
      Linked Γ.d Γ.ω Γ.Y.c s.y z S H Prod.snd

end
end Setup
end

class PriceTheory [EvalTheory] : Prop where
  setup {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] (Γ : Setup T W P) :
    Γ.HasPorts

class VerticalTheory [EvalTheory] : Prop where
  setup {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] (Γ : Setup T W P) :
    Γ.HasPorts → Γ.HasShuttle

class MotorTheory [EvalTheory] : Prop where
  setup {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] (Γ : Setup T W P) :
    Γ.Valid → Γ.Run

end OAI.NumberTheory.BSD.RADCOM.Braid
