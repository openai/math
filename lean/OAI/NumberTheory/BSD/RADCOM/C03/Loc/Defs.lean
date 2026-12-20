module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

@[ext] structure Place (W : Coh) where
  weight : ℝ
  pos : 0 < weight
  line : ℝ → W.C.Ob
  zero : line 0 = 1
  add (s t) : line (s+t) = line s * line t
  isLine (t) : W.Line (line t)
  mono {s t} : s ≤ t → W.Below (line s) (line t)
  d_line (t) : W.d (line t) = weight * t
  spec : ℝ → W.C.Ob → W.G.Cut → W.C.Cut
  spec_reg {h A X} : 0 ≤ h → W.Reg A X →
    spec h A X = (W.band (line (-h)) 1).full * W.sat A X

namespace Place
variable {W : Coh} (v : W.Place)

/-- Constructor when no extended specialization data supplied. -/
def basic
    (weight : ℝ) (line : ℝ → W.C.Ob) (pos : 0 < weight)
    (zero : line 0 = 1) (add : ∀ s t, line (s+t) = line s * line t)
    (isLine : ∀ t, W.Line (line t))
    (mono : ∀ {s t}, s ≤ t → W.Below (line s) (line t))
    (d_line : ∀ t, W.d (line t) = weight * t) : W.Place :=
  ⟨weight, pos, line, zero, add, isLine, mono, d_line,
    fun h A X => (W.band (line (-h)) 1).full * W.sat A X, fun _ _ => rfl⟩

/-! ## Shifts -/

def shift (t : ℝ) (A : W.C.Ob) : W.C.Ob := v.line t * A

def shiftArr (t : ℝ) (f : W.C.Arr) : W.C.Arr := (v.line t).id * f

def shiftCut (t : ℝ) (U : W.C.Cut) : W.C.Cut := (v.line t).full * U

/-- Transition from shift s to shift t. -/
def step (s t : ℝ) (A : W.C.Ob) : W.C.Arr :=
  W.incl (v.line s) (v.line t) * A.id

/-- Incoming transition (from shift −h to unshifted). -/
def incoming (h : ℝ) (A : W.C.Ob) : W.C.Arr :=
  W.incl (v.line (-h)) 1 * A.id

/-- Outgoing transition (to shift h). -/
def outgoing (h : ℝ) (A : W.C.Ob) : W.C.Arr :=
  W.incl 1 (v.line h) * A.id

/-- Transition image. -/
def power (h : ℝ) (A : W.C.Ob) : W.C.Cut := (v.incoming h A).im

/-- Killed at width h. -/
structure Killed (h : ℝ) (A : W.C.Ob) : Prop where
  nonneg : 0 ≤ h
  power : v.power h A = ⊥

def Local (A : W.C.Ob) : Prop := ∃ h, v.Killed h A

def Coprime (w : W.Place) : Prop :=
  ∀ ⦃h k⦄, 0 ≤ h → 0 ≤ k →
    v.power h 1 ⊔ w.power k 1 = (1 : W.C.Ob).full

/-! ## Reduction -/

def tape (h : ℝ) : W.C.Ob := W.band (v.line (-h)) 1

def tapeProj (h : ℝ) : W.C.Arr := W.bandProj (v.line (-h)) 1

def red (h : ℝ) (A : W.C.Ob) : W.C.Ob := v.tape h * A

def redArr (h : ℝ) (f : W.C.Arr) : W.C.Arr := (v.tape h).id * f

/-- Reduction map. -/
def reduce (h : ℝ) (A : W.C.Ob) : W.C.Arr := v.tapeProj h * A.id

/-- Shorten at the low end. For k ≤ h, projects reduction h to reduction k. -/
def down (h k : ℝ) (A : W.C.Ob) : W.C.Arr := v.reduce k (v.red h A)

/-- Include at the low end, h ≤ k. From shift (h-k) of
reduction h, to reduction k. -/
def up (h k : ℝ) (A : W.C.Ob) : W.C.Arr :=
  have : Nonempty W.C.Arr := ⟨A.id⟩
  Classical.epsilon fun f =>
    (f :ₒ v.shift (h-k) (v.red h A) ⟶ v.red k A) ∧
    f ⊚ v.shiftArr (h-k) (v.reduce h A) =
      v.reduce k A ⊚ v.incoming (k-h) A

/-! ## Windows as shifts of reductions -/

def win (l u : ℝ) (A : W.C.Ob) : W.C.Ob :=
  v.shift u (v.red (u-l) A)

def winArr (l u : ℝ) (f : W.C.Arr) : W.C.Arr :=
  v.shiftArr u (v.redArr (u-l) f)

def winProj (l u : ℝ) (A : W.C.Ob) : W.C.Arr :=
  v.shiftArr u (v.reduce (u-l) A)

def winSpec (l u : ℝ) (A : W.C.Ob) (X : W.G.Cut) : W.C.Cut :=
  v.shiftCut u (v.spec (u-l) A X)

/-- For l ≤ m ≤ u: win l u → win m u. -/
def winDown (l m u : ℝ) (A : W.C.Ob) : W.C.Arr :=
  v.shiftArr u (v.down (u-l) (u-m) A)

/-- For l ≤ m ≤ u: win l m → win l u. -/
def winUp (l m u : ℝ) (A : W.C.Ob) : W.C.Arr :=
  v.shiftArr u (v.up (m-l) (u-l) A)

/-! ## Lattices -/

/-- `Bound l u A B`: B a lattice modification of A in the given window. -/
structure Bound (l u : ℝ) (A B : W.C.Ob) : Prop where
  le : l ≤ u
  bundle : W.Bundle A
  lo : W.Below (v.shift l A) B
  hi : W.Below B (v.shift u A)

/-- B is a lattice at A. -/
def Lat (A B : W.C.Ob) : Prop := ∃ l u, v.Bound l u A B

/-- Typical lattice between shift -h and A, from cut in reduction h. -/
def modif (h : ℝ) (A : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  A.sub ((v.reduce h A).comap U)

/-- Extract cut in reduction from lattice ≤ A. -/
def modifCut (h : ℝ) (A B : W.C.Ob) : W.C.Cut :=
  (v.reduce h A).map (W.incl B A).im

/-- Similarly in any window. -/
def latticeOf (l u : ℝ) (A : W.C.Ob) (U : W.C.Cut) : W.C.Ob :=
  (v.shift u A).sub ((v.winProj l u A).comap U)

def latticeCut (l u : ℝ) (A B : W.C.Ob) : W.C.Cut :=
  (v.winProj l u A).map (W.incl B (v.shift u A)).im

/-- Valuation of lattice B on A. -/
def val (A B : W.C.Ob) : ℝ :=
  (W.d B - W.d A) / v.weight

def J (A B : W.C.Ob) (X : W.G.Cut) : ℝ :=
  Classical.epsilon fun r => ∀ ⦃l u⦄, v.Bound l u A B →
    r = l * len X +
      W.charge (v.winSpec l u A X ⊓ v.latticeCut l u A B) / v.weight

/-! ## Extended specialization -/

/-- Extended specialization. We ask in particular for rectangle
compatibility and a cylinder exchange law (against arbitrary cuts on
reductions). -/
structure Extended : Prop where
  spec_le {h A X} : 0 ≤ h → W.Host A X →
    v.spec h A X ≤ (v.red h A).full
  charge_spec {h A X} : 0 ≤ h → W.Host A X →
    W.charge (v.spec h A X) = v.weight * h * len X
  map_spec {h A B X Y} {f : W.C.Arr} :
    0 ≤ h → W.Host A X → W.Host B Y → (f :ₒ A ⟶ B) →
    (W.η.arr f).map X ≤ Y →
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y
  down_spec {h k A X} : 0 ≤ k → k ≤ h → W.Host A X →
    (v.down h k A).map (v.spec h A X) = v.spec k A X
  spec_mul {h A B X Y} : 0 ≤ h → W.Host A X → W.Host B Y →
    v.spec h (A * B) (X * Y) = v.spec h A X * v.spec h B Y
  exchange {h A X B U} :
    0 ≤ h → W.Host A X → W.Bundle B → U ≤ (v.red h B).full →
    v.spec h A X * (v.red h B).full ⊓ (v.red h A).full * U = v.spec h A X * U
  charge_mul {h A X B U} :
    0 ≤ h → W.Host A X → W.Bundle B → U ≤ (v.red h B).full →
    W.charge (v.spec h A X * U) = len X * W.charge U

/-- Cut in domain of specialization: rational, or arbitrary for
extended specialization. -/
structure Dom (A : W.C.Ob) (X : W.G.Cut) : Prop extends W.Host A X where
  ok : v.Extended ∨ W.Reg A X

theorem Extended.dom {v : W.Place} (h : v.Extended) {A X}
    (hx : W.Host A X) : v.Dom A X :=
  ⟨hx, Or.inl h⟩

end Place

theorem Reg.dom {W : Coh} {A X} (h : W.Reg A X) (v : W.Place) : v.Dom A X :=
  ⟨h.toHost, Or.inr h⟩

namespace Map
variable {W V : Coh} [W.Strict] [V.Strict]
variable (F : W.Map V) (v : W.Place) (w : V.Place)

/-- Two places correspond: line is sent to line. -/
structure Places : Prop where
  line (t) : F.c.ob (v.line t) = w.line t

/-- Correspondence with extended specialization. -/
structure SpecPlaces : Prop extends F.Places v w where
  left : v.Extended
  right : w.Extended
  spec {h A X} : 0 ≤ h → W.Host A X →
    F.c.cut (v.spec h A X) = w.spec h (F.c.ob A) (F.g.cut X)

end Map

end OAI.NumberTheory.BSD.RADCOM.Coh
