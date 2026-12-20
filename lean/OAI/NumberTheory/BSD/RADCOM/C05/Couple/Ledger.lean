module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Tests

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Couple OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

/-- Measure the score on the active slot of a split. -/
def Grid.scoreAt [C.Length] (W : Grid T C) (S : ScoreTest) (L R : Slot k) : ℝ :=
  S.eval (W.after R) ((W.after R).massAt L)

namespace Couple

class LedgerTheory : Prop where
  bounded {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {k : Kinds} {L : Slot k} {S : ScoreTest}
    (hs : S.Balanced L.shape) :
    ∃ M : ℝ, ∀ (W : Grid T C) (R : Slot k), W.Runs (L+R) → W.scoreAt S L R ≤ M
  detect {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {k : Kinds} {L : Slot k} {S : ScoreTest}
    (hs : S.Balanced L.shape) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ (W : Grid T C) (R : Slot k), W.Runs (L+R) →
      ε ≤ W.scoreAt S L R → W.response L R ≤ 1 - δ
  spectator {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {W : Grid T C} {k : Kinds} {L R R' : Slot k} (hw : W.Runs (L+R))
    {S : ScoreTest} (hs : S.Balanced L.shape) (h : R.Same R') :
    W.scoreAt S L R = W.scoreAt S L R'
  std {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {W : Grid T C} {k : Kinds} {L R : Slot k} (hw : W.Runs (L+R))
    {S : ScoreTest} (hs : S.Balanced L.shape) :
    W.scoreAt S L R = S.eval (W.freeze R.shape.std 0) (W.massAt (L+R))
  deficit {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {W : Grid T C} {k : Kinds} {L R : Slot k} (hw : W.Runs (L+R))
    {B : ℝ} (hB : ∀ A, (L+R).shape.Valid false A →
      W.deficit (L+R).shape (W.massAt (L+R)) R.shape.std A ≤ B)
    {L'} (h : L.Same L') :
    L.width.relDelta L'.width * (1 - W.response L' R) ≤ B

/-- Two markers of same grade. -/
structure Duo (T : Tower) where
  grade : HMat ℕ
  x : T.A
  y : T.A

/-- Valid pair of markers in shape. -/
structure Duo.Valid (D : Duo T) (s : Shape k) : Prop where
  allows : s.Allows D.grade
  left : D.x ∈ T.H D.grade
  right : D.y ∈ T.H D.grade

/-- A conditioning test: valid pair and prior width has positive empty capacity. -/
structure Duo.Fits (D : Duo T) (L : Slot k) : Prop extends D.Valid L.shape where
  pos : 0 < L.shape.cap ∅ (L.width - D.grade)

end Couple

namespace Grid

variable (W : Grid T C)

/-- Range cut at given target width, in empty sections. -/
def marked (s : Shape k) (A : HMat ℕ) (D : Duo T) : C.Cut :=
  ((W.sections s).mark ∅ D.grade (A - D.grade) D.x).im ⊔
  ((W.sections s).mark ∅ D.grade (A - D.grade) D.y).im

/-- Its image in the anchor. -/
def markedCut (L : Slot k) (D : Duo T) : C.Cut :=
  (W.evalAt L).map (W.marked L.shape L.width D)

/-- Piece of empty sections (whole system) passing the test in slot L,
after freezing a point Q of the second slot. -/
def piece (L : Slot k) (s : Shape k) (A : HMat ℕ) (Q : Face) (D : Duo T) : C.Cut :=
  ((W.sections (L.shape + s)).res ∅ (L.anchor ∪ Q) (L.width + A)).comap
    ((W.freeze Q A).markedCut L D)

variable [C.Length]

/-- Marked length fraction in one slot, evaluated in anchor. -/
def fraction (L : Slot k) (D : Duo T) : ℝ :=
  len (W.markedCut L D) / W.massAt L

/-- Piece length fraction, relative to total slot anchor length. -/
def portion (L R : Slot k) (D : Duo T) : ℝ :=
  len (W.piece L R.shape R.width R.anchor D) / W.massAt (L+R)

end Grid

namespace Couple

/-- Filtered mixture inequality for all split tests. -/
structure Mix [C.Length] (W W₁ W₂ : Grid T C) (L : Slot k) (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a + b = 1
  response {U V} : L.Same (U+V) →
    W.response U V ≤ a * W₁.response U V + b * W₂.response U V
  score {U V} : L.Same (U+V) → ∀ {S : ScoreTest}, S.Balanced U.shape →
    W.scoreAt S U V ≤ a * W₁.scoreAt S U V + b * W₂.scoreAt S U V

/-- Condition in one slot. Obtain a mixture (by taking subgrid and quotient). -/
class Conditioning : Prop where
  condition {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {W Y : PadGrid T C} {k : Kinds} {L R Z : Slot k} {p}
    (hw : W.Runs p Y ((L + R) + Z))
    {D} (hd : Duo.Fits (T := T) D L) :
    ∃ (W₁ W₂ : PadGrid T C) (a b : ℝ),
      Mix (W.ground.after L) W₁.ground W₂.ground (R+Z) a b ∧
      (0 < a → W₁.Runs p Y (R+Z)) ∧
      (0 < b → W₂.Runs p Y (R+Z)) ∧
      ((W.ground.after Z).after R).fraction L D = a ∧
      (W.ground.after Z).portion L R D = a * W₁.ground.response R Z
  /-- Unit markers at zero grade give the full piece and fraction given by
  the first-slot density. -/
  unit {T : Tower} [T.Laws] {C : Sheet} [Ambient C]
    {W : Grid T C} {k : Kinds} {L R : Slot k} (hw : W.Runs (L + R)) :
    ∃ D : Duo T, D.Fits L ∧
      W.portion L R D = W.dens (L+R) ∧
      (W.after R).fraction L D = W.response L R

/-- Healthy family of pairs (grid, slot). -/
structure Healthy [C.Length] [C.Linear KB]
    (P : Grid T C → Slot k → Prop) (r : Round) (h : ℚ → ℝ) : Prop where
  runs {W L} : P W L → W.Runs L
  change {W L R} : P W L → L.Same R → P W R
  after {W L R} : P W (L+R) → P (W.after L) R
  atom {W} (a : AtomPair k) {t : ℚ} : 0 < t → P W (a.slot t) →
    W.dens (a.slot t) = h t
  piece {W L} (a : AtomPair k) {t : ℚ} : t ∈ r.tests → P W (L + a.slot t) →
    ∀ {D : Duo T}, D.Fits L →
      |W.portion L (a.slot t) D - (W.after (a.slot t)).fraction L D * h t| ≤ r.err
  prod {W L} (a : AtomPair k) {t : ℚ} : t ∈ r.tests → P W (L + a.slot t) →
    |W.dens (L + a.slot t) - W.response L (a.slot t) * h t| ≤ r.err

class Flatness : Prop where
  flat {T : Tower} [T.Laws] {C : Sheet} [Ambient C] {k : Kinds}
    {P : Grid T C → Slot k → Prop} {r h}
    (hh : Profile h) (healthy : Healthy P r h)
    (a b : AtomPair k) {W} (hw : P W (a.slot 1 + b.slot 1))
    {p} (hp : (a.slot 1 + b.slot 1).shape.Fits (k.coord p))
    {col} (hc : ∀ i ∈ p, k i = true → color i = col) :
    r.Flat h

end Couple
end OAI.NumberTheory.BSD.RADCOM.C05
