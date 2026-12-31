module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

/-! ### Grid: extended reads and gauge lift definition -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]

/-- Twists differing only on a set of axes (seam changes internal). -/
structure Around (u : Set ℕ) (d e : Twist P S) : Prop where
  pole : ∀ i ∉ u, d.1 i = e.1 i
  seam : ∀ r ∉ Pair.within u, d.2 r = e.2 r

namespace Space

variable {I : Type}

structure Link (s : Space P S) (x j : ℕ) (m : P) (d e : Twist P S) : Prop where
  around : Around {x, j} d e
  width : ∀ i ≠ x, s.bed.w d i = s.bed.w e i
  agree : Agree x m d e

def Path (s : Space P S) (x j : ℕ) (d : I → Twist P S) (e : Twist P S)
    (C : Card I P) : Prop :=
  s.Critical x e C.marks ∧
    ∀ m ∈ C.marks, s.Link x j m (C.pick m e d) e

end Space

variable {I J : ℕ → Type} {X : World P S}

def Space.Paths (s : Space P S) (x j : ℕ) (d : Plan P S I) (e : Plan P S J)
    (C : Deck I J P) : Prop :=
  ∀ᶠ n in Scale.uf.f, ∀ k, s.Path x j (d n) (e n k) (C n k)

namespace Gauge

variable {A : System X}

/-- Read closure for a pair of axes (may be the same). -/
def ClosedOn (g : Gauge A) (D : Domain P S) (x j : ℕ) : Prop :=
  ∀ {I J} {d e}, D I d → D J e →
    ∀ {C}, X.s.Paths x j d e C →
      ∀ {z w}, z ∈ g.val d → w ∈ A.w e → A.Echo x e C z w → w ∈ g.val e

structure Closed (g : Gauge A) : Prop where
  le {I : ℕ → Type} {d : Plan P S I} : X.s.Good d → g.val d ≤ A.w d
  reads (x j : ℕ) : g.ClosedOn X.s.fullDomain x j

def Extends (g h : Gauge A) : Prop :=
  ∀ {I} {d : Plan P S I}, X.s.Good d → Rect d → g.val d = h.val d

/-- Chosen extension satisfying read closure, if there is one. -/
def lift (g : Gauge A) : Gauge A := Classical.epsilon fun h ↦ h.Closed ∧ h.Extends g

end Gauge

end

/-! ### Restriction and quotient meet conditions -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]

/-- Positive decrements on a pair, possibly including marks at the second endpoint.
This single format covers all contacts we need. In intended applications zero is
separated from every effective seam (including itself). -/
def Space.Contact (s : Space P S) (x y : ℕ) (a b : Twist P S) : Prop :=
  ∃ p q m n, s.Effective p ∧ s.Effective q ∧ s.sep p q ∧
    0 ≤ m ∧ 0 ≤ n ∧ m ⊓ n = 0 ∧
    a = seam x y p + mark y m ∧ b = seam x y q + mark y n

namespace Gauge

variable {X : World P S} {A : System X}

structure Squares (g : Gauge A) : Prop where
  restrict {I} {d e : Plan P S I} :
    X.s.Good d → X.s.Good e → (∀ᶠ n in Scale.uf.f, d n ≤ e n) →
    g.val d = A.w d ⊓ g.val e
  contact {I} {d e f h : Plan P S I} :
    X.s.Good d → X.s.Good e → X.s.Good f → X.s.Good h →
    ∀ {x y}, x ≠ y →
    (∀ᶠ n in Scale.uf.f, ∀ i,
      X.s.Contact x y (d n i - e n i) (d n i - f n i) ∧
      h n i = e n i + f n i - d n i) →
    (A.w e ⊔ g.val d) ⊓ (A.w f ⊔ g.val d) ≤ A.w h ⊔ g.val d

end Gauge

end

/-! ### Naturality requirements -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S}

namespace System

abbrev StageMap (A B : System X) (n : ℕ) :=
  (A.stage n).V →ₗ[(X.E n).R] (B.stage n).V

/-- Test for permitted rows (shift value, map). -/
abbrev License (A B : System X) :=
  ∀ n, P → A.StageMap B n → Prop

def Carries (A B : System X) (n x : ℕ) (δ : P) (f : A.StageMap B n) : Prop :=
  ∀ d : Twist P S, X.s.Null d →
    Set.MapsTo f ((A.stage n).W d) ((B.stage n).W (d + mark x δ))

end System

variable {A B : System X}

namespace Gauge

/-- Naturality under permitted changes along an axis.

Stated via equations on representatives, to make independent of exactly
how the transferred map on ambient modules is written (e.g. via T.lin). -/
def Rows (g : Gauge A) (h : Gauge B) (D : Domain P S)
    (x : ℕ) (L : A.License B) : Prop :=
  ∀ {I} {d e}, D I d → D I e →
    ∀ (δ : ∀ n, I n → P) (f : ∀ n, I n → A.StageMap B n),
    (∀ᶠ n in Scale.uf.f, ∀ i,
      e n i = d n i + mark x (δ n i) ∧
      L n (δ n i) (f n i) ∧ A.Carries B n x (δ n i) (f n i)) →
    ∀ {z} {w : B.ambient I}, z ∈ g.val d →
      (∀ᶠ ω in X.T.env, ∀ i, X.T.rep w ω i = f _ i (X.T.rep z ω i)) →
      w ∈ h.val e

/-- Naturality for integer matrices with bounded l¹ norm per output. -/
def Sums (g h : Gauge A) (D : Domain P S) (k : ℕ → ℤ) : Prop :=
  ∀ {I J} {d e}, D I d → D J e →
    ∀ (q : ∀ n, J n → I n → ℤ),
    (∀ᶠ n in Scale.uf.f, ∀ j,
      (∑ᶠ i, |q n j i|) ≤ k n ∧
      ∀ i, q n j i ≠ 0 → d n i = e n j) →
    ∀ {z} {w : A.ambient J}, z ∈ g.val d →
      (∀ᶠ ω in X.T.env, ∀ j, X.T.rep w ω j = ∑ᶠ i, q _ j i • X.T.rep z ω i) →
      w ∈ h.val e

end Gauge

variable {I : ℕ → Type}

/-- Volume-preserving rectangularization, with indices fibering over the original ones. -/
structure Chart (A : System X) (d : Plan P S I) where
  J : ℕ → Type
  e : Plan P S J
  good : X.s.Good e
  rect : Rect e
  total : X.s.total e =ᶠ[Scale.uf.f] X.s.total d
  idx : ∀ n, J n → I n
  iso : A.w d ≃ₗ[X.T.target.R] A.w e
  integers (r : ∀ n, I n → ℤ) (z z' : A.w d) :
    (∀ᶠ ω in X.T.env, ∀ i, X.T.rep z'.1 ω i = r _ i • X.T.rep z.1 ω i) →
    (∀ᶠ ω in X.T.env, ∀ j, X.T.rep (iso z').1 ω j =
      r _ (idx _ j) • X.T.rep (iso z).1 ω j)

end

/-! ### Double-grid masks -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]

structure Mask (P : Type) where
  hor : Finset P
  ver : Finset P
  coeff : P → P → ℤ

def Space.MaskOK (s : Space P S) (x y : ℕ) (d : Twist P S)
    (L : ℤ → Prop) (m : Mask P) : Prop :=
  Apart m.hor ∧ Apart m.ver ∧
  s.price m.hor ≤ s.bed.w d x ∧ s.price m.ver ≤ s.bed.w d y ∧
  ∀ a ∈ m.hor, ∀ b ∈ m.ver, L (m.coeff a b)

def Model.HasMask {E : Point} {s : Space P S} (M : Model s E)
    (x y : ℕ) (d : Twist P S) (m : Mask P) (z w : M.V) : Prop :=
  ∀ a ∈ m.hor, ∀ b ∈ m.ver,
    w - m.coeff a b • z ∈ M.W (d - mark x a) ⊔ M.W (d - mark y b)

namespace Gauge

variable {X : World P S} {A : System X}

/-- Assume compatibility with permitted row integers. -/
def Mult (g h : Gauge A) (L : ℕ → ℤ → Prop) : Prop :=
  ∀ {I} {d : Plan P S I}, X.s.Good d →
    ∀ r : ∀ n, I n → ℤ, (∀ᶠ n in Scale.uf.f, ∀ i, L n (r n i)) →
      ∀ {z w : A.ambient I}, z ∈ g.val d →
        (∀ᶠ ω in X.T.env, ∀ i, X.T.rep w ω i = r _ i • X.T.rep z ω i) →
        w ∈ h.val d

def Masks (g h : Gauge A) (L : ℕ → ℤ → Prop) : Prop :=
  ∀ {I} {d : Plan P S I}, X.s.Good d →
    ∀ {x y}, x ≠ y →
      ∀ m : ∀ n, I n → Mask P,
        (∀ᶠ n in Scale.uf.f, ∀ i, X.s.MaskOK x y (d n i) (L n) (m n i)) →
        ∀ z ∈ g.val d, ∃ w ∈ h.val d, ∀ᶠ ω in X.T.env, ∀ i,
          (A.stage _).HasMask x y (d _ i) (m _ i) (X.T.rep z ω i) (X.T.rep w ω i)

end Gauge

end

/-! ### Grid theorem interface -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]

/-- Main conclusion for extending a rectangular gauge to signed twists. -/
structure Gauge.Sound {X : World P S} {A : System X} (g : Gauge A) : Prop where
  extends_rect : g.lift.Extends g
  rule : g.lift.Rule
  squares : g.lift.Squares

structure Results (X : World P S) : Prop where
  /-- Grid extension. -/
  sound {A : System X} (ok : A.OK) {g : Gauge A} : g.RectRule → g.Sound
  /-- Iso to rectangle, compatible with every gauge lift simultaneously. -/
  chart {A : System X} (ok : A.OK) {I} {d : Plan P S I} (hd : X.s.Good d) :
    ∃ c : Chart A d, ∀ (g : Gauge A), g.RectRule → ∀ z : A.w d,
      z.1 ∈ g.lift.val d ↔ (c.iso z).1 ∈ g.val c.e
  /-- Criterion for naturality with respect to given row operators. -/
  rows {A B : System X} (ok : A.OK) (ok' : B.OK) {g : Gauge A} {h : Gauge B}
      (hg : g.RectRule) (hh : h.RectRule) {x : ℕ} {L : A.License B} :
    g.Rows h X.s.rectDomain x L → g.lift.Rows h.lift X.s.fullDomain x L
  /-- Criterion for naturality with respect to bounded sums. -/
  sums {A : System X} (ok : A.OK) {g h : Gauge A}
      (hg : g.RectRule) (hh : h.RectRule) {k : ℕ → ℤ} :
    g.Sums h X.s.rectDomain k → g.lift.Sums h.lift X.s.fullDomain k
  /-- Masks. This uses only the unary rule on the signed gauges. -/
  masks {A : System X} (ok : A.OK) {g h : Gauge A} (hg : g.Rule) (hh : h.Rule)
      {L : ℕ → ℤ → Prop} (hz : ∀ n, L n 0) :
    g.Mult h L → g.Masks h L

/-- Grid theorem interface. -/
class Theory : Prop where
  results {P S : Type} [AddCommGroup P] [AddCommGroup S]
      [Lattice P] [PartialOrder S] [Turn S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
      (X : World P S) : Results X

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
