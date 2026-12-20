module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Beam
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Last
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF HMat Filter
open scoped Quaternion Topology

variable {p : Finset Pos}

/-- Vertical indices. -/
def yAxes (p : Finset Pos) : Finset ℕ := p.image Pos.b

/-- Horizontal indices. -/
def zAxes (p : Finset Pos) : Finset ℕ := p.image Pos.a

/-- Constant diagonal widths, y then z. -/
def band (p : Finset Pos) (a b : ℚ) : HMat ℕ :=
  a • diagId (yAxes p) + b • diagId (zAxes p)

/-- Ordered pair of active positions to test. -/
@[ext] structure Pin (p : Finset Pos) where
  x : Pos
  y : Pos
  sw : Sw p x y
  ne : x ≠ y

namespace Pin

variable (σ : Pin p)

def pair : Finset Pos := {σ.x, σ.y}
def rest : Finset Pos := p \ σ.pair

/-- Vertical step. -/
def vy (q : ℍ) : HMat ℕ := step σ.x.b σ.y.b q

/-- Horizontal step. -/
def vz (q : ℍ) : HMat ℕ := step σ.x.a σ.y.a q

/-- Mixed difference. -/
def mixed (q : ℍ) : (HMat ℕ → ℝ) → HMat ℕ → ℝ :=
  blend (σ.vy q) (σ.vz q)

/-- Sum of the two mixed differences. -/
def both (q : ℍ) (f : HMat ℕ → ℝ) : HMat ℕ → ℝ :=
  σ.mixed q f + σ.mixed (-q) f

end Pin

/-- Diagonal width fitting the test in normalized units. -/
structure Fit (p : Finset Pos) (A : HMat ℕ) : Prop extends A.DP (marks p) where
  bal (x : Pos) : x ∈ p →
    A.diagonal x.b + A.diagonal x.a ≤ A.diagonal x.b * A.diagonal x.a

/-- Domain used throughout signal measurements. -/
def arena (p : Finset Pos) : Set (HMat ℕ) :=
  Pen.hull (marks p) {A | Fit p A}

/-- Widths saturating each edge. -/
def Full (p : Finset Pos) (A : HMat ℕ) : Prop :=
  ∀ x ∈ p, A.diagonal x.b + A.diagonal x.a = A.diagonal x.b * A.diagonal x.a

/-- A sheet of readings in normalized units. -/
structure Readings (p : Finset Pos) where
  /-- Full cone. -/
  whole : HMat ℕ → ℝ
  /-- Active-only cone. -/
  pair : Pin p → HMat ℕ → ℝ

instance : Inhabited (Readings p) :=
  ⟨⟨default, default⟩⟩

/-- Rules at each stage. -/
structure Sound (R : Readings p) : Prop where
  whole : Beam (marks p) (arena p) R.whole
  pair (σ) : Beam (marks p) (arena p) (R.pair σ)
  le (σ) : ∀ A ∈ arena p, R.whole A ≤ R.pair σ A
  real (σ : Pin p) {A} : Fit p A → σ.both 1 (R.pair σ) A = 0

/-- Number of independent rectangles used in the local test.
Only a fixed finite set of site labels is involved. -/
def copies : ℕ := 10 ^ 18

/-- Active vertical width at end of local test. -/
def wide : ℚ := 101 + 2 * copies

/-- Test width, with spectators at A. -/
def Pin.probe (σ : Pin p) (A : HMat ℕ) : HMat ℕ :=
  band σ.pair wide 100 + A

/-- Volume in both sets of axes. -/
def volume (p : Finset Pos) (A : HMat ℕ) : ℝ :=
  ∏ x ∈ p, (A.diagonal x.b * A.diagonal x.a)

/-- The "Anti" test: a positive imaginary signal **already at each
finite stage**, but on the active-only cones, and only required at a
width with both spectator volume and the whole-cone limiting spectator
weight equal. -/
def Anti (R S : Readings p) (σ : Pin p) (A : HMat ℕ) : Prop :=
  2 * level * volume σ.rest A ≤
    σ.mixed (-qi) (R.pair σ) (σ.probe A) +
    σ.mixed qi (S.pair σ) (σ.probe A)

/-- Asymptotic laws on one side. -/
structure Series (R : ℕ → Readings p) (l : Filter ℕ) : Prop where
  sound : ∀ᶠ i in l, Sound (R i)
  whole {A} : Fit p A →
    Tendsto (fun i => (R i).whole A) l (𝓝 (weight p A))
  pair (σ : Pin p) {A} : Fit p A → Full σ.rest A →
    Tendsto (fun i => (R i).pair σ A) l (𝓝 (weight p A))

/-- Paired Anti signal at common stages of two sides. -/
def Signal (R S : ℕ → Readings p) (l : Filter ℕ) : Prop :=
  ∀ σ : Pin p, σ.x.src = .M →
    ∀ A, Fit σ.rest A → Full σ.rest A → ∀ᶠ i in l, Anti (R i) (S i) σ A

/-- Whole readings are realized on the high domain. -/
structure Displays {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
    (R : ℕ → Readings p) (l : Filter ℕ) (F : Pen T C) : Prop where
  ex : F.Ex
  linear : F.Linear
  supp : F.supp = marks p
  dom : F.dom = high p
  tends {A} : A ∈ high p → Tendsto (fun i => (R i).whole A) l (𝓝 (F.obj A).rk)

/-- Saturation reduction. -/
class Play : Prop where
  test {T : Tower} {C : Sheet} [C.Linear KB] [C.Length] {F G : Pen T C}
    {p} {R S : ℕ → Readings p} {l : Filter ℕ} [l.NeBot] :
    Series R l → Series S l → Signal R S l →
      Displays R l F → Displays S l G → Test F G p

end OAI.NumberTheory.BSD.RADCOM.Paired
