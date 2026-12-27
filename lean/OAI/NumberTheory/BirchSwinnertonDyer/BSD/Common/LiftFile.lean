module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace LiftFile

variable {A : GS ℚ}

abbrev adic (p : Nat.Primes) := algebraMap ℚ ℚ_[p]
abbrev frac (p : Nat.Primes) := algebraMap (LocalInt ℚ_[p]) ℚ_[p]
abbrev reduce (p : Nat.Primes) := residue (LocalInt ℚ_[p])

/-- Integral model used at a prime. -/
structure Sheet (M : Biext A A) (p : Nat.Primes) where
  G : GroupModel (LocalInt ℚ_[p]) (A.bc (adic p))
  iso : IsIso G.generic
  smooth : G.scheme.IsSmooth
  ft : G.scheme.FiniteType
  separated : G.scheme.Separated
  usable : G.IsNeron ∨ (G.scheme.bc (reduce p)).GeomConnected
  L : Biext G.scheme G.scheme
  matchLine : (L.bc (frac p)).Morphism (M.bc (adic p)) G.generic G.generic

attribute [instance] Sheet.iso Sheet.smooth Sheet.ft Sheet.separated

namespace Sheet

variable {M : Biext A A} {p : Nat.Primes} (U : Sheet M p)

abbrev frames := U.L.obj (.id _)

def send : U.frames.Hom (M.obj (adic p))
    (Units.map (frac p).toMonoidHom) U.G.points U.G.points :=
  let s := (U.L.mapHom (f := .id _) (frac p) rfl).trans (U.matchLine.grid (.id ℚ_[p]))
  s

structure Good : Prop where
  proper : IsProper U.G.scheme.scheme.hom
  av : (U.G.scheme.bc (reduce p)).IsAV

end Sheet
end LiftFile

open LiftFile in
/-- Symmetric marked biextension with integral frames everywhere. -/
structure LiftFile (A : GS ℚ) (r : ℕ) where
  M : Biext A A
  swap : M.Morphism M.flip (𝟙 A) (𝟙 A)
  marks : (M.obj (.id ℚ)).Seat r
  symmetric (i j) : swap.app (.id ℚ) (marks.h i j) = marks.h j i
  sheet (p) : Sheet M p
  integral (p) : (sheet p).frames.Seat r
  match_lift (p i j) : (sheet p).send.app ((integral p).h i j) =
    M.map (adic p) (g := adic p) rfl (marks.h i j)

namespace LiftFile

variable {A : GS ℚ} {r : ℕ} (C : LiftFile A r)

abbrev reduction (p : Nat.Primes) :=
  (C.sheet p).L.atSeat (C.integral p) (reduce p)

def Covers (P : Biext A A) (y : Fin r → A.pts ℚ) (m : ℤ) : Prop :=
  C.marks.y = y ∧ Nonempty (C.M.Morphism P (𝟙 A) (m • 𝟙 A))

def Neron : Prop := ∀ p, (C.sheet p).G.IsNeron

abbrev Good (q : Nat.Primes) := (C.sheet q).Good

/-- Reduction test on the Bloch group. -/
def Pass (q : Nat.Primes) (n : ℕ) : Prop := (C.reduction q).Generates n

theorem points_integral (p i) : (C.sheet p).G.points ((C.integral p).y i) =
    A.extend ℚ ℚ_[p] (C.marks.y i) := by
  simpa only [FrameGrid.Hom.fst_app,Biext.fst_map,FrameGrid.Seat.fst] using!
    congrArg (C.M.obj (adic p)).fst (C.match_lift p i i)

end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
