module
public import OAI.NumberTheory.BSD.C02.Tape.Tint
public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.C04.Down.Core
public import OAI.NumberTheory.BSD.C04.GRW
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Green.Base

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04

open C02

/-- Select all colors (`.all`) or one tint. -/
inductive Selector
  | all
  | tint (c : Tint)

namespace Selector

variable {K : NF}

/-- The selector is valid at the component. -/
def Ok (s : Selector) (K : NF) : Prop :=
  match s with
  | .all => True
  | .tint c => c.F ≤ K

def colors (s : Selector) : s.Ok K → Finset K.Gal :=
  match s with
  | .all => fun _ ↦ Finset.univ
  | .tint c => c.colors

/-- Reciprocal of the color weight. -/
def deg : Selector → ℕ
  | .all => 1
  | .tint c => c.F.deg

/-- Left action by Galois group. -/
def act (s : Selector) : s.Ok K → K.Gal → Selector :=
  match s with
  | .all => fun _ _ ↦ .all
  | .tint c => fun h g ↦ .tint ⟨c.F, NF.res h g * c.g⟩

end Selector

/-- The simplex score with slopes `s` (inverse apertures). -/
def shapeScore {ι : Type} [Fintype ι] (h : ℝ) (s : ι → ℝ) (x : Age ι) : ℝ :=
  max (1 - x.1 / h - ∑ i, s i * x.2 i) 0

/-- Generator symbols, all parameters independent of component. -/
inductive ProbeGen (E : Geo) (b : GRW)
  | digit (p : Nat.Primes) (hp : 2 < p.val)
  | shape (B : Box) (c : Tint) (P : Fin b.g → Pt) (s : Fin b.g → ℝ)
      (hm : B.m ≤ b.W) (hP : ∀ i, P i ∈ ShaFiniteness.Defined E c.F.field) (hs : ∀ i, 0 ≤ s i)

/-- A family of probe answers at a component. -/
structure Probes (b : GRW) (L : Type*) [RankLat L] where
  digit (p : Nat.Primes) : ShaFiniteness.F L
  /-- Horizontal labeling. -/
  rep (B : Box) (c : Selector) (P : Fin b.g → Pt) :
    DownRep B.h (fun _ : Fin b.g ↦ b.R) L

namespace Probes

variable {E : Geo} {b : GRW} {L : Type*} [RankLat L]

def shape (z : Probes b L) (B : Box) (c : Selector) (P : Fin b.g → Pt) (s : Fin b.g → ℝ) :
    ShaFiniteness.F L :=
  (z.rep B c P).flag (shapeScore B.h s)

def eval (z : Probes b L) : ProbeGen E b → ShaFiniteness.F L
  | .digit p _ => z.digit p
  | .shape B c P s .. => z.shape B (.tint c) P s

end Probes
end OAI.NumberTheory.BSD.C04
