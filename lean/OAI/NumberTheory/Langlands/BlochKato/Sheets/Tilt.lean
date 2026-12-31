module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tale
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Split
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Haze

/-!
# X6 tilt interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

def base (F : Fam B.D) (d : Nib B) := (F.line d.val).val

namespace Glass

/-- Flag in scalar coordinates `u`, with **absolute** pole shifts `a`.
Free coordinates: `u=0`. -/
def flag (g : Glass F E) (z : PhasePair G p) (s : ℝ) (u : Nib B)
    (a : Mappe P ℝ) (t : ℝ) :=
  g.bracket a.s (fun i => F.triangle p s (t + (u.foot z s - a.val i)) (base F u))

/-- Read a flag in a model below the scalar. -/
def pull (g : Glass F E) (M : F.Model) (z : PhasePair G p) (s : ℝ) (u : Nib B)
    (a : Mappe P ℝ) (t : ℝ) :=
  M.val ⊓ g.flag z s u a t

/-- A split comparison model, shifted by a scalar.
Literally the closed split on a discrete stencil (`Glass.split`). -/
def board (g : Glass F E) (d : Mappe P (Nib B)) (b : Nib B) :=
  g.bracket d.s (fun i => base F (d.val i + b))

end Glass

/-- Local splitting comparison supported off-piece. -/
structure Off (M : F.Model) (g : Glass F E)
    (m : Mesh) (H : Set (PhasePair G p)) (d : Mappe P (Nib B)) (b : Nib B) : Prop where
  nn : 0 ≤ b
  lo : g.board d (-b) ≤ M.val
  hi : M.val ≤ g.board d b
  absent (z) (hz : z ∈ H) (s : m.Index) : b.foot z s.val = 0

/-- Place trajectories in common upper coordinates. Encode the identification
as haze agreement with pullbacks. As usual, one may harmlessly include any finite
list of comparisons and then work on a common full-measure set. -/
def Placed (R : Radar F) (M : F.Model) (g : Glass F E)
    (A : Set (PhasePair G p))
    (a : PhasePair G p → m.Index → Mappe P ℝ)
    (Y : PhasePair G p → m.Index → ℝ → F) :=
  ∀ u, M.val ≤ base F u → ∀ᵐ z ∂legMeasure G p, z ∈ A → ∀ s : m.Index,
    Haze s.val (R.j p z) (Y z s) (g.pull M z s.val u (a z s))

abbrev Trajectories (F : Fam B.D) (p : Nat.Primes) (m : Mesh) :=
  PhasePair G p → m.Index → ℝ → F

def anchor (M : F.Model) (p : Nat.Primes) (m : Mesh) : Trajectories F p m :=
  fun _ s t => F.triangle p s.val t M.val

lemma anchor_apply (z : PhasePair G p) (s : m.Index) (t) :
    anchor M p m z s t = F.triangle p s.val t M.val := rfl

/-- Comparison theorem for the absolute coordinates. -/
structure FlagLaws (R : Radar F) (M : F.Model) (p : Nat.Primes) (g : Glass F E) : Prop where
  /-- Original pole shift formula on any local split piece. -/
  original {m : Mesh} {P} {H : Set (PhasePair G p)} {d : Mappe P (Nib B)} {b}
      (sp : d.s.Split) (h : Off M g m H d b) :
    Placed R M g H (m := m) d.original (anchor M p m)
  /-- Scalar changes: in particular applies with u=0 at free. -/
  flag {u v} (l : u ≤ v) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ {P} (a : Mappe P ℝ), Antitone a.val →
      Haze s (R.j p z) (g.flag z s u a) (fun t => base F u ⊓ g.flag z s v a t)
  /-- In an upper scalar window the resulting position is the prescribed flag.
  Use with y representing a tilt (or the original), taking x=M, and also with
  y given by the same flag in free coordinates and x=free (compare `flag`).
  The test shift b in the triangle can be any sufficiently deep constant. -/
  hull (u : Nib B) {x : F} {d} (lo : base F d ≤ x) (hi : x ≤ base F u) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ {P} (a : Mappe P ℝ) (y : ℝ → F),
      Haze s (R.j p z) y (fun t => x ⊓ g.flag z s u a t) →
      ∀ b, (∀ i, u.foot z s - a.val i ≤ b) →
        Haze s (R.j p z) (fun t => y t ⊔ F.triangle p s (t+b) (base F u))
          (g.flag z s u a)
  /-- Pullback order is faithful. If v is a common upper scalar and M is
  bounded below by a scalar, then order comparisons of pole trajectories in M
  are exactly those in absolute coordinates, i.e. testing with flags at free. -/
  faithful {d v} (l : base F d ≤ M.val) (h : M.val ≤ base F v) (nn : 0 ≤ v)
      (dv : d ≤ v) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ {P Q} (a : Mappe P ℝ) (b : Mappe Q ℝ),
      Antitone a.val → Antitone b.val →
      (Thin s (R.j p z) (g.pull M z s v a) (g.pull M z s v b) ↔
       Thin s (R.j p z) (g.flag z s 0 a) (g.flag z s 0 b))

namespace Tilt

structure Active (M : F.Model) (p : Nat.Primes) (m : Mesh) (A : Set (PhasePair G p)) where
  E : Type
  [lat : CompleteLattice E]
  [rank : Ranked E]
  g : Glass F E
  P : Part E
  tale : Tale B p m P
  /-- Good phases. -/
  H : Set (PhasePair G p)
  ae : ∀ᵐ z ∂legMeasure G p, z ∈ A → z ∈ H
  built : tale.Built H
  off : ∃ b, Off M g m H tale.start b

attribute [instance] Active.lat Active.rank

/-- Also allow nil for zero tilt on parts with no splitting assumption. -/
abbrev Piece (M : F.Model) (p : Nat.Primes) (m : Mesh) (A : Set (PhasePair G p)) :=
  Option (Active M p m A)

def Holds (R : Radar F) {A} (Y : Trajectories F p m) : Piece M p m A → Prop
  | none => ∀ᵐ z ∂legMeasure G p, z ∈ A → ∀ s : m.Index,
      Haze s.val (R.j p z) (Y z s) (anchor M p m z s)
  | some e => Placed R M e.g A e.tale.color Y

def rate {A} : Piece M p m A → PhasePair G p → ℝ
  | none => fun _ => 0
  | some e => e.tale.twice

structure Plan (M : F.Model) (p : Nat.Primes) (m : Mesh) where
  I : Type
  [fin : Finite I]
  patch : SimpleFunc (PhasePair G p) I
  piece : (i : I) → Piece M p m (patch ⁻¹' {i})

attribute [instance] Plan.fin

def Plan.rate (t : Plan M p m) (z : PhasePair G p) :=
  Tilt.rate (t.piece (t.patch z)) z

def Plan.twice (t : Plan M p m) :=
  ∫ z, t.rate z ∂legMeasure G p

def Represents (R : Radar F) (t : Plan M p m) (Y : Trajectories F p m) : Prop :=
  Centered R M ⟨m,Y⟩ ∧ ∀ i, Holds R Y (t.piece i)

structure Laws (R : Radar F) (M : F.Model) (p : Nat.Primes) : Prop where
  flag {E : Type} [CompleteLattice E] [Ranked E] (g : Glass F E) :
    FlagLaws R M p g
  active {m : Mesh} {A} (e : Active M p m A) :
    e.tale.start.s.Split ∧ (∀ z ∈ e.H, ∀ s, Antitone (e.tale.color z s).val) ∧
    ∃ d u, d ≤ u ∧ 0 ≤ u ∧ base F d ≤ M.val ∧ M.val ≤ base F u
  integrable {m : Mesh} (t : Plan M p m) :
    Integrable t.rate (legMeasure G p)
  realizes {m : Mesh} (t : Plan M p m) :
    ∃ Y, Represents R t Y
  /-- Full scale tilt certificate bound. Across any finite primes this gives
  certificates at half sum of the `twice` by `Permit.certificate_funded`. -/
  tilt {m : Mesh} {t : Plan M p m} {Y} (h : Represents R t Y) :
    Permit.Funded R M ⟨m,Y⟩ t.twice

end Tilt

end OAI.NumberTheory.Langlands.BlochKato.Sheets
