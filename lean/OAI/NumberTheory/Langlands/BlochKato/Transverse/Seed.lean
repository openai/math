module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Projection
public import OAI.NumberTheory.Langlands.BlochKato.Calibrate
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Glass
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Optics
public import OAI.NumberTheory.Langlands.BlochKato.TransverseAPI.TransverseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Surveyed

/-!
# Trajectory resolution (API)

The finite-mesh layer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable (R : Radar F) (M : F.Model)

def stillBasin (p : Nat.Primes) (m : Mesh) : Basin F p where
  m := m
  Y _ s t := F.triangle p s.val t M.val

def StillTests :=
  ∀ (S : Finset Nat.Primes) (_ : ∀ p ∈ S, p ∈ B.good) (m : S → Mesh),
    let b : Trial F S := fun p => stillBasin M p (m p)
    b.Level R M ∧ b.Optimized R M 0

structure Leaves : Prop where
  awards : Awards R M
  fair : Fair R M
  still : StillTests R M
  moments : MomentFacts R M
  mirror : MirrorFacts R M
  triangle : TriangleTests R M
  visible : VisibleTests R M
  tracking : Tracking R M
  rigidity : Rigidity R M

structure Seed (c : Corners F) : Prop where
  valid : R.Valid
  symm : R.symm = c.Lifts
  survey : R.Surveyed c
  cal : R.Calibrated c
  proj : ProjectionLaws R
  leaves (M : F.Model) : M.Admissible → Leaves R M
