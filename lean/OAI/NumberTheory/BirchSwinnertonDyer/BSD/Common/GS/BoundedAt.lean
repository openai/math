module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Bounded points, over an extension and at a prime

Aliases using algebraMap. Also the bounded subgroups on rational points,
at one prime and everywhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {R : Type} [CommRing R]

abbrev boundedOver (G : GS R) (T : Type) [CommRing T] [Algebra R T]
    [TopologicalSpace T] [IsTopologicalRing T] :
    AddSubgroup (G.pts T) :=
  (G.bc (algebraMap R T)).bounded

/-- Logarithm on bounded points over an extension. -/
abbrev padicLogOver (G : GS R) (F : Type) [NontriviallyNormedField F] [Algebra R F] [LocalFld F] :
    G.boundedOver F →+ G.LieOver F :=
  (G.bc (algebraMap R F)).padicLog

section
variable {G H : GS R}
variable (u : G ⟶ H) (T : Type) [CommRing T] [Algebra R T] [TopologicalSpace T] [IsTopologicalRing T]

abbrev NatHom.boundedOver :
    G.boundedOver T →+ H.boundedOver T :=
  (u.bc (algebraMap R T)).bounded

theorem NatHom.boundedOver_val (x : G.boundedOver T) :
    (u.boundedOver T x).val = u.onPts T x.val := rfl

theorem NatHom.onPts_mem_boundedOver {x : G.pts T} (hx : x ∈ G.boundedOver T) :
    u.onPts T x ∈ H.boundedOver T :=
  (u.boundedOver T ⟨x, hx⟩).property

end

variable (G : GS ℚ) (p : Nat.Primes)

/-- Rational points bounded at `p`. -/
def boundedAt : AddSubgroup (G.pts ℚ) :=
  (G.boundedOver ℚ_[p]).comap (G.extend ℚ ℚ_[p])

theorem mem_boundedAt (x : G.pts ℚ) :
    x ∈ G.boundedAt p ↔ G.extend ℚ ℚ_[p] x ∈ G.boundedOver ℚ_[p] := Iff.rfl

/-- Rational points bounded at every finite prime. -/
def allBounded : AddSubgroup (G.pts ℚ) :=
  ⨅ p : Nat.Primes, G.boundedAt p

theorem allBounded_le : G.allBounded ≤ G.boundedAt p := iInf_le _ p

theorem mem_allBounded (x : G.pts ℚ) :
    x ∈ G.allBounded ↔ ∀ p : Nat.Primes, x ∈ G.boundedAt p :=
  AddSubgroup.mem_iInf

variable {G} {H : GS ℚ}

/-- Preservation of boundedness under homomorphisms. -/
theorem NatHom.onPts_mem_boundedAt (u : G ⟶ H) {x : G.pts ℚ} (hx : x ∈ G.boundedAt p) :
    u.onPts ℚ x ∈ H.boundedAt p := by
  rw [mem_boundedAt, extend, ← u.onPts_mapPts]
  exact u.onPts_mem_boundedOver _ hx

theorem NatHom.onPts_mem_allBounded (u : G ⟶ H) {x : G.pts ℚ} (hx : x ∈ G.allBounded) :
    u.onPts ℚ x ∈ H.allBounded :=
  (H.mem_allBounded _).mpr (fun p => u.onPts_mem_boundedAt p (G.allBounded_le p hx))

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
