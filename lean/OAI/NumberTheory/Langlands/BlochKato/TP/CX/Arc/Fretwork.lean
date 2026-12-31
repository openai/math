module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Witnesses.Projected
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Bench
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Vertical inlay for projection

The patched envelope at price (0,C) ("vc") leads
both to the nominal slot (0,0) and to test inputs (a,C).
We place the local data in this span via the family φ.
The nominal branch still detects symmetric readings just
below depth. Later, after a length comparison, this detection
will let us say we recover, *exactly*, each sufficiently-deep
symmetric-price prefix as its matching nominal prefix.

Compatibility of φ in depth is included.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Filter TP Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open FIN ENV

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

abbrev deeper (Q : Bench A p I) (D' : NNReal) : Bench A p I :=
  { Q with D := D' }

lemma deeper_cold (Q : Bench A p I) (D' : NNReal) (h : Q.D ≤ D') :
    Q.cold ≤ (deeper Q D').cold :=
  blanket_mono _ (NNReal.coe_le_coe.mpr h)

/-- Go back to shallower depth at the output vertices. -/
def backCut (Q : Bench A p I) (D' : NNReal) (h : Q.D ≤ D') (n : ℕ) :
    (deeper Q D').Warm n →ₗ[A.E.R] Q.Warm n :=
  LinearMap.piMap fun i => (((Q.vx i).up (deeper_cold Q D' h)).slot.f n).H 1

end

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (T : Zoom A.E) (Q : Bench A p I)

abbrev ParcelMap (Δ W : Type) [AddCommGroup W] [Module T.target.R W] :=
  ∀ D, W →ₗ[T.target.R] Δ → Bool → T.Obj (fun n => (deeper Q D).Warm (height p n))

abbrev vc (i : ↥Q.J) := Q.socket i 0 ∅

abbrev nom (i : ↥Q.J) : Node K A.E.R := ⟨Q.tier.patch i 0 0, ∅, i⟩

def vcRise (i : ↥Q.J) : Beam (vc Q i) Q.cold (Q.vm i) Q.cold :=
  .op (Q.tier.raise i 0 Q.b.C Q.b.a Q.b.C) (add_zero _).le

def vcFall (i : ↥Q.J) : Beam (vc Q i) Q.cold (nom Q i) Q.cold :=
  .op (Q.tier.raise i 0 Q.b.C 0 0) (add_zero _).le

abbrev vcCable (i : ↥Q.J) :=
  T.Obj (fun n => (((vc Q i).slot Q.cold).X (height p n)).H 1)

def vcClimb (i : ↥Q.J) :
    vcCable T Q i →ₗ[T.target.R] T.Obj (fun n => ((Q.rawTest.v i).X (height p n)).H 1) :=
  T.lin fun n => ((vcRise Q i).slot.f (height p n)).H 1

def vcDrop (i : ↥Q.J) :
    vcCable T Q i →ₗ[T.target.R]
      T.Obj (fun n => (((nom Q i).slot Q.cold).X (height p n)).H 1) :=
  T.lin fun n => ((vcFall Q i).slot.f (height p n)).H 1

def vcShort (i : ↥Q.J) (D' : NNReal) (h : Q.D ≤ D') :
    vcCable T (deeper Q D') i →ₗ[T.target.R] vcCable T Q i :=
  T.lin fun n => (((vc Q i).up (deeper_cold Q D' h)).slot.f (height p n)).H 1

variable {Δ U W : Type}
    [AddCommGroup U] [Module T.target.R U] [AddCommGroup W] [Module T.target.R W]

def riseFamily (i : ↥Q.J) (φ : U →ₗ[T.target.R] Δ → Bool → vcCable T Q i) :=
  (LinearMap.piMap (fun _ => LinearMap.piMap (fun _ => vcClimb T Q i))).comp φ

/-- Lift of projection, via VC family φ compatible in depth.
Here mute means a vertex input is zero, peek tests that a vertex input has
zero reading, coin means that we have incidence on a given edge.
We only ask for detection on vertex inputs after going shallower. -/
structure Inlay (peek : ↥Q.J → ℝ → U → Prop)
    (mute : ↥Q.J → U → Prop) (coin : FIN.Edge Q.J → U → Prop) (unit : W → U)
    (α : ParcelMap T Q Δ W) where
  φ (D : NNReal) (i : ↥Q.J) : U →ₗ[T.target.R] Δ → Bool → vcCable T (deeper Q D) i
  kill (D i u) : mute i u → φ D i u = 0
  shorten (D D') (h : D ≤ D') (i u j k) :
    vcShort T (deeper Q D) i D' h (φ D' i u j k) = φ D i u j k
  see (i : ↥Q.J) : ∀ᶠ d in atTop, ∀ D : NNReal, d < (D:ℝ) →
    ∀ u, (∀ j k, vcDrop T (deeper Q D) i (φ D i u j k) = 0) → peek i d u
  witnesses : ∀ᶠ D in atTop, Witnesses T (deeper Q D).rawTest (height p) coin unit (α D)
      (fun i => riseFamily T (deeper Q D) i (φ D i))

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
