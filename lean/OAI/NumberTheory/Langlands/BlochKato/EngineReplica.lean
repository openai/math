module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs
public import OAI.NumberTheory.Langlands.BlochKato.Script.Products
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegree
public import OAI.NumberTheory.Langlands.BlochKato.OpticsReplica

/-!
# Replica engine

In P9 SW-R, the replica is the final stage where the splitting and
projections are available. We define the engine explicitly or by lim / weak
limits field by field here. This definition is meaningful without any
workshop assumptions, though many of the desired convergence and energy
results are in the Workshop layer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab _root_.MeasureTheory TimeGroup Filter
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A : Lab finiteKit} {d : PosReal}

namespace Remote

variable (R : Remote B X)

/-- Remote sites in the replica. -/
@[instance_reducible] def repl (d : PosReal) : Remote B (replica d X) where
  finite := R.finite
  H i p := replica d (R.H i p)
  J i p := (R.J i p).repl d

/-- Simultaneous realization of remote references. -/
def RepRefs (v : ∀ n, R.Refs (rep n A)) (z : (R.repl d).Refs A) : Prop :=
  ∀ i p, RepTo (fun n => v n i p) (z i p)

def refRealizer (z : (R.repl d).Refs A) (n : ℕ) : R.Refs (rep n A) :=
  fun i p => repRealizer (z i p) n

end Remote

variable {R : Remote B X}

/-- Stage act. Repeats the script, and the rigs are supplied externally. -/
def Act.below (m : Act (R.repl d) A) (n) (v : R.Refs (rep n A)) : Act R (rep n A) :=
  ⟨m.s.copies n, v⟩

/-- Stage plan. Lottery unchanged. -/
@[instance_reducible] def Plan.below (P : Plan (R.repl d) A) (n)
    (v : R.Refs (rep n A)) : Plan R (rep n A) where
  L := P.L
  rel := P.rel.copies n
  axis i k := (P.axis i k).copies n
  rig := v

lemma Act.Valid.below {m : Act (R.repl d) A} (h : m.Valid) (n v) :
    (m.below n v).Valid := h.copies _

lemma Plan.Valid.below {P : Plan (R.repl d) A} (h : P.Valid) (n v) :
    (P.below n v).Valid where
  rel := h.rel.copies _
  axis i k := (h.axis i k).copies _
  relOnly := (P.rel.relOnly_copies _).trans (by rw [h.relOnly]; rfl)
  axisOnly i k := ((P.axis i k).axisOnly_copies _ _).trans (by rw [h.axisOnly]; rfl)

namespace Engine

variable (E : Engine B)

/-- Realization with free grade recovery on the joint domain. -/
structure Covers (x : State (replica d E.X) A) (y : RepSeq E.X A) : Prop where
  rep : RepTo y x
  mem : ∀ᶠ n in UFrame.omega.f, y n ∈ (E.free _).dom
  h : Tendsto (fun n => repScale d n ^ 2 * (E.free _).h (y n)) UFrame.omega.f
    (𝓝 ((E.free.repl d A).h x))
  v : Tendsto (fun n => repScale d n ^ 2 * (E.free _).v (y n)) UFrame.omega.f
    (𝓝 ((E.free.repl d A).v x))

/-- Spectral convergence requirement for replicas. -/
def Plays (s : Script B.D A) (x : State (replica d E.X) A)
    (w : B.score.Space) : Prop :=
  ∀ y, E.Covers x y → ∀ u, Tendsto (fun n =>
      repScale d n ^ 2 * ⟪E.w (s.copies n) (y n), u⟫)
    UFrame.omega.f (𝓝 ⟪w, u⟫)

/-- Dark convergence requirement for replicas (weak L² limit; choose any
representative of the limiting class). -/
structure Shades (p : Nat.Primes) (r : ℝ) (x : State (replica d E.X) A)
    (g : PhasePair G p → ℝ) : Prop where
  mem : MemLp g 2 (legMeasure G p)
  weak (y) (hy : E.Covers x y)
      {f : PhasePair G p → ℝ} (hf : MemLp f 2 (legMeasure G p)) :
    Tendsto (fun n => repScale d n ^ 2 * ∫ z, E.dark p r (y n) z * f z ∂legMeasure G p)
      UFrame.omega.f (𝓝 (∫ z, g z * f z ∂legMeasure G p))

/-- Replica engine. -/
@[instance_reducible] def repl (d : PosReal) : Engine B where
  X := replica d E.X
  free := E.free.repl d
  remote := E.remote.repl d
  rel := E.rel.repl (kappa G) d
  axis i p := (E.axis i p).repl (phaseMeasure G p) d
  ray p r := (E.ray p r).repl (legMeasure G p) d
  H i d' := replica d (E.H i d')
  J i d' := (E.J i d').repl d
  pay m := limUnder UFrame.omega.f fun n =>
    repScale d n ^ 2 * E.pay (m.below n (E.remote.refRealizer m.rig n))
  w s x := Classical.epsilon (E.Plays s x)
  dark p r x := Classical.epsilon (E.Shades p r x)

/-- Replica price law. -/
def Pays (d : PosReal) : Prop :=
  ∀ {A} (m : Act (E.repl d).remote A), m.Valid → ∀ {v}, E.remote.RepRefs v m.rig →
    Tendsto (fun n => repScale d n ^ 2 * E.pay (m.below n (v n)))
      UFrame.omega.f (𝓝 ((E.repl d).pay m))

end Engine
end OAI.NumberTheory.Langlands.BlochKato
