module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Synchronization
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.RadialEstimate

/-!
GridEstimates station between adapter and builders.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Protocol
open scoped Alphabet

structure MeshSignal (n : Groups.FI) (R : Region) where
  p : Adapter.Pool
  o : Adapter.Extras
  l : ℕ
  g : Adapter.MeshData p o l ⟨n,R⟩

def pitch (k C β : ℝ) : Bool → ℝ
  | true => k^β
  | false => C*k

abbrev MeshSignal.tone {n R} (b : MeshSignal n R) (σ : qbar →+* ℂ) (k C β : ℝ) :=
  b.g.signalAt σ (pitch k C β)

section

variable [M : World] [Arith M] {n : Ix} {R : ★ Region} {S : Scale}
abbrev pack (n : Ix) (R : ★ Region) := ★(MeshSignal n R)
abbrev horn (n : Ix) (R : ★ Region) := ★(TensorBand.Signal ⟨n,R⟩)
abbrev bellVol (n : Ix) (R : ★ Region) (k J T : ★ ℝ) :=
  ☆(Adapter.volume ⟨n,R⟩ J T k)

def BoundedSlices (w : horn n R) (k : ★ ℝ) : Prop :=
  ∀ x : ★ Circle, ∃ (B : ★ Exterior.BlaschkeData) (D P : ★ ℕ),
    Standard D ∧ Standard P ∧ Tiny (cnorm ☆B.cp) ∧ Limited (☆B.dark / k) ∧
    ☆(Nonempty (TensorBand.SliceFrame w B x D P))

variable [RegisterKit M] {P : Protocol S}

abbrev sound (b : pack n R) (q : P.GridSite) : horn n R :=
  ☆(b.tone (⬡(q.pick)).σ ⬡(S.k) ⬡(S.C) ⬡(q.β))

abbrev SystemData (n : Ix) (R : ★ Region) (a : ★ Arena) := ★(Spin → a (pairedTest R n).X)
abbrev SystemData.play {a} (z : SystemData n R a) (θ : ★ Spin) : (stereo n R).Register a := ☆(z θ)

structure RadialMatching (q : P.GridSite) (w : horn n R) (x : (stereo n R).Register q.thermalData.arena)
    (θ : ★ Spin) (η : ★ ℝ) : Prop where
  quiet (J δ r : ★ ℝ) : 0 ≤ J → Limited J → 0 < st δ → Tiny r →
    ☆(Adapter.LocalMatch ⟨n,R⟩ ⬡(q.thermalData) η J ⬡(P.t.width) (w θ) x δ r)

def SampleMatch (y : P.Sample (stereo n R)) (q : P.GridSite) (x : (stereo n R).Register q.thermalData.arena)
    (θ : ★ Spin) : Prop :=
  ∃ z : S.Phase q.β, z.s = ☆(DiagramBounds.swirl ⬡(S.k ^ q.β) θ) ∧
    q.bench.Rep (x.shift P.t.lo) (y ⟨q,z⟩)

/-- All certification except the amplitude upper bound (cheap seed).
N standard, η tiny. -/
structure Clear (b : pack n R) (N : ★ ℕ) (η : ★ ℝ) (y : P.Sample (stereo n R)) : Prop where
  std : Standard N
  high : S.C ≤ N
  charge : ☆(b.p.Charged b.l ⬡(S.X) N)
  tiny : Tiny η
  pos : 0 < η
  air (q : P.GridSite) : ☆(b.p.Aired (⬡(q.pick)).σ (pitch ⬡(S.k) ⬡(S.C) ⬡(q.β)))

  shines (q : P.GridSite) : BoundedSlices (sound b q) S.k
  writes (q : P.GridSite) :
    ∃ z : SystemData n R q.thermalData.arena, ∀ θ,
      RadialMatching q (sound b q) (z.play θ) θ η ∧ SampleMatch y q (z.play θ) θ

end

def TransportSynthesis [Tangent.Current] : Prop :=
  ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
    ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
    ∀ {R : ★ Region}, Fit S R →
    ∀ {n : Ix} {x : S.PhaseSection n} {y}, Seed W R x y →
      ∃ b N η, Clear b N η y

end OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates
