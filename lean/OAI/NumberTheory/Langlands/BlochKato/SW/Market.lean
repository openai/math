module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Channel
public import OAI.NumberTheory.Langlands.BlochKato.SW.Payout
public import Mathlib.Analysis.Matrix.PosDef
public import OAI.NumberTheory.Langlands.UFrame.SpotRates

/-!
# The SW market

Interface separating upper energy (leakage extraction, assays and the
local ticket theorem) from lower energy (finances, templates and use of
numerical wins). There is no engine in this interface.

* Leakage `Leak H W` and its velocities.
* Ticket syntax, valid at a dot on a pair of phases at a split prime.
  A ticket backs an amount when the payout is at least that amount no matter
  how the signal hearings turn out (provided just that the hearing relation
  respects the channels).
* A leak is valid in the market, with tolerance, if
  (1) its horizontal velocity already certifies the rank,
  (2) phase-pair quotes backed at dots by tickets are bounded, in aggregate
      expectation, by the energy budget.

A hall is insolvent if valid leaks cannot exist with arbitrarily small
positive tolerance.

The syntax abstracts the SW tests, also using the
technique with positive weights.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}

/-- Leakage field on the ordinary patches, per seat. -/
structure Leak (_H : Hall B T) (W : Wave B) where
  d : T → W.Air (Box n)

namespace Leak

variable (L : Leak H W)

/-- A supported positive leak. -/
structure Nice : Prop where
  calm (s a) : Calm (L.d s a)
  off (s a i z) : z ∉ (H.seat s).life a → L.d s a i z = 0
  pos (s a i z) : (L.d s a i z).PosSemidef

def out (s : T) : W.Air ℝ :=
  fun a i z => (H.seat s).cost H.gear (a.y z) * tr (L.d s a i z)

def output [Fintype T] : W.Air ℝ :=
  fun a i z => ∑ s, L.out s a i z

def velocity [Fintype T] (j : Bool) :=
  H.value (along j L.output)

end Leak

/-- Oriented factor at hit length z and pitch y. -/
def Seat.factor (s : Seat) (y : ℝ) (f : Fork) (z : ℝ) :=
  f.wrap (s.patch.contact y) z * s.h y

/-- Badge to a player's seat, with limiting pitch (zero for axes). -/
structure Badge (_H : Hall B T) where
  index : T
  beam : Beam
  y : ℝ

namespace Badge

variable (b : Badge H) {p : Nat.Primes}

def seat := H.seat b.index

abbrev τ := b.seat.τ b.y
abbrev weight := b.seat.weight H.gear b.y
abbrev right := b.seat.right B
abbrev m := H.gear.m b.seat.patch

def factor := b.seat.factor b.y

/-- Life on its beam at the dot, and pitch limit. -/
structure Present (w : W.Dot p) : Prop where
  life : ∀ᶠ z in w.f, W.pull b.beam z.1 z.2 ∈ b.seat.life (patch p b.beam)
  pitch : Tendsto (fun z => W.pitch b.beam z.1 z.2) w.f (𝓝 b.y)

def d (L : Leak H W) (w : W.Dot p) :=
  w.eval (W.atBeam (L.d b.index) b.beam)

end Badge

/-- Projection key. Its physical component need not be a projection! -/
structure Key (W : Wave B) (p : Nat.Primes) where
  proj : Box n
  op : W.Op p

variable {p : Nat.Primes}

instance : One (Key W p) := ⟨⟨1,1⟩⟩

abbrev Key.localOp (k : Key W p) (i : W.I) (z : W.Ray p i) :
    Matrix (Fin n) (Fin n) (B.D.W (W.k i)) :=
  k.op ⟨i,z⟩

structure Key.Wired [NeZero n] (k : Key W p) (w : W.Dot p) (right : Bool) : Prop where
  channel : Channel w right right k.op k.proj
  crisp (i) : Crisp (k.localOp i)

def Badge.song (b : Badge H) (k : Key W p) : W.Song p :=
  fun z => k.op z * W.song b.seat H.gear b.beam z

/-- One player's statistics at a given vertex. -/
def Badge.stat (b : Badge H) (L : Leak H W) (w : W.Dot p)
    (k : Key W p) (u : ℝ) (f : Fork) (hit : Bool) : Stat (Sq n) where
  h := b.factor f (f.z hit)
  τ := b.τ
  u := u
  proj := k.proj
  d := b.d L w

structure Ticket (H : Hall B T) (W : Wave B) (p : Nat.Primes) (P : Type)
    extends Hammer P where
  b : P → Badge H
  u : P → ℝ
  key : P → Key W p
  probe : Probe (Sq n) P

/-- Eligibility of a relay. -/
structure Tandem (p : Nat.Primes) (f : Fork) (a c : Badge H) : Prop where
  right : a.right = c.right
  rel : a.seat.patch = .rel
  axis : c.seat.patch = .axis f.low p
  room : f.y < Real.exp (if f.low then -a.y else a.y)

namespace Ticket

variable {P : Type} (k : Ticket H W p P)

def slate (L : Leak H W) (w : W.Dot p) : Slate (Sq n) P :=
  ⟨k.toHammer,
    fun i => (k.b i).stat L w (k.key i) (k.u i) k.f (k.hit i),
    k.probe⟩

abbrev song (i) := (k.b i).song (k.key i)

variable [NeZero n]

structure Valid (L : Leak H W) (w : W.Dot p) : Prop where
  slate : (k.slate L w).Valid
  injective : Function.Injective (fun i => (k.b i).index)
  present (i) : (k.b i).Present w
  weight (i) : k.u i ≤ (k.b i).weight
  wired (i) : (k.key i).Wired w (k.b i).right
  relay : Tandem p k.f (k.b k.a) (k.b k.c)
  probe : (k.b k.probe.i).beam ≠ (k.b k.probe.j).beam

/-- Heard player songs (projected by the key) and relay discrepancy.
The m factor clears both at the same rate. -/
structure Heard {m : Type} {w : W.Dot p} (A : Bool → Audio w m)
    (σ : P → Matrix (Sq n) m ℂ) (δ : Matrix (Sq n) m ℂ) : Prop where
  song (i) : A (k.hit i) (k.b i).right (k.song i) ((k.b i).m • σ i)
  relay : A false (k.b k.a).right
    ((k.b k.c).m • k.song k.a - k.song k.c) ((k.b k.c).m • δ)

def Backs [Fintype P] (L : Leak H W) (w : W.Dot p) (v : ℝ) : Prop :=
  ∀ {m : Type} [Fintype m] {A : Bool → Audio w m} {σ δ},
    k.Heard A σ δ → v ≤ (k.slate L w).amount σ δ

end Ticket

variable [NeZero n]

namespace Leak

def Backed (L : Leak H W) (w : W.Dot p) (v : ℝ) : Prop :=
  v ≤ 0 ∨ ∃ (P : Type) (_ : Fintype P) (k : Ticket H W p P),
    k.Valid L w ∧ k.Backs L w v

structure Quote (L : Leak H W) (q : ∀ i, W.Ray p i → ℝ) : Prop where
  calm : Calm q
  backed (w : W.Dot p) : L.Backed w (w.eval q)

/-- Market success: leak certificate and quote cap, with tolerance δ. -/
structure Valid [Fintype T] (L : Leak H W) (δ : ℝ) : Prop extends L.Nice where
  rank : bulk n ≤ H.target δ (L.velocity false)
  capped {q : (l : H.primes) → ∀ i, W.Ray l i → ℝ} : (∀ l, L.Quote (q l)) →
    H.t^2 * (∑ l : H.primes, W.U.mean (W.leg l) (q l)) ≤
      H.ceiling δ (L.velocity false) (L.velocity true)

end Leak

variable [Fintype T]

def Hall.Insolvent (H : Hall B T) : Prop :=
  ∃ δ > 0, ∀ (W : Wave B) (L : Leak H W), ¬ L.Valid δ

def Hall.Solvent (H : Hall B T) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (W : Wave B) (L : Leak H W), L.Valid δ

end OAI.NumberTheory.Langlands.BlochKato.SW
