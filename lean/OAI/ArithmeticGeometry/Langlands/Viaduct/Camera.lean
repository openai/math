module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# The comparison experiment: indices and the low system

Foundation for P5 §§7–9. The high system is simply the wire system
`B.R.wires` of the base.

* A `Band` is an interval of offsets. The `Camera` fixes all parameters,
  in particular offset `s` and sequence of bands shrinking there; the
  `frame` gives the three successive limits: first the `n` limit,
  then the band limit, then the aperture limit.
* `Negative`: ultrapower **on cuts**, with the low subsystem given
  by cheap representatives.
* `overlap`: mean over primes in a band, through a given aperture,
  using ordinary reductions. The basic quantity relating the limit law
  to the window's worth of ordinary arithmetic information.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter Topology
open ArithmeticIntersections
open scoped Ac

/-- A bounded interval of positive length. -/
structure Band where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  offsets : Set ℝ
  sub : offsets ⊆ Set.Icc lo hi
  full : Set.Ioo lo hi ⊆ offsets

namespace Band

variable (I : Band)

def length := I.hi - I.lo

theorem length_pos : 0 < I.length := sub_pos.mpr I.lt

theorem bddAbove : BddAbove I.offsets := ⟨_, fun _ hx => (I.sub hx).2⟩

theorem bddBelow : BddBelow I.offsets := ⟨_, fun _ hx => (I.sub hx).1⟩

def win (n : ℕ) : Finset Nat.Primes := returnWindow n I.offsets

def mass (n : ℕ) := ∑ p ∈ I.win n, deltaPrime p

theorem mem_win {n : ℕ} {p : Nat.Primes} :
    p ∈ I.win n ↔ logPrime p - n ∈ I.offsets :=
  mem_returnWindow I.bddAbove

end Band

def aperture (k : ℕ) := (2 : ℝ)⁻¹ ^ k

theorem aperture_pos (k : ℕ) : 0 < aperture k :=
  pow_pos (inv_pos.mpr (by norm_num)) _

def dur (k : ℕ) (p : Nat.Primes) := aperture k * deltaPrime p

theorem dur_pos (k : ℕ) (p : Nat.Primes) : 0 < dur k p :=
  mul_pos (aperture_pos _) (deltaPrime_positive _)

/-- Parameters of the limiting experiment. `U`: centers `n`, `V`: bands,
`W`: aperture indices. -/
structure Camera where
  s : ℝ
  U : UFrame ℕ
  V : UFrame ℕ
  W : UFrame ℕ
  center : U.f ≤ atTop
  band : ℕ → Band
  lo : Tendsto (fun j => (band j).lo) V.f (𝓝 s)
  hi : Tendsto (fun j => (band j).hi) V.f (𝓝 s)
  thin : W.f ≤ atTop

abbrev FrameNo := ℕ × ℕ × ℕ

def Camera.frame (c : Camera) : UFrame FrameNo := c.W.prod (c.V.prod c.U)

theorem Camera.eventually_frame {c : Camera} {P : FrameNo → Prop} :
    (∀ᶠ i in c.frame.f, P i) ↔ ∀ᶠ k in c.W.f, ∀ᶠ j in c.V.f, ∀ᶠ n in c.U.f, P (k, j, n) := by
  simp only [Camera.frame, UFrame.eventually_prod]

/-- Window-meet statistic for a pair of high cuts. We divide by
length of the band (asymptotically, its mass) and aperture. -/
def overlap (B : Base) [B.R.NeutralTensor] (I : Band) (k n : ℕ)
    {X : B.R.N} (x y : B.R.wires.pred X) : ℝ :=
  (∑ p ∈ I.win n, rk (
    (B.prime p).canSpec.sp (-dur k p) 0 (B.R.ofN X) x ⊓
    (B.prime p).canSpec.sp (-dur k p) 0 (B.R.ofN X) y)) / (aperture k * I.length)

structure Cheap {B : Base} [B.R.NeutralTensor] (U : UFrame ℕ)
    {X : B.R.N} (x : ℕ → B.R.wires.pred X) : Prop where
  rat (n : ℕ) : (B.R.ofN X).Rational (x n)
  tendsto : Tendsto (fun n => ((B.R.ofN X).d (x n)).toReal) U.f (𝓝 0)

/-- Rank ultrapower of the system of generic cuts, and the low subsystem. -/
structure Negative (B : Base) [B.R.NeutralTensor] (U : UFrame ℕ) where
  big : WireSys B.R.N
  Q : WireSys.UL U (fun _ => B.R.wires) big
  low : big.Sub
  mem {X} (y : big.pred X) : low.mem y ↔ ∃ x, Cheap U x ∧ Q.cls x = y

namespace Negative

variable {B : Base} [B.R.NeutralTensor] {U : UFrame ℕ} (N : Negative B U)

abbrev L := N.low.sys

/-- Any representative, not necessarily cheap. -/
def Rep {X} (y : N.L.pred X) (x : ℕ → B.R.wires.pred X) : Prop :=
  N.Q.cls x = N.low.incl y

theorem exists_cheap {X} (y : N.L.pred X) : ∃ x, Cheap U x ∧ N.Rep y x :=
  (N.mem _).mp (N.low.incl_mem y)

end Negative

/-- Window mass convergence API. -/
class BandKit : Prop where
  tendsto_mass (I : Band) : Tendsto I.mass atTop (𝓝 I.length)

end OAI.ArithmeticGeometry.Langlands.Viaduct
