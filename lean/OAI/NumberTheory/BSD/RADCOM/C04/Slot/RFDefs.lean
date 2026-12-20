module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.TapeDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Filter Topology

variable {W : Coh} [W.Here]

/-- Diagram identities, tape, rank, period isomorphisms. -/
structure BaseRF (F : W.C.RF) (P : GoodSet) : Prop extends F.RFLaws P where
  tape : F.tape.IsTape P
  bundle_S (B : Box) (w : ℝ) : W.Bundle (F.S B w)
  rank_S (B : Box) (w : ℝ) : W.r (F.S B w) = F.ρ * B.mass
  period {p : Nat.Primes} (hp : p ∈ P) {h : ℝ}
      {ι : Type} [Finite ι] {A : ι → Box} (part : Box.Period p h A) :
    (W.place p).LocalIso (F.joint A (h * logPrime p))

/-- Weakened package supporting period arguments, in particular
prior to the upper depth proof. -/
structure PeriodRF (F : W.C.RF) (P : GoodSet) : Prop extends F.BaseRF P where
  other (B : Box) {p q : Nat.Primes} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
      {u v : ℝ} (hu : u ≤ v) :
    (W.place p).LocalIso ((F.slot B).rad q u v)

structure SharpRF (F : W.C.RF) (P : GoodSet) : Prop extends F.PeriodRF P where
  sharp (B : Box) {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    (W.place p).Sharp (F.S B u) (F.S B v) ((F.slot B).rad p u v)
      (B.lowDepth p (v - u)) (B.highDepth p (v - u))

/-- Weak restriction family. -/
structure WeakRF (F : W.C.RF) (P : GoodSet) : Prop extends F.SharpRF P where
  bound : ∃ K, F.Bound K
  crossing {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
      {B A : Box} (align : Box.Aligned p d B A) :
    ∀ᶠ w in atTop,
      ((W.place p).redArr d (F.eval B w)).ker ≤ ((W.place p).redArr d (F.eval A w)).ker

/-- Restriction family. -/
structure IsRF (F : W.C.RF) (P : GoodSet) : Prop extends F.WeakRF P where
  full (B : Box) : Tendsto (F.defect B) atTop (𝓝 0)

namespace BaseRF

variable {F : W.C.RF} {P : GoodSet} (h : F.BaseRF P)
include h

theorem rank_T (w : ℝ) : W.r (F.T w) = F.ρ * max w 0 :=
  h.tape.rank w

theorem bundle_T (w : ℝ) : W.Bundle (F.T w) :=
  h.tape.bundle w

theorem rank (i : SlotV) : W.r (F.obj i) = F.ρ * i.scale := by
  cases i with
  | tape w => exact h.rank_T w
  | slot B w => exact h.rank_S B w

theorem bundle (i : SlotV) : W.Bundle (F.obj i) := by
  cases i with
  | tape w => exact h.bundle_T w
  | slot B w => exact h.bundle_S B w

end BaseRF

/-- Specification of the crossing. -/
structure IsCross (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box)
    (m : ℝ → W.C.Arr) : Prop where
  on (w : ℝ) : m w :ₒ (W.place p).red d (F.S B w) ⟶ (W.place p).red d (F.S A w)
  eval (w : ℝ) :
    m w ⊚ (W.place p).redArr d (F.eval B w) = (W.place p).redArr d (F.eval A w)
  rad (q : Nat.Primes) (u v : ℝ) :
    m v ⊚ (W.place p).redArr d ((F.slot B).rad q u v) =
     (W.place p).redArr d ((F.slot A).rad q u v) ⊚ m u

open Classical in
/-- Crossing on reductions (determined for weak restriction families
and valid parameters). -/
def cross (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box) : ℝ → W.C.Arr :=
  if h : ∃ m, F.IsCross p d B A m then h.choose
  else fun w ↦ ((W.place p).red d (F.S B w)).zero ((W.place p).red d (F.S A w))

theorem cross_on (F : W.C.RF) (p : Nat.Primes) (d : ℝ) (B A : Box) (w : ℝ) :
    F.cross p d B A w :ₒ (W.place p).red d (F.S B w) ⟶ (W.place p).red d (F.S A w) := by
  unfold cross
  split
  · rename_i h
    exact h.choose_spec.on w
  · exact ⟨rfl,rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
