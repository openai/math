module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bureau
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spacing
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator

/-!
# Generic horizontal agenda

Assume a deterministic family of yearwise quotes, local in the
colors. For each word, choose the quote indexed by a size bound on
its colors. The index stabilizes in any eligibility test; assuming
coherence of the quotes, eligibility on the full palette will be the
same as testing at any common sufficiently large index. This design
makes palette extension literal, even before passing to microscopic
rates and epochs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Grove
open Tender

variable {B : Backdrop} {W : WireSys B.N}

variable (g)

def Room (U : UFrame I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (N : ℕ) :=
  ∀ᶠ i in U.f, Spacing.size g x.shape (x.colors i) ≤ N

abbrev sched (X : Col → g.clock.Color) : Schedule g.clock :=
  ⟨fun _ => false, X, fun _ => 0, 0⟩

variable (B W) in
structure Tree where
  farm : ℕ → (Col → g.clock.Color) → Quote g.setup W

namespace Tree

variable {g} (t : Tree g B W)

abbrev crop (N : ℕ) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) :
    Purse g.setup (fun _ : I => W) :=
  fun i => t.farm N (x.colors i)

def harvest (X : Col → g.clock.Color) : Quote g.setup W :=
  fun w => t.farm (Spacing.size g w.forget.face X) X w

abbrev purse (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) :
    Purse g.setup (fun _ : I => W) :=
  fun i => t.harvest (x.colors i)

def bureau (q : Fuel) : Bureau g Unit (B.script g.setup W) where
  request _ _ X := ⟨agenda (t.harvest X), q.regulator (sched g X)⟩

def OnSite : Prop :=
  ∀ (N : ℕ) {X Y : Col → g.clock.Color} {w : Sigils}, (∀ a ∈ w.forget.face, X a = Y a) →
    t.farm N X w = t.farm N Y w

structure Author (s : Stage g.d.N) : Prop where
  site : t.OnSite
  refines {I : Type} {U : UFrame I} {x} {N M} :
    g.Variegated s U x → Room g U x N → Room g U x M →
      Refines (t.crop N x) (t.crop M x) U x.shape
  ripe {I : Type} {U : UFrame I} {x} {N} :
    g.Variegated s U x → Room g U x N → Ripe (t.crop N x) U x.shape

end Tree
end Grove
end OAI.NumberTheory.Langlands.ArithmeticShtukas
