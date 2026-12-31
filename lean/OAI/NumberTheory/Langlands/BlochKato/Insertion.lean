module

public import OAI.NumberTheory.Langlands.BlochKato.Yield

/-!
# Independent insertion law

The two-axis packet convolution and vertical window comparison provide
these laws in both the stage engine and each replica engine. API for the
assembly layer, in conjunction with local chamber price laws (grading,
Lipschitz and valve).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {A Y Z : Lab finiteKit} {L : Type}

/-- Common relative slot tray. -/
structure Pitched (B : Surface G) {ι : Type} (f : ι → Age G) : Prop where
  nonneg (j) : 0 ≤ f j
  short (j) : Surface.Short (f j)
  sep : Pairwise fun j j' => f j ⊓ f j' = 0

/-- Marker score via a permutation depending on the hidden label. -/
def swivel (g : Y → Equiv.Perm Z) (c : ℝ) : Tone (Y.prod Z) :=
  Tone.single (fun yz : Y.prod Z => g yz.1 yz.2) c

def Engine.sing {ι : Type} [Fintype ι] (E : Engine B)
    (f : ι → Age G) (t : ι → Tone A) (q : E.remote.Refs A) :=
  E.pay ⟨Script.chart (fun j => B.rel (f j)) t, q⟩

/-- Only remote entries in orientation `i`. -/
def Remote.OneSide {X : Geo finiteKit} (R : Remote B X) (i : Bool) (q : R.Refs A) : Prop :=
  ∀ p, q (!i) p = 0

namespace Engine

/-- Independent insertions on common trays.

Passive case: arbitrary (even noncoarse) profiles; insert only one-sided
pure rig. Active: coarse slots, masked markers.

This variant allows signed tones in the base. -/
structure Insertion (E : Engine B) (S : Stencil G L) : Prop where
  passive {ι : Type} [Fintype ι] {A Y : Lab finiteKit} {f : ι → Age G}
      (hf : Pitched B f)
      {t : ι → Tone A} (ht : ∀ j, (t j).Good) (q : E.remote.Refs A)
      {r : E.remote.Refs Y} {i} (hr : E.remote.OneSide i r) :
    E.sing f (fun j => Tone.product (t j) 0) (E.remote.tens q r) =
      E.sing f t q
  active {ι : Type} [Fintype ι] {A Y Z : Lab finiteKit} {f : ι → Age G}
      (hf : Pitched B f) (coarse : ∀ j, S.Coarse (f j))
      {t : ι → Tone A} (ht : ∀ j, (t j).Good) (q : E.remote.Refs A)
      {r : E.remote.Refs Y} {i} (hr : E.remote.OneSide i r)
      (g : ι → Y → Equiv.Perm Z) {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) :
    let u j := swivel (g j) (c j)
    let s := E.remote.tens r (A' := Z) 0
    E.sing f (fun j => Tone.product (t j) (u j)) (E.remote.tens q s) - E.sing f t q
      ∈ Set.Icc (E.sing f u s) (E.face (∑ j, c j • f j) Z)

end Engine
end OAI.NumberTheory.Langlands.BlochKato
