module
public import OAI.NumberTheory.EllipticRank.Apex.Shape
public import OAI.NumberTheory.RankCircuits.Spectrum.Test

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

namespace Fleet

/-- The retained incidences at an output probe. -/
def kept (j : F.Entry) (s t : F.Slot) :=
  ∃ i, s = F.x j.1 i j.2.2 ∧ t = F.y j.1 j.2.1 i

end Fleet

/-- Slot substitution and degeneration data. -/
structure Stencil (C : Frame S) (F : Fleet) (G : Type) where
  /-- slot window -/
  D : F.Slot → Set C.M
  /-- output window -/
  Z : F.Entry → Set C.M
  slot (s) : C.Window (D s)
  out (j) : C.Window (Z j)
  tag : F.Slot → G
  edge : F.Entry → G → G → Prop
  h : F.I → ℝ
  R : F.Slot → ℝ
  q : ℝ

/-- The old symbol windows. -/
structure Desk (C : Frame S) (I G : Type) where
  U : I → Set C.M
  win (i) : C.Window (U i)
  tag : I → G
  /-- uniform threshold for full readout (`cap` charges this per mass) -/
  d : ℝ

namespace Stencil
variable (J : Stencil C F G)

/-- Term present in the slot-substituted readout. -/
def has (j : F.Entry) (s t : F.Slot) := J.edge j (J.tag s) (J.tag t)

/-- Degeneration scores. -/
structure Scores where
  a : F.Slot → C.M → ℝ
  b : F.Entry → C.M → ℝ
  cont_slot (s) : ContinuousOn (a s) (closure (J.D s))
  cont_out (j) : ContinuousOn (b j) (closure (J.Z j))
  agree : ∀ j s t, Fleet.kept j s t → ∀ p ∈ J.D s, ∀ r ∈ J.D t,
    a s p + a t r = b j (p+r)
  gap : ∀ j s t, J.has j s t → ¬ Fleet.kept j s t →
    ∀ p ∈ J.D s, ∀ r ∈ J.D t, p+r ∈ J.Z j →
      b j (p+r) + 1 ≤ a s p + a t r

/-- Adequate credit certificate. In particular, matrix-product terms
are present and land inside the output window, and scores pick them out. -/
structure Good : Prop where
  compact_slot (s) : IsCompact (closure (J.D s))
  compact_out (j) : IsCompact (closure (J.Z j))
  kept_has : ∀ j s t, Fleet.kept j s t → J.has j s t
  kept_sum : ∀ j s t, Fleet.kept j s t → J.D s + J.D t ⊆ J.Z j
  scores : Nonempty J.Scores
  high (j) : 0 < J.h j
  wet : F.Wet J.R J.q
  rate (s) : J.R s < C.mass (J.D s)

/-- Compatibility with old-symbol data: coverage by the right windows,
and full threshold dominates output thresholds. -/
structure Fits (L : Desk C I G) : Prop where
  cover (s) : ∀ p ∈ closure (J.D s), ∃ i, J.tag s = L.tag i ∧ p ∈ L.U i
  low (j) : J.h j ≤ L.d
  pos : 0 < L.d

/-- Credit claimed against quadratic readout by the `Bank` inequality. -/
def credit := F.payoff J.R J.q J.h

end Stencil

/-- Charge full reads at unit rate per threshold per window mass. -/
def Desk.cap (L : Desk C I G) := ∑ i, L.d * C.mass (L.U i)

end OAI.NumberTheory.EllipticRank.Apex
