module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.SynchronizedClass
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules

/-! Pair, rack and window closure. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

open ValuedLattice
namespace SynchronizedClass.Sync

variable {ρ : ★ℝ} {I : Type*} {b : I → ValuedLattice ρ} {T : SynchronizedClass b} {J K : Band}
variable {m n : Ix}

lemma restrict {x : ObjectFamily b (J.wire m)} (h : T.Sync x) (e : K ≤ J) :
    T.Sync (fun i => ValuedLattice.restrict K (x i)) :=
  h.residue (.band _ e)

lemma pair {x : ObjectFamily b (J.wire m)} {y : ObjectFamily b (J.wire n)}
    (h : T.Sync x) (g : T.Sync y) : T.Sync (fun i => ValuedLattice.pair (x i) (y i)) :=
  (h.prod g).push (J.merge _ _) ((J.merge_bij m n).2.small T.nonneg (h.prod g).small)

lemma fold {A : Wire} (s : A.Small ρ) {ι : Type*} {x : ι → ObjectFamily b A}
    (h : ∀ t, T.Sync (x t)) (l : Finset ι) :
    T.Sync (fun i => l.sup (fun t => x t i)) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp; exact T.bot s
  | insert a l _ ih => simpa using (h a).sup ih

lemma rack {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {x : i → ObjectFamily b (J.line Unit)} (s : (J.line i).Small ρ)
    (h : ∀ t, T.Sync (x t)) :
    T.Sync (fun a => ValuedLattice.rack (fun t => x t a)) :=
  fold s (fun t => (h t).push (J.send t) s) Finset.univ

end SynchronizedClass.Sync

end OAI.AlgebraicGeometry.ZilberPink.Availability
