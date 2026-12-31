module

public import OAI.NumberTheory.Langlands.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.RatSub

/-!
# Intervals for the splitting application (reader bridge)

The rational category instance in `Arith.Splitting` interprets intervals
using presentations by a mono (upper endpoint) and epi (kernel within
upper endpoint = lower endpoint), in RatCat. For clarity here are checks
that *over the generic category*:

* Every interval of rational cuts has such a presentation.
* Arrows are precisely those with graph rational on taking preimage.
* Adding a spectator has the transparent interpretation indicated by
  tensoring the interval and its arrows.

Together with `rat_short`, length definition, this explains the use of
the rational realm.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich

open Arith
open scoped Ac

variable {R : Arith}

/-- Interval in `B`, with value object `A`. -/
structure Presentation (B A : R.Bundle) where
  U : R.RatCat
  inc : Mor U B.inRat
  quo : Mor U A.inRat
  mono : inc.Monic
  epi : quo.Epic

namespace Presentation

open CategoryTheory.Langlands

variable {B A B' A' : R.Bundle} (p : Presentation B A)
local notation "G" => R.ratClass.gen

def i : Mor (G p.U) B.gen := (G).map p.inc
def q : Mor (G p.U) A.gen := (G).map p.quo

theorem monic : p.i.Monic := rat_exact.map_monic p.mono
theorem epic : p.q.Epic := rat_exact.map_epic p.epi

def lo : B.Cut := p.i.push p.q.ker
def hi : B.Cut := p.i.range

theorem lo_le_hi : p.lo ≤ p.hi := p.i.push_le_range _

theorem lo_eq : p.lo = (G).sub (p.inc.push p.quo.ker) := by
  rw [rat_exact.sub_push, rat_exact.sub_ker]
  rfl

theorem hi_eq : p.hi = (G).sub p.inc.range :=
  (rat_exact.sub_range _).symm

theorem lo_rational : B.Rational p.lo := by
  rw [p.lo_eq]; exact B.rational_ratSub _

theorem hi_rational : B.Rational p.hi := by
  rw [p.hi_eq]; exact B.rational_ratSub _

theorem realize (u v : B.Cut) (hu : B.Rational u) (hv : B.Rational v) (h : u ≤ v) :
    ∃ (A : R.Bundle) (p : Presentation B A), p.lo = u ∧ p.hi = v := by
  obtain ⟨s,rfl⟩ := (B.rational_iff_ratSub _).mp hu
  obtain ⟨t,rfl⟩ := (B.rational_iff_ratSub _).mp hv
  have le : s ≤ t := rat_faithful.sub_le_sub.mp h
  let k := t.incl.pull s
  refine ⟨k.quot, ⟨_, t.incl, k.proj, t.incl_monic, k.proj_epic⟩, ?_, ?_⟩
  · erw [lo_eq]
    change (G).sub (t.incl.push k.proj.ker) = _
    rw [Sb.ker_proj]
    unfold k
    rw [Mor.push_pull, Sb.range_incl, inf_eq_left.mpr le]
  · erw [hi_eq]
    change (G).sub t.incl.range = _
    rw [Sb.range_incl]

theorem covered [R.NeutralTensor] {V : R.N} (s : Presentation (R.ofN V) A) :
    R.nRat.Covered A.inRat :=
  ⟨V, s.U, s.inc, s.quo, s.mono, s.epi⟩

theorem covered_iff [R.NeutralTensor] :
    R.nRat.Covered A.inRat ↔ ∃ V : R.N, Nonempty (Presentation (R.ofN V) A) :=
  ⟨fun ⟨_,_,_,_,m,e⟩ => ⟨_,⟨⟨_,_,_,m,e⟩⟩⟩, fun ⟨_,⟨s⟩⟩ => s.covered⟩

theorem arrow_iff (p' : Presentation B' A') (f : Mor A.gen A'.gen) :
    (∃ g : Mor A.inRat A'.inRat, (G).map g = f) ↔
    (B.bip B').Rational ((bip.map p.i p'.i).push
      ((bip.map p.q p'.q).pull f.graph)) := by
  refine Iff.trans (b := A.Rat A' f)
    ⟨fun ⟨g,h⟩ => h ▸ Bundle.rat_arrow g, fun h => ⟨h.arrow, rfl⟩⟩ ?_
  exact (A.bip A').rational_interval_iff (B := B.bip B')
    (bip.monic_map p.mono p'.mono) (bip.epic_map p.epi p'.epi) f.graph

def tensor (W : R.Bundle) : Presentation (B.tensor W) (A.tensor W) :=
  ⟨_, p.inc ▷ₐ W.inRat, p.quo ▷ₐ W.inRat,
    (tRight_exact W.inRat).map_monic p.mono, (tRight_exact W.inRat).map_epic p.epi⟩

variable (W : R.Bundle)

theorem map_whisker (f : Mor A.inRat A'.inRat) :
    (G).map (f ▷ₐ W.inRat) = (G).map f ▷ₐ W.gen := rfl

theorem tensor_i : (p.tensor W).i = p.i ▷ₐ W.gen := rfl

theorem tensor_q : (p.tensor W).q = p.q ▷ₐ W.gen := rfl

theorem tensor_lo : (p.tensor W).lo = (tRight W.gen).sub p.lo := by
  unfold lo
  rw [(tRight_exact _).sub_push, (tRight_exact _).sub_ker]
  rfl

theorem tensor_hi : (p.tensor W).hi = (tRight W.gen).sub p.hi :=
  ((tRight_exact W.gen).sub_range p.i).symm

/-- Tensoring presentations in neutrals with neutral spectators is
of course the same operation. The new ambient is again neutral. -/
def spectator [R.NeutralTensor] {V : R.N}
    (s : Presentation (R.ofN V) A) (N : R.N) :
    Presentation (R.ofN (V ⊗ₒ N)) (A.tensor (R.ofN N)) :=
  s.tensor _

end Presentation
end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
