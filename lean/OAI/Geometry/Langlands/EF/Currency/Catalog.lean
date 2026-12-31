module

public import OAI.Geometry.Langlands.EF.Currency.Plan
public import OAI.Geometry.Langlands.EF.Currency.Joint
import OAI.Geometry.Langlands.EF.DSLOps

/-!
Composing the two patterns.

A catalog records amplifier caps (independent of debt coefficient);
an event is a choice of the first bin, then a bin in the corresponding
second pattern. A Year is a batch of amplified substitutions at common
parameters. For each event, compose to get final chain gates.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

variable {k Z : ℕ}

abbrev Span (p : Plan k Z) := {h : ℕ // h = p.H ∨ h = 1}

namespace Span

variable {p : Plan k Z}

lemma le (h : Span p) : h.val ≤ p.H := by
  rcases h.property with e|e
  · rw [e]
  · rw [e]; exact p.H_gt.le

lemma pos (h : Span p) : 0 < h.val := by
  rcases h.property with e|e
  · rw [e]; exact Nat.zero_lt_of_lt p.H_gt
  · rw [e]; exact Nat.zero_lt_succ _

instance : Finite (Span p) :=
  Finite.of_injective (fun h => (⟨h.val, Nat.lt_succ_of_le h.le⟩ : Fin (p.H+1)))
    (fun _ _ e => Subtype.ext (congrArg Fin.val e))

end Span

structure Catalog (p : Plan k Z) where
  U : ℕ
  cap : Span p → p.first.Bin U → ℕ

abbrev FinalEdges (k h : ℕ) :=
  Joint.Outer (Fin h) (Axis k) (Arc k × Arc k) (Links (Chain k h) Empty)

def Plan.wires (p : Plan k Z) (h : ℕ) : FinalEdges k h → Bool → Chain k h :=
  Joint.ends place p.first.supply (p.second h 0).supply

def leg {h : ℕ} : Fin h × PortEdge k → Bool → Chain k h :=
  Joint.ports place port

def Plan.band (p : Plan k Z) (v h : ℕ) :=
  Joint.copies (Fin h) (p.size v)

variable {p : Plan k Z} (c : Catalog p)

abbrev Plan.redeem (p : Plan k Z) (h : Span p) {U : ℕ} (b : p.first.Bin U) :=
  p.second h.val (fun a => b.widths (.inl a))

abbrev Catalog.Base := p.first.Bin c.U

abbrev Catalog.Next (h : Span p) (b : c.Base) :=
  (p.redeem h b).Bin (c.cap h b)

abbrev Event (h : Span p) := Σ b : c.Base, c.Next h b

def Event.size {c : Catalog p} {h : Span p} (e : Event c h) (n : ℕ) :
    FinalEdges k h.val → ℕ :=
  Joint.size (Fin h.val) (scale n e.1.widths) (scale n e.2.widths)

structure Year (ε : ℝ) (n v d vol : ℕ) where
  first : p.first.Expansion c.U ε n d vol (p.size v)
  second (h : Span p) (b : c.Base) :
    (p.redeem h b).Expansion (c.cap h b) ε n d vol
      (Joint.coins (Fin h.val) (scale n b.widths))

abbrev Knob (d h : ℕ) := (Fin h → Shift d) × Shift d

def Knob.level {d h : ℕ} (s : Knob d h) :=
  (∑ i, Currency.level (offset (s.1 i))) + Currency.level (offset s.2)

namespace Year

variable {c} {ε : ℝ} {n v d vol : ℕ}
    (y : Year c ε n v d vol) {h : Span p}

def gates (e : Event c h) (s : Knob d h.val) :
    Gates leg (p.wires h.val) (p.band v h.val) (e.size n) :=
  Joint.join (f := place)
    (fun i => y.first.gates e.1 (s.1 i))
    ((y.second h e.1).gates e.2 s.2)

lemma substitute (b : c.Base) (s : Fin h.val → Shift d) (u : Pegs (p.band v h.val)) :
    Soft (fun t : c.Next h b × Shift d => offset t.2)
      (∏ᶠ i, (y.first.gates b (s i)).value (Joint.arc u i))
      (fun t => (y.gates (h := h) ⟨b,t.1⟩ (s,t.2)).value u) :=
  Joint.substitute (f := place) (fun i => y.first.gates b (s i)) u
    (fun t : c.Next h b × Shift d => (y.second h b).gates t.1 t.2) (y.second h b).identity

def weight (k h : ℕ) : ℕ := Nat.card (Fin h × Arc k) + 1

lemma small (e : Event c h) :
    Joint.Small (weight k h.val * vol) (y.gates e) := by
  refine Joint.small_join (α := Knob d h.val) (f := place)
    (firstGates := fun i s => y.first.gates e.1 (s.1 i))
    (secondGates := fun s => (y.second h e.1).gates e.2 s.2) ?_ ?_
  · intro i v
    have r : Rewire (fun s : Knob d h.val => s.1 i) := (Rewire.eval i).comp .fst
    exact (y.first.tv _ v).rewire (.pair (r.comp .fst) .snd)
  · intro v
    exact ((y.second _ _).tv _ v).rewire (.pair (.comp .snd .fst) .snd)

lemma fees (e : Event c h) (s : Knob d h.val) {u} (hn : (y.gates e s).value u ≠ 0) :
    h.val * p.first.charge (scale n e.1.widths) +
        (p.redeem h e.1).charge (scale n e.2.widths)
      ≤ n * p.bill h.val + ε * s.level := by
  obtain ⟨arc, chain⟩ := Joint.live (f := place)
    (fun i => y.first.gates e.1 (s.1 i)) ((y.second h e.1).gates e.2 s.2) hn
  obtain ⟨_, _, ne⟩ := chain (0, none)
  have first := Finset.sum_le_sum (s := Finset.univ) (fun i _ => by
    obtain ⟨_, _, ne⟩ := arc i (false, none)
    exact y.first.charge _ _ ne)
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at first
  refine (add_le_add first ((y.second h e.1).charge _ _ ne)).trans (le_of_eq ?_)
  rw [Plan.bill, Knob.level, Nat.cast_add, Nat.cast_sum,
    show (p.second h.val 0).fund = (p.redeem h e.1).fund from rfl]
  ring

end Year

end OAI.Geometry.Langlands.EF.Currency
