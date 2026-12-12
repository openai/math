module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile
import OAI.AlgebraicGeometry.ZilberPink.Period.PairGood

/-!
# Props through powers

AffineSystem safety (Low's "Safe" criterion) through powers;
goodness and Tate.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

@[expose] def Safe {i : FI} (X : AffineSystem i) (c : ℕ) :=
  ∀ j, ReturnEstimates.Safe c X.base (X.U j)

private lemma inter {i : FI} {c : ℕ} {A U V : Set (i → ℂ)}
    (h : ReturnEstimates.Safe c A U) (t : ReturnEstimates.Safe c A V) :
    ReturnEstimates.Safe c A (U ∩ V) where
  openAlong hx hs := Filter.inter_mem (h.openAlong hx hs.1) (t.openAlong hx hs.2)
  table hx hy e hs := ⟨h.table hx hy e hs.1,t.table hx hy e hs.2⟩
  margin hx hy hp hc hr hs :=
    ⟨h.margin hx hy hp hc hr hs.1,t.margin hx hy hp hc hr hs.2⟩

open AffineSystem in
lemma Safe.pair {i j k : FI} {X : AffineSystem i} {Y : AffineSystem j} {c}
    (h : Safe X c) (t : Safe Y c) (e : k ≃ (i ⊕ j)) :
    Safe (X.pair Y e) c := by
  intro p
  apply inter
  · exact (h p.1).pull (e.symm.injective.comp Sum.inl_injective)
      (fun x hx => ((pair_mem_base_iff ..).mp hx).1)
  · exact (t p.2).pull (e.symm.injective.comp Sum.inr_injective)
      (fun x hx => ((pair_mem_base_iff ..).mp hx).2)

lemma Safe.power (i : FI) {X : AffineSystem (keys i 1)} {c} (h : Safe X c) (n : ℕ) :
    Safe (reprise i X n) c := by
  induction n with
  | zero => rwa [reprise]
  | succ n ih => rw [reprise]; exact ih.pair h _

lemma reprise_good (i : FI) {X : AffineSystem (keys i 1)} (h : X.Good) (n : ℕ) :
    (reprise i X n).Good := by
  induction n with
  | zero => rwa [reprise]
  | succ n ih => rw [reprise]; exact ih.pair h _

lemma reprise_tate (i : FI) {X : AffineSystem (keys i 1)} (h : X.HasTate) (n : ℕ) :
    (reprise i X n).HasTate := by
  cases n with
  | zero => rwa [reprise]
  | succ n => rw [reprise]; exact h.pair_right _

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
