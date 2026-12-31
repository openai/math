module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Sandwich
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Tail
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom.CutFar

/-!
# Marked RR abstract result

Verify numerical book assumptions from the DC properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter
open scoped Topology

namespace InvoiceRR

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] {t : Bed P S ℝ}
  {E : Point} {F : Fabric E.R (Twist P S)} {a : Roads S} {k : Finset ℕ → ℝ}

lemma invoice (rug : t.rug = 0) (b : ∀ i, 0 < t.b i)
    (loom : F.Loom t a) (boost : F.Boost t a)
    (fin : ∀ ⦃L⦄, Forest a L → ∀ d, (F.slot L d).EulerFinite)
    (brackets : Brackets F t k) : F.Invoice t a k := by
  suffices ∃ B : Book t a k, B.χ = fun L d => (F.slot L d).euler by
    obtain ⟨B,hB⟩ := this
    intro l hl hl' I hs d hd free
    simpa only [hB] using (B.pays hl hl' hs hd free)
  exact ⟨{
    χ := fun L d => (F.slot L d).euler
    ok := loom.ok
    diff := by
      intro l c hl d
      have mon := loom.route_head hl
      exact eq_sub_of_add_eq' ((mon.short d).euler (fin hl.2.2.forest _) (fin hl.forest _)).symm
    disjoint := by
      intro l hl i p q hm hpq d
      have crt := (loom.covered i hpq).symm
      have le : d ≤ d + mark i q := le_add_of_nonneg_right crt.left
      have bij := crt.bijective_left l.cuts_finite (loom.reg hl.forest)
        (F.guard_mem hm crt.right) le rfl
      exact ((F.up _ le).quasi_of_bijective bij).euler.symm
    zero := by
      intro l hl hl' d free i hi hw
      exact DC.euler_zero (boost.van_spectator rug hl hl' free (fun i => (b i).le) hi hw)
    lead := brackets.lead loom.toAligned (by simpa [rug]) (fin ⟨.nil, trivial, rfl⟩)
  }, rfl⟩

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
