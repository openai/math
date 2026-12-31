module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelCoarsen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleProjection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws
import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.Profile.QuotientThin
import OAI.Combinatorics.Langlands.GapSup

/-!
# Sections pass to coarser profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Combinatorics.Langlands

open scoped Ac

open ArithmeticIntersections

private lemma distribute {L M N : Type*}
    [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    [Lattice N] [BoundedOrder N] [Ranked N]
    (p : IndepPair L M N) (x : L) (y z : M) :
    p.left x ⊔ p.right (y ⊓ z) =
      (p.left x ⊔ p.right y) ⊓ (p.left x ⊔ p.right z) := by
  have r (y : M) := rk_sup_add_rk_inf (p.left x) (p.right y)
  simp only [p.rk_inf, p.rk_right] at r
  have h := rk_sup_add_rk_inf (p.left x ⊔ p.right y) (p.left x ⊔ p.right z)
  rw [sup_sup_sup_comm, sup_idem, ← map_sup] at h
  apply eq_of_le_of_rk_ge
  · rw [map_inf]
    exact le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
  · have e (t : ℝ) := congrArg (t * ·) (rk_sup_add_rk_inf y z)
    linarith only [h, r y, r z, r (y ⊔ z), r (y ⊓ z), e (rk x), e (rk (⊤ : L))]

open Filter Topology _root_.MeasureTheory TimeGroup

variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {R : Arith} {P : PrimePlaces R} {k : KernelSource R G} {s : Sample P G} {m w : ℝ}
variable [SecondCountableTopology G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] {u : Sample P H}
  {A : R.Bundle} {X : A.Cut} {φ : G →ₜ* H}

/-- For a quotient-core cut, the section criterion implies the section
criterion at the quotient (lifting profiles and splitting them along
the compact fiber). -/
theorem IsSection.coarsen (hk : k.RankLaws) (hw : 0 ≤ w) (h : s.Projects u φ)
    (hs : s.Action) (hx : u.Core A X) {Y : Sb (A.gen ⊗ₒ (k.T w).gen)}
    (hy : k.IsSection s w A X Y) :
    (k.coarsen φ).IsSection u w A X Y := by
  intro ε he
  obtain ⟨U,hU,c,hc,hbase⟩ := Profile.eventually_thin.mp (hy ε he)
  filter_upwards [Profile.eventually_pull_thin φ h.surjective hU hc] with f hf z
  let x := u.act A z X
  let g := (f.right z).pull φ
  have e : g.mass = f.mass := by
    rw [Profile.mass_pull _ _ h.surjective, Profile.mass_right]
  rw [← e]
  let P (g : Profile G) := gap Y (x.boxPlus (k.ker w g)) ≤ k.mult * g.mass * ε
  show P g
  apply hf z
  · intro g g' he hg hg'
    have e' : x.boxPlus (k.ker w (g ⊔ g')) =
        x.boxPlus (k.ker w g) ⊓ x.boxPlus (k.ker w g') := by
      rw [hk.ker_sup hw]
      exact distribute (Sb.pair _ _) x _ _
    have hm := Profile.mass_sup_add_mass_inf g g'
    rw [he, Profile.mass_zero, add_zero] at hm
    dsimp only [P]
    rw [e', hm, mul_add, add_mul]
    exact (gap_inf₂_right ..).trans (add_le_add hg hg')
  · intro g y hey hthin
    have e' := h.quotient.act hs hx y
    rw [hey] at e'
    have ht : (g.right y⁻¹).Thin U c 1 := by
      simpa using (Profile.thin_right y⁻¹).mpr hthin
    simpa [test, ← e'] using hbase _ ht y

theorem sections_coarsen [R.Coherent] (hk : k.RankLaws) (hw : 0 ≤ w)
    (h : s.Projects u φ) (hs : s.Action)
    (ha : k.SectionLaws s) (hb : (k.coarsen φ).SectionLaws u) (hx : u.Core A X) :
    (k.coarsen φ).sections u w A X = k.sections s w A X := by
  have hxs := h.quotient.core hx
  exact (eq_of_le_of_rk_ge ((hb.le_sections hw hx).mpr
    (IsSection.coarsen hk hw h hs hx (ha.isSection hw hxs)))
    (by rw [hb.rk_sections hw hx, ha.rk_sections hw hxs]; exact le_rfl)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
