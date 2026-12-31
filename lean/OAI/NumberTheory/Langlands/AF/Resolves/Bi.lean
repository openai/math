module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.AF.Resolves.Extend
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AF.Resolves.Naturals
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.NaturalBi
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Extending bi-right-exact functors

By iteration in the two variables. To extend right exactness in one variable
when extending to more objects of the other, we use the interchange of cokernels
here in the form of a diagram chase through a codomain presentation.
-/

public section

namespace OAI.NumberTheory.Langlands.AF.Resolves

open scoped Ac

variable {C D A E : Ac} [Abel D] [Abel E] {i : AF C D} (hi : i.Resolves)

include hi

theorem rightExact_nat {F G H : AF D E}
    (hf : F.RightExact) (hg : G.RightExact) (hh : H.RightExact)
    (α : AT F G) (β : AT G H)
    (he : ∀ x, ExactA (α.app (i x)) (β.app (i x)) ∧ (β.app (i x)).Epic)
    (X : D) :
    ExactA (α.app X) (β.app X) ∧ (β.app X).Epic := by
  obtain ⟨y, p, hp⟩ := hi.cover X
  obtain ⟨z, k, hk⟩ := hi.present hp
  obtain ⟨gh, gp⟩ := hg hk.exact hp
  obtain ⟨hh', hp'⟩ := hh hk.exact hp
  have h₁ : (α.app X).range = (G.map p).push (α.app (i y)).range := by
    rw [← Mor.range_seq, ← α.natural, (hf.map_epic hp).range_seq]
  have h₂ : (H.map p).ker = (β.app (i y)).push (G.map p).ker := by
    rw [← hh'.range, ← gh.range, ← Mor.range_seq, β.natural, (he z).2.range_seq]
  constructor
  · rw [ExactA.iff_range, ← gp.pull_injective.eq_iff, h₁, Mor.pull_push, ← Mor.ker_seq,
      β.natural, Mor.ker_seq, h₂, Mor.pull_push, (he y).1.range, sup_comm]
  · have e := (he y).2.seq hp'
    rw [← β.natural] at e
    exact e.of_seq

variable {B : Ac} [Abel B] {j : AF A B}

/-- Extend in the first variable, retaining relative right exactness in the second. -/
theorem lift_first (F : BiAF C A E)
    (h₁ : ∀ a, i.RelRightExact (F.right a))
    (h₂ : ∀ x, j.RelRightExact (F.left x)) :
    ∃ G : BiAF D A E,
      (∀ a, (G.right a).RightExact) ∧ (∀ x, j.RelRightExact (G.left x)) ∧
      Nonempty (BiAI (G.pre i (id A)) F) := by
  obtain ⟨G, hg, ⟨e⟩⟩ := (hi.naturals E).lift_bi F (fun _ => RightExact)
    (fun _ _ k => k) (fun a => hi.lift_right (h₁ a))
  refine ⟨G, hg, ?_, ⟨e⟩⟩
  intro X a b c f g h
  refine hi.rightExact_nat (hg a) (hg b) (hg c) (G.rightAT f) (G.rightAT g) ?_ X
  intro x
  have nat {u v} (k : Mor u v) :
      (F.left x).map k ≫ₐ (e.symm.app x v).hom =
        (e.symm.app x u).hom ≫ₐ G.map (aid (i x)) k := by
    rw [← i.map_aid]
    exact e.symm.natural (aid x) k
  obtain ⟨he, hp⟩ := h₂ x h
  exact ⟨he.of_iso _ _ _ (nat f) (nat g), hp.of_iso _ _ (nat g)⟩

theorem lift_bi (hj : j.Resolves) (F : BiAF C A E)
    (h₁ : ∀ a, i.RelRightExact (F.right a))
    (h₂ : ∀ x, j.RelRightExact (F.left x)) :
    ∃ G : BiAF D B E,
      (∀ a, (G.right a).RightExact) ∧ (∀ x, (G.left x).RightExact) ∧
      Nonempty (BiAI (G.pre i j) F) := by
  obtain ⟨G, g₁, g₂, ⟨e⟩⟩ := hi.lift_first F h₁ h₂
  obtain ⟨H, k₁, k₂, ⟨u⟩⟩ := hj.lift_first (j := id D) G.flip g₂
    (fun a => rightExact_iff.mp (g₁ a))
  exact ⟨H.flip, fun b => rightExact_iff.mpr (k₂ b), k₁, ⟨(u.flip.pre i (id A)).trans e⟩⟩

end OAI.NumberTheory.Langlands.AF.Resolves
