module

public import OAI.NumberTheory.EffectiveVojta.Problem
public import OAI.NumberTheory.EffectiveVojta.Presentation.Existence
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Vojta.FixedRank.Comparison

/-!
# Projective input data

On a projective variety the identity serves as the modification. Transporting
a height presentation along a bundle isomorphism preserves the generating sections.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ sp K}

theorem isProper_of_projective (h : OAI.NumberTheory.Vojta.Projective π) : IsProper π :=
  have := (Comparison.projective_iff _).mp h
  IsProjective.isProper π

theorem Problem.properY (P : Problem) : IsProper (P.f ≫ P.π) :=
  isProper_of_projective P.projective

theorem Problem.proper_f (P : Problem) : IsProper P.f :=
  have := P.properY
  have := P.proper
  IsProper.of_comp P.f P.π

theorem Problem.birat (P : Problem) : Birat P.f := by
  have := P.integral
  have := P.integralY
  obtain ⟨a, ha, ne⟩ := P.nonempty
  have := P.iso_over a ha
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, -⟩ := (P.f ∣_ a.U).surjective ⟨x, hx⟩
  have := Opens.isDominant_ι (a.U.isOpen.dense ⟨x, hx⟩)
  have := Opens.isDominant_ι ((P.f ⁻¹ᵁ a.U).isOpen.dense ⟨y.val, y.property⟩)
  refine ⟨_, (P.f ⁻¹ᵁ a.U).ι, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← morphismRestrict_ι]
    infer_instance
  · rw [← morphismRestrict_ι]
    infer_instance

/-- Given a presentation using any log canonical line, one has a
presentation using the chosen `FixedRank.logCanonicalBundle`, with **exactly** the same
generators (hence identical code semantics and heights). -/
theorem presentation_logCanonicalBundle [NumberField K] [IsProper π] [Smooth π] [IsIntegral X]
    {D : X.IdealSheafData} (nc : HasNormalCrossings D) {L : X.Modules} (can : FixedRank.IsLogCanonicalBundle π D L)
    (f : Y ⟶ X) (H : Presentation (pb f L)) :
    ∃ H' : Presentation (pb f (FixedRank.logCanonicalBundle π D)), H'.pos = H.pos ∧ H'.neg = H.neg := by
  obtain ⟨e⟩ := (((FixedRank.logFacts π).canonical D nc).2 L).mp can
  exact ⟨H.rebase ((Scheme.Modules.pullback f).mapIso e.symm), rfl, rfl⟩

variable [NumberField K] [IsIntegral X] [Smooth π]
  (projective : OAI.NumberTheory.Vojta.Projective π)
  {D : X.IdealSheafData} (nc : HasNormalCrossings D)
  {L : X.Modules} (line : IsLine L) (big : Big π L)
  (hKD : Presentation (FixedRank.logCanonicalBundle π D)) (hA : Presentation L)
  (contact : Contact π D.support)
  (patches : List (Patch π)) (cover : ∀ x : X, ∃ a ∈ patches, x ∈ a.U)
  {b : ℕ} (hb : 1 ≤ b) {ε : ℚ} (hε : 0 < ε)

/-- Use projective input data with any finite atlas.
*No lift calculation*: the presentation on the identity pullback has
the very same generators, and the lift in the inequality is the identity. -/
def Problem.onProjective : Problem where
  K := K
  X := X
  π := π
  proper := isProper_of_projective projective
  smooth := inferInstance
  integral := inferInstance
  D := D
  nc := nc
  err := L
  line := line
  big := big
  Y := X
  f := 𝟙 X
  integralY := inferInstance
  projective := by rwa [Category.id_comp]
  patches := patches
  iso_over _ _ := by infer_instance
  nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨a, ha, hx⟩ := cover x
    exact ⟨a, ha, x, hx⟩
  hKD := hKD.identity
  hA := hA.identity
  contact := contact
  b := b
  ε := ε
  degree_pos := hb
  eps_pos := hε

attribute [local instance] FieldOfDefinition.num

/-- Specialize the conclusion: the inequality directly on X. -/
theorem onProjective_bound {Z : Set X} {C : ℤ}
    (h : (Problem.onProjective projective nc line big hKD hA contact patches cover hb hε).Correct
      Z C)
    (x : AlgPt π) (hx : supp x.val ∉ Z) (hD : supp x.val ∉ D.support)
    (F : FieldOfDefinition x) (deg : Module.finrank K F.F ≤ b) :
    hKD.height ⟨x.val⟩ ≤
      contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (ε : ℝ) * hA.height ⟨x.val⟩ + C :=
  (h x hx hD F deg).2 ⟨x.val⟩ (Category.comp_id _)

end OAI.NumberTheory.EffectiveVojta
