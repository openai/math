module

public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Deep.Et.EtGen

/-!
# Proper (e.g. finite) étale covers over a strictly local scheme
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.IsStrictCenter

variable {X Y S T : Scheme.{0}} {s : S} {t : T}

private lemma ofSection (hs : IsStrictCenter s) (ht : IsStrictCenter t)
    (f : X ⟶ S) [IsProper f] [Etale f] (g : T ⟶ X) :
    ∃! a : S ⟶ X, a ≫ f = 𝟙 _ ∧ (g ≫ f) ≫ a = g := by
  -- First specialize g t to a point x over s

  obtain ⟨x, spec, hx⟩ := f.isClosedMap.specializingMap (hs.specializes (f (g t)))
  change g t ⤳ x at spec
  obtain ⟨a, ha, has⟩ := hs.section_through f x hx
  have := isOpenImmersion_of_section f a ha
  refine ⟨a, ⟨ha, section_rigidity f a ha g ?_⟩, ?_⟩
  · rintro _ ⟨t', rfl⟩
    exact (((ht.specializes t').map g.continuous).trans spec).mem_open
      a.isOpenEmbedding.isOpen_range ⟨_, has⟩
  · rintro b ⟨hb, hbg⟩
    apply hs.eq_of_center f hb ha
    rw [has]
    have : IsClosedImmersion (b ≫ f) := hb ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
    have := IsClosedImmersion.of_comp b f
    obtain ⟨y, hy⟩ := spec.mem_closed b.isClosedEmbedding.isClosed_range
      ⟨(g ≫ f) t, by rw [← Scheme.Hom.comp_apply, hbg]⟩
    rw [← hy, ← Scheme.Hom.comp_apply, hb] at hx
    change y = s at hx
    exact hx ▸ hy


/-- Proper étale covers admit unique lifting against a map of strictly local schemes,
even when the latter does not preserve closed points. -/
theorem properLift (hs : IsStrictCenter s) (ht : IsStrictCenter t)
    (f : X ⟶ Y) [IsProper f] [Etale f]
    (g : S ⟶ Y) (u : T ⟶ S) (v : T ⟶ X) (h : v ≫ f = u ≫ g) :
    ∃! a : S ⟶ X, a ≫ f = g ∧ u ≫ a = v := by
  obtain ⟨a, ⟨ha, hav⟩, un⟩ := ofSection hs ht (pullback.snd f g) (pullback.lift v u h)
  simp only [pullback.lift_snd] at hav un
  refine ⟨a ≫ pullback.fst _ _, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.id_comp]
  · rw [← Category.assoc, hav, pullback.lift_fst]
  · rintro b ⟨hb,hbv⟩
    rw [← un (pullback.lift b (𝟙 S) (hb.trans (Category.id_comp g).symm)), pullback.lift_fst]
    exact ⟨pullback.lift_snd .., pullback.hom_ext (by simp [pullback.lift_fst, hbv])
      (by simp [pullback.lift_snd])⟩


theorem finiteLifts (hs : IsStrictCenter s)
    (f : X ⟶ Y) [IsProper f] [Etale f] (g : S ⟶ Y) :
    Set.Finite {a | a ≫ f = g} := by
  have := lqf_unramified f
  have fiber := (pullback.snd f g).finite_preimage_singleton s

  let lifts := {a // a ≫ f = g}
  let l (a : lifts) := pullback.lift a.val (𝟙 S) (a.property.trans (Category.id_comp g).symm)
  have hl (a) : l a ≫ pullback.snd f g = 𝟙 S := pullback.lift_snd ..
  have hl' (a) : l a ≫ pullback.fst f g = a.val := pullback.lift_fst ..
  have := fiber.to_subtype
  refine Finite.of_injective (fun a => (⟨l a s, ?_⟩ : (pullback.snd f g ⁻¹' {s}))) ?_
  · change pullback.snd f g (l _ s) = s
    rw [← Scheme.Hom.comp_apply, hl]
    rfl
  · intro a b e
    have h := hs.eq_of_center _ (hl a) (hl b) (congrArg Subtype.val e)
    exact Subtype.ext <| by rw [← hl', ← hl', h]


lemma liftEtale (hs : IsStrictCenter s)
    (f : X ⟶ Y) [Etale f] [Surjective f] (g : S ⟶ Y) :
    ∃ a, a ≫ f = g := by
  obtain ⟨x, hx⟩ := (pullback.snd f g).surjective s
  obtain ⟨a, ha, -⟩ := hs.section_through _ x hx
  exact ⟨a ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition,
    ← Category.assoc, ha, Category.id_comp]⟩

end OAI.NumberTheory.Transcendence.IsStrictCenter
