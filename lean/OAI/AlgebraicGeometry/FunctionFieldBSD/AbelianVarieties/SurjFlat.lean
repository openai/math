module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent


open _root_.AlgebraicGeometry CategoryTheory Limits

section Over
open MonObj CartesianMonoidalCategory MonoidalCategory

variable {k : Type} [Field k] {T U X Y : Over (Sp k)} [GrpObj Y]

private lemma shear (a : T ⟶ Y) (b : U ⟶ Y) [Flat b.left] :
    Flat ((fst T U ≫ a) * (snd T U ≫ b)).left := by
  let p := (fst T U ≫ a) * (snd T U ≫ b)
  let l := lift (fst T U) p
  let r := (fst T Y ≫ a)⁻¹ * snd T Y
  have sq : IsPullback (snd T U) l b r := by
    apply IsPullback.mk'
    · simp [l, r, comp_mul, GrpObj.comp_inv, p]
    · intro W u v snd h
      exact CartesianMonoidalCategory.hom_ext _ _
        (by simpa [l] using congrArg (· ≫ fst T Y) h) snd
    · intro W u v h
      refine ⟨lift (v ≫ fst T Y) u, lift_snd .., ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp [l]
      · simp [l, p, comp_mul, h, r, GrpObj.comp_inv]
  have : Flat l.left :=
    MorphismProperty.of_isPullback (P := @Flat) (sq.map (Over.forget _)) ‹Flat b.left›
  have : Flat (snd T Y).left := inferInstanceAs (Flat (pullback.snd T.hom Y.hom))
  change Flat p.left
  rw [← show l ≫ snd T Y = p from lift_snd .., Over.comp_left]
  infer_instance

private lemma addCover [GrpObj X] (f : X ⟶ Y) [IsMonHom f] [Surjective f.left]
    (a : U ⟶ X) [Surjective U.hom] [Flat (a ≫ f).left] :
    ∃ b : (X ⊗ U).left ⟶ X.left, Surjective (b ≫ f.left) ∧ Flat (b ≫ f.left) := by
  let d := fst X U * (snd X U ≫ a)
  refine ⟨d.left, ?_, ?_⟩
  · let u := lift (fst X U / (snd X U ≫ a)) (snd X U)
    have e : u ≫ d = fst X U := by simp [d, u, comp_mul]
    have : Surjective (u.left ≫ d.left) := by
      rw [← Over.comp_left, e]
      exact inferInstanceAs (Surjective (pullback.fst ..))
    have := Surjective.of_comp u.left d.left
    infer_instance
  · rw [← Over.comp_left]
    unfold d
    rw [mul_comp, Category.assoc]
    exact shear f (a ≫ f)

end Over

open MorphismProperty

public lemma AlgebraicGeometry.Flat.fpqc_descent :
    DescendsAlong (@Flat : MorphismProperty Scheme) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  refine HasRingHomProperty.descendsAlong_flat <| .mk _ RingHom.Flat.respectsIso ?_
  intro R S T _ _ _ _ _
  rw [RingHom.faithfullyFlat_algebraMap_iff, RingHom.flat_algebraMap_iff, RingHom.flat_algebraMap_iff]
  exact fun _ => (Module.Flat.iff_flat_tensorProduct R T S).mp

namespace OAI.NumberTheory.Transcendence.AGp
variable {k : Type} [Field k] {G H : AGp (Sp k)}

private lemma flat_of_cover (f : G ⟶ H) {X : Scheme.{0}} [CompactSpace X]
    (a : X ⟶ G.alg.X) (hs : Surjective (a ≫ f.alg.hom)) (hf : Flat (a ≫ f.alg.hom)) :
    Flat f.alg.hom := by
  have pb := SFT.isPullback_hom (isPullback_alg (torsor_pb (isKernel_ι f).isPullback))
  have : Flat (fst G (kernel f)).alg.hom := by
    rw [fst_alg]
    exact of_isPullback (SFT.prod_pb ..).flip inferInstance
  have : QuasiCompact ((a ≫ f.alg.hom) ≫ H.alg.π) := (quasiCompact_iff_compactSpace _).mpr ‹_›
  exact Flat.fpqc_descent.of_isPullback
    ((IsPullback.of_hasPullback a _).paste_vert pb)
    ⟨⟨hs,hf⟩,.of_comp _ H.alg.π⟩ inferInstance

open MonoidalCategory in
public lemma Hom.flat_surjective (f : G ⟶ H)
    [AlgebraicGeometry.IsReduced H.alg.X] [Surjective f.alg.hom] : Flat f.alg.hom := by
  let η := genericPoints.ofComponent ⟨_, irreducibleComponent_mem_irreducibleComponents
    (0 : H.ratPt).val.support⟩
  obtain ⟨x, hx⟩ := f.alg.hom.surjective η.val
  let a := G.alg.X.fromSpecResidueField x
  let U := Over.mk (a ≫ G.alg.π)
  let i : U ⟶ G.over := Over.homMk a
  have : Flat (i ≫ f.asOver).left := by
    change Flat (a ≫ f.alg.hom)
    apply Flat.of_stalkMap
    intro t
    apply RingHom.Flat.of_isField
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hx]
    exact isField_stalk_of_closure_mem_irreducibleComponents _ _ η.property
  have : Surjective U.hom := ⟨Function.surjective_to_subsingleton (a ≫ G.alg.π)⟩
  have : Surjective f.asOver.left := ‹Surjective f.alg.hom›
  obtain ⟨b, hb, hb'⟩ := addCover f.asOver i
  have : CompactSpace (G.over ⊗ U).left :=
    (quasiCompact_iff_compactSpace (pullback.snd G.alg.π (a ≫ G.alg.π))).mp inferInstance
  exact flat_of_cover f b hb hb'

end OAI.NumberTheory.Transcendence.AGp
