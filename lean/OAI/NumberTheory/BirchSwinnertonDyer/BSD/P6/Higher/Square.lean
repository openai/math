module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LocallyProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadSmooth

/-!
# Saturated smooth sublocus of a bundle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Common CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "atK" => RingHom.id K

namespace Pull
open Sch

variable {X Y P J : Sch K} [Smooth X.scheme.hom]

/--
Smooth `X` closed in `J` over `P`. Suppose closed points are saturated.
Then the square with its scheme-theoretic image `Y` in `P` is cartesian.
Indeed: on the pullback `T := Y ×ₚ J` we seek a factorization of the
projection to `J` through `X`. Check on `X ×ᵧ T`, schematically dense;
the latter is smooth over `X`, so it suffices to check on closed points!
-/
theorem square (p : J ⟶ P) [Smooth p.scheme.left] (j : X ⟶ J)
    [IsClosedImmersion j.scheme.left]
    (h : ∀ x z, p.app atK (j.app _ x) = p.app atK z → z ∈ Set.range (j.app atK))
    (i : Y ⟶ P) (q : X ⟶ Y)
    [IsClosedImmersion i.scheme.left]
    [IsSchemeTheoreticallyDominant q.scheme.left] [QuasiCompact q.scheme.left]
    (w : j ≫ p = q ≫ i) : PtPullback j q p i := by
  let v := fiberFst p i
  let b := fiberSnd p i
  have sq := fiberSquare p i
  have : Smooth b.scheme.left := MorphismProperty.of_isPullback sq.scheme inferInstance
  have sq' := fiberSquare q b
  let a := fiberFst q b
  let c := fiberSnd q b
  have := IsSchemeTheoreticallyDominant.of_isPullback sq'.scheme
  have : Smooth a.scheme.left := MorphismProperty.of_isPullback sq'.scheme.flip inferInstance
  have : Smooth (fiberProd q b).scheme.hom := by
    rw [← Over.w a.scheme]
    infer_instance
  have := SmoothIntegral.reduced (fiberProd q b).scheme.hom
  have eq : a ≫ j ≫ p = c ≫ v ≫ p := by
    rw [w, sq.w, ← Category.assoc, sq'.w, Category.assoc]
  obtain ⟨g, hg⟩ := lift_closed_ac j (c ≫ v) fun x =>
    h (a.app _ x) _ (congr(($eq).app atK x))
  obtain ⟨r, hr⟩ := lift_sd c j g v hg
  have mj : Mono j := (mono_scheme_iff j).mp inferInstance
  have mi : Mono i := (mono_scheme_iff i).mp inferInstance
  have hb : r ≫ q = b := by
    rw [← cancel_mono i, Category.assoc, ← w, ← Category.assoc, hr, sq.w]
  refine ⟨w, fun e _ => (mono_iff_app j).mp mj _ e, ?_⟩
  intro S _ f x y e
  obtain ⟨z, rfl, rfl⟩ := sq.lift x y e
  exact ⟨r.app _ z, congr(($hr).app f z), congr(($hb).app f z)⟩

def Full (q : X ⟶ Y) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] (a : K →+* A), Function.Surjective (q.app a)

omit [IsAlgClosed K] in
theorem smooth_of_full [LocallyOfFinitePresentation Y.scheme.hom]
    (q : X ⟶ Y) (hq : Full q) : Smooth Y.scheme.hom := by
  apply (LiftTest.infinitesimal_smooth _).mp
  intro A B _ _ _ _ g hg x y sq
  obtain ⟨a, z, rfl⟩ := exists_probe x
  obtain ⟨t, rfl⟩ := hq a z
  have sq' : CommSq (X.probe t) (spMap g) X.scheme.hom y :=
    ⟨by rw [← sq.w, probe_app, Category.assoc, Over.w]⟩
  have := (LiftTest.infinitesimal_smooth _).mpr inferInstance A B g hg sq'
  refine ⟨⟨⟨sq'.lift ≫ q.scheme.left, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, CommSq.fac_left, probe_app]
  rw [Category.assoc, Over.w, CommSq.fac_right]

theorem extract {A E B D : QP K} (p : E ⟶ B) (hp : QP.LocallyProd p D)
    (hf : Full p.hom) (hB : B.Proj)
    (j : A.space ⟶ E.space) [IsClosedImmersion j.scheme.left]
    (h : ∀ x z, p.hom.app atK (j.app _ x) = p.hom.app atK z → z ∈ Set.range (j.app atK)) :
    ∃ (Y : QP K) (q : A ⟶ Y), Y.Proj ∧ QP.LocallyProd q D := by
  obtain ⟨Y, q, i, hq, hi, w⟩ := exists_image (j ≫ p.hom)
  have hy : IsProper Y.scheme.hom := by
    rw [← Over.w i.scheme]
    infer_instance
  have : QuasiCompact (q.scheme.left ≫ Y.scheme.hom) := by rw [Over.w]; infer_instance
  have := QuasiCompact.of_comp q.scheme.left Y.scheme.hom
  have := hp.smooth
  have sq := square p.hom j h i q w.symm
  have fq : Full q := by
    intro T _ _ a x
    obtain ⟨z, hz⟩ := hf a (i.app a x)
    obtain ⟨t, -, ht⟩ := sq.lift z x hz
    exact ⟨t, ht⟩
  let C : QP K := ⟨Y, smooth_of_full q fq, inferInstance, B.qp.of_immersion i⟩
  have pb : QP.PB ⟨j⟩ (⟨q⟩ : A ⟶ C) p ⟨i⟩ := sq
  exact ⟨C, ⟨q⟩, hy, hp.pb pb⟩

end Pull

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
