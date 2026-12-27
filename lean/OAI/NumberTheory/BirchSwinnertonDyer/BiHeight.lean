module
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Adjoint.BlochPull

/-!
# Comparison of heights on biextensions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSDSpec.Abelian

variable {K : Type} [Field K]

namespace BSD.Common.Biext

open BSDSpec.Abelian.Extension

variable {A B : AV K} (P : Biext A.toGS B.toGS)
  (E : Extension A.spec Unit)

private def lifts (y : B.pts K) : Prop :=
  ∃ f : E.group ⟶ P.bloch (fun _ : Unit => y),
    incl A E ≫ f = P.blochIncl _ ∧ f ≫ P.blochProj _ = Extension.proj A E

private lemma bonds_lifts (y : B.pts K) :
    P.spec.Bonds y E ↔ lifts P E y := by
  constructor
  · rintro ⟨b⟩
    let f : E.group ⟶ P.bloch (fun _ : Unit => y) := {
      app i := AddMonoidHom.mk'
        (fun x => ⟨E.p.app i x, fun _ => b.app i x, fun _ => b.fst i x, fun _ => b.snd i x⟩)
        (fun x x' => P.bloch_ext _ (map_add _ _ _) fun _ => b.add i x x')
      naturality i hi x := P.bloch_ext _ ((Extension.proj A E).naturality i hi x)
        fun _ => b.naturality i hi x }
    refine ⟨f, GS.hom_ext fun i u => P.bloch_ext _ ?_ (fun | () => b.units i u), rfl⟩
    exact (E.exact i _).mpr ⟨u,rfl⟩
  · rintro ⟨f, hi, hp⟩
    exact ⟨{
      app := fun i x => (f.app i x).frame ()
      fst := fun i x => ((f.app i x).fst ()).trans congr($(hp).app i x)
      snd := fun i x => (f.app i x).snd ()
      naturality := fun i h x => congr(($(f.naturality i h x)).frame ())
      add := fun i x x' => congr(($(map_add (f.app i) x x')).frame ())
      units := fun i u => congr(($(hi).app i u).frame ()) }⟩

private lemma lifts_poincare (y : A.dual.pts K) :
    lifts A.poincare E y ↔ y = (chart A E).q () := by
  have ht : GS.torusMap K (fun _ _ : Unit => 1) = 𝟙 _ := by
    apply GS.hom_ext
    intro _ _ i x
    funext j
    cases j
    simpa using GS.torusMap_app K (fun _ _ : Unit => 1) i x ()
  refine Iff.trans ?_ (same_iff (chart A E) (selfChart A (fun _ => y)))
  rw [Same, push_eq, ht, Category.id_comp]
  rfl

private lemma bonds_chart (f : B.Hom A.dual)
    (hf : A.poincare.IsAdjoint P (𝟙 _) f) (y : B.pts K) :
    P.spec.Bonds y E ↔ f.onPts K y = (chart A E).q () := by
  obtain ⟨a⟩ := hf
  let q : Unit → A.dual.pts K := fun _ => f.onPts K y
  let r : Unit → B.pts K := fun _ => y
  let i := a.blochPull (r := r) (q := q) (fun _ => rfl)
  have hi : A.poincare.blochIncl q ≫ i = P.blochIncl r := a.blochPull_incl _
  have hp : i ≫ P.blochProj r = A.poincare.blochProj q := a.blochPull_proj _
  rw [bonds_lifts, ← lifts_poincare]
  constructor <;> rintro ⟨g,h,k⟩
  · refine ⟨g ≫ inv i, ?_, ?_⟩
    · rw [← Category.assoc, h, ← hi, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, ← hp, IsIso.inv_hom_id_assoc, k]
  · refine ⟨g ≫ i, ?_, ?_⟩
    · rw [← Category.assoc, h, hi]
    · rw [Category.assoc, hp, k]

private lemma bonds (f : B.Hom A.dual)
    (hf : A.poincare.IsAdjoint P (𝟙 _) f) (y : B.pts K)
    (D : Dual A.spec) (z : D.D) :
    P.spec.Bonds y (D.ext z) ↔ z = (Dual.equiv A D).symm (f.onPts K y) := by
  rw [bonds_chart P _ f hf, (Dual.equiv A D).eq_symm_apply, Dual.equiv_apply, eq_comm]

private lemma matches_map (f : B.Hom A.dual)
    (hf : A.poincare.IsAdjoint P (𝟙 _) f) (D : Dual A.spec) u :
    P.spec.Matches D u ↔
      u = (Dual.equiv A D).symm.toAddMonoidHom.comp (f.onPts K) :=
  ⟨fun h => AddMonoidHom.ext fun y => (bonds P f hf ..).mp (h y),
   by rintro rfl y; exact (bonds P f hf ..).mpr rfl⟩

variable [NumberField K]

private lemma value [Places K] (C : Completions K) (D : Dual A.spec)
    (H : A.spec.rational → D.D → ℝ) (h : IsHeight C D H)
    (x : A.pts K) (y : B.pts K) (z : D.D) (hy : P.spec.Bonds y (D.ext z)) :
    H x z = P.height (algebraMap K K) x y := by
  obtain ⟨f, hf⟩ := (Universal.lift A.poincare_isDuality.1 P (𝟙 _)).exists
  rw [(isHeight_iff C A _ _).mp h, (bonds P f hf ..).mp hy]
  dsimp only
  rw [AddEquiv.apply_symm_apply]
  refine Eq.trans ?_ (((A.poincare.heightFacts _).adjoint hf x y).symm)
  have ht := @AV.height_ringEquiv K K K _ _ _ C.places _ _ (inferInstance : Places K) A
    (algebraMap K K) (algebraMap K K) (RingEquiv.refl K) rfl x (f.onPts K y)
  exact ht.symm.trans (congrArg₂ (A.height (algebraMap K K)) (A.map_id _) (A.dual.map_id _))

private lemma height_eq [Places K] (x : A.pts K) (y : B.pts K) :
    P.spec.height x y = P.height (algebraMap K K) x y := by
  have existsH : ∃ h, ∃ (C : Completions K) (D : Dual A.spec) (z : D.D),
      P.spec.Bonds y (D.ext z) ∧ ∃ H, IsHeight C D H ∧ H x z = h := by
    obtain ⟨f, hf⟩ := (Universal.lift A.poincare_isDuality.1 P (𝟙 _)).exists
    obtain ⟨C⟩ := Completions.nonempty K
    let D := Dual.canonical A
    exact ⟨_, C, D, _, (bonds P f hf ..).mpr rfl, _, (isHeight_iff C A _ _).mpr rfl, rfl⟩
  obtain ⟨C, D, z, hy, H, h, e⟩ := Classical.epsilon_spec existsH
  exact e.symm.trans (value P C D H h x y z hy)

private lemma sound : P.spec.SoundHeight := by
  obtain ⟨f, hf⟩ := (Universal.lift A.poincare_isDuality.1 P (𝟙 _)).exists
  constructor
  · intro y D
    simp [bonds P f hf]
  · intro D
    simp [matches_map P f hf]
  · intro hp D u h
    have he := (spec_isDuality P).mp hp
    rw [(matches_map P _ (Universal.compare_hom he.1 A.poincare_isDuality.1) ..).mp h]
    exact (Dual.equiv A D).symm.bijective.comp (GS.isoPt _ _).bijective
  · intro C D H h x y z hy
    let := C.places
    rw [height_eq, value P C D H h x y z hy]

lemma spec_height [Places K] {G H : GS K} [G.IsAV] [H.IsAV] (Q : Biext G H)
    (x : G.pts K) (y : H.pts K) :
    Q.spec.height x y = Q.height (algebraMap K K) x y :=
  height_eq (A := ⟨G,inferInstance⟩) (B := ⟨H,inferInstance⟩) Q x y

end BSD.Common.Biext

open BSD.Common in
theorem BSDSpec.Abelian.biHeight : BiHeight := by
  intro K _ _ A B P h k
  obtain ⟨Q, rfl⟩ := Biext.spec_surjective (G := h.av.toGS) (H := k.av.toGS) P
  exact Biext.sound (A := h.av) (B := k.av) Q

end OAI.NumberTheory.BirchSwinnertonDyer
