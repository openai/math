module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GalRel

/-!
Local Galois action on relative cohomology.
See also GalRel (comparisons), including remark on compilation time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped BSD.Common.Analytic

namespace BSD.Plate.QP.Hom

open Sing

variable {R : Type} [CommRing R]
variable {X Y : QP R} (u : X ⟶ Y)
variable (b : R →+* Qbar)
variable (A : Type) [CommRing A] [GalTag A]

/-- Local Galois action on relative cohomology. -/
def relGact (g : GalAbs ℚ) :
    (u.relB (arch b) A).Hom (u.relB (arch b) A) :=
  (Dia.pair u).gact b A g

lemma relGact_linear (g) : (u.relGact b A g).Linear A :=
  without_expected_type (Dia.pair u).gact_linear b A g

lemma relGact_one (x) : u.relGact b A 1 x = x :=
  without_expected_type (Dia.pair u).gact_one b A x

lemma relGact_mul {g h : GalAbs ℚ} (hg : g ∈ (Dia.pair u).venue b)
    (hh : h ∈ (Dia.pair u).venue b) (x) :
    u.relGact b A (g * h) x = u.relGact b A g (u.relGact b A h x) :=
  without_expected_type (Dia.pair u).gact_mul b A hg hh x

lemma relGact_bijective {g : GalAbs ℚ} (hg : g ∈ (Dia.pair u).venue b) :
    Function.Bijective (u.relGact b A g) :=
  without_expected_type (Dia.pair u).gact_bijective b A hg

private lemma along {D E : Dia (QP R)} {n : ℤ} (f : D.Hom E n)
    (v : ∀ (A : Type) [CommRing A],
      ((E.pt (arch b)).B A).Hom ((D.pt (arch b)).B A) n)
    (h : ∀ A [CommRing A], v A = (f.pt (arch b)).B A) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A] x,
      D.gact b A g (v A x) = v A (E.gact b A g x) := by
  simp_rw [h]
  exact Dia.eventually_gact_naturality b f

lemma eventually_relGact_bRelIn :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A] x,
      u.relGact b A g (bRelIn _ A x) =
        bRelIn _ A (X.gact b A g x) :=
  without_expected_type along b (Dia.pairπ u)
      (fun A _ => bRelIn (u.cont (arch b)) A)
      (fun A _ => without_expected_type congrArg DG.Hom.H
        (Dia.eval_pairπ u ((Sing A).pre (QP.ptFunctor (arch b)))).symm)

lemma eventually_gact_bRelOut :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A] x,
      Y.gact b A g (bRelOut (u.cont _) A x) =
        bRelOut _ A (u.relGact b A g x) :=
  without_expected_type along b (Dia.pairι u)
      (fun A _ => bRelOut (u.cont (arch b)) A)
      (fun A _ => without_expected_type congrArg DG.Hom.H
        (Dia.eval_pairι u ((Sing A).pre (QP.ptFunctor (arch b)))).symm)

end BSD.Plate.QP.Hom

end OAI.NumberTheory.BirchSwinnertonDyer
