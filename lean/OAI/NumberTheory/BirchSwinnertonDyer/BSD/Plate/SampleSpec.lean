module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SampleFil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SailOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.SpecModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Count

/-!
# Reduction to the pairing on a spec model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath ExtQ Mesh
open scoped Common.Analytic TensorProduct


namespace Dia
variable {R : Type} [CommRing R]

abbrev ratAct (D : Dia (QP R)) (i : R →+* ℚ)
    (A : Type) [CommRing A] [GalTag A] (g : GalAbs ℚ) :
    ((D.pt (incQ.comp i)).B A).Hom ((D.pt (incQ.comp i)).B A) :=
  (D.bc i).gact (placeQ ()) A g

end Dia

namespace QP
variable (X : QP ℚ) [X.AffCurve] (d : ℕ) (a b : X.space.pts ℚ)

def GalCP : Prop :=
  ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ) (p),
    (X.scalePath d a b ℚ_[ℓ.val]).symm (galQ X.space d a b ℓ g p) =
      (X.cp d a b).gal ℓ g ((X.scalePath d a b ℚ_[ℓ.val]).symm p)

private lemma scalePath_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a b : X) (a' b' : Y) (f : C(X,Y))
    (ha : f a = a') (hb : f b = b')
    (K : Type) [Field K] [CharZero K] (p) :
    (mapTo f ha hb).baseChange K ((isBaseChange ℚ d K a b).equiv.symm p) =
      (isBaseChange ℚ d K a' b').equiv.symm (mapTo f ha hb p) := by
  obtain ⟨z,rfl⟩ := (isBaseChange ℚ d K a b).equiv.surjective p
  rw [LinearEquiv.symm_apply_apply]
  apply (isBaseChange ℚ d K a' b').equiv.injective
  rw [LinearEquiv.apply_symm_apply]
  induction z with
  | tmul =>
    rw [LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, map_smul]
    exact congrArg _ (extend_mapTo ..)
  | _ => simp [*]

omit [X.AffCurve] in
private lemma seat_act {Y : QP ℚ} (i : X ⟶ Y) :
    X.seat a ≫ i = Y.seat (i.hom.app _ a) :=
  QP.hom_ext (Sch.hom_ext (fun _ _ => i.hom.naturality _ _ _))

private lemma gal_iso {Y : QP ℚ} [Y.AffCurve] (e : X ≅ Y)
    (h : ∀ a' b', Y.GalCP d a' b') :
    X.GalCP d a b := by
  intro ℓ g p
  let a' := e.hom.hom.app _ a
  let b' := e.hom.hom.app _ b
  let f := (e.hom.pt incQ).hom
  have ha := e.hom.tip_eq (seat_act X a e.hom) incQ
  have hb := e.hom.tip_eq (seat_act X b e.hom) incQ
  have m : (X.cp d a b).HomQ (Y.cp d a' b') (mapTo f ha hb) :=
    e.hom.path placeQ d (seat_act X a e.hom) (seat_act X b e.hom)
  have hinj : Function.Injective (mapTo f (R := ℚ) (d := d) ha hb) :=
    (tPathEquiv e (seat_act X a e.hom) (seat_act X b e.hom) d incQ).injective
  have k z : (mapTo f ha hb).baseChange _ ((X.scalePath d a b ℚ_[ℓ.val]).symm z) =
      (Y.scalePath d a' b' _).symm (mapTo f ha hb z) :=
    scalePath_map ..
  apply (BC.injective_bc ℚ_[ℓ.val]).mpr hinj
  erw [m.gal (X.pathQ_honest ..) (Y.pathQ_honest ..),
    k, k,
    ← Handle.map_galQ e.hom.hom rfl rfl f (fun _ => rfl) ha hb]
  exact h a' b' ℓ g _


lemma gal_via_spec
    (s : ∀ (R : Type) [CommRing R] (f : ℚ →+* R) (hf : f.Smooth)
      [(spec f hf).AffCurve] x y, (spec f hf).GalCP d x y) :
    X.GalCP d a b := by
  obtain ⟨R,_,f,hf,_,⟨e⟩⟩ := X.exists_spec_model
  exact gal_iso X d a b e (s R f hf)

lemma gal_via_pair {R : Type} [CommRing R] (D : Dia (QP R)) (i : R →+* ℚ)
    (s : ∀ (K : Type) [CommRing K],
      (D.pt (incQ.comp i)).B K →ₗ[K] RatP X.space K d a b →ₗ[K] K)
    (h : (D.cordFiber i placeQ).Duel (X.cp d a b) (fun _ => s ℚ))
    (he : ∀ (K : Type) [Field K] [CharZero K] u p,
      s K ((D.pt (incQ.comp i)).extB (algebraMap ℚ K) u) (TruncPath.extend K p) =
        algebraMap ℚ K (s ℚ u p))
    (hg : ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ) u p,
      s ℚ_[ℓ.val] (D.ratAct i _ g u) (galQ X.space d a b ℓ g p) = s _ u p) :
    X.GalCP d a b := by
  intro ℓ g p
  let K := ℚ_[ℓ.val]
  let T : X.PathTest d a b (D.bc i) K (s K) := ⟨s ℚ, h, he K⟩
  exact T.gal ℓ g p _ (fun c => hg ℓ g c p)

end QP

namespace Sail
open QP

variable {R : Type} [CommRing R]
variable (a : ℚ →+* R) (ha : a.Smooth)
variable (d : ℕ) (x y : (Sch.spec a).pt (.id ℚ))


lemma test_extend {K : Type} [CommRing K] (K' : Type) [CommRing K'] [Algebra K K']
    (u p) :
    test a ha x y incQ d K'
      (((boat a ha x d).pt (incQ.comp y.1)).extB (algebraMap K K') u) (TruncPath.extend K' p) =
      algebraMap K K' (test a ha x y incQ d K u p) := by
  unfold test
  rw [LinearMap.compl₂_apply, ← extend_mapTo]
  exact ((reader a ha x).ends (incQ.comp y.1)).pair_extend K' u _

variable [(spec a ha).AffCurve]

lemma via_boat (h : ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ) u p,
    test a ha x y incQ d ℚ_[ℓ.val] ((boat a ha x d).ratAct y.1 _ g u)
      (galQ (Sch.spec a) d x y ℓ g p) = test a ha x y incQ d ℚ_[ℓ.val] u p) :
    (spec a ha).GalCP d x y :=
  gal_via_pair (spec a ha) d x y (boat a ha x d) y.1
    (test a ha x y incQ d)
    (duel a ha placeQ d x y)
    (fun K _ _ => test_extend a ha d x y K)
    h

end Sail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
