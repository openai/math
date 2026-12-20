module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Locus

/-! # Rational points as global sections -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k R : Type} [CommRing k] [CommRing R] [IsLocallyNoetherian (Sp k)]
  (A : AGp (Sp k))

local notation "basePt" => (⟨𝟙 _⟩ : Scheme.pt (Sp k) k)

def ratSections : A.ratPt ≃+ (A.et (𝟙 _)).Sections :=
  (AddEquiv.ofBijective (A.ratMap basePt) (by
    rw [show basePt = Sp.pt (.id k) from Scheme.pt.ext Sp.map_id.symm]
    simp_rw [Function.Bijective,Function.Injective,Function.Surjective,ratMap_id]
    exact Function.bijective_id)).trans (A.ptSections basePt)

lemma ratSections_def (b : A.ratPt) :
    A.ratSections b = A.ptSections basePt (A.ratMap basePt b) := by
  unfold ratSections
  rw [AddEquiv.trans_apply,AddEquiv.ofBijective_apply]

lemma baseChange_point {S : Scheme} (q : S.pt R)
    {T : Type} [CommRing T] (x : (Sp R).pt T) :
    q.map x.toRingHom = q.hom.pt x :=
  congrArg q.hom.pt (Sp.pt_toRingHom x)

lemma ptSections_apply {S : Scheme} [IsLocallyNoetherian S] (A : AGp S)
    (q : S.pt R) (b : A.pt q) (x : (Sp R).GeomPt) (u) :
    (A.ptSections q b).app x u =
      A.map x.locPoint.toRingHom (baseChange_point q x.locPoint) b :=
  pt.ext (baseChange_point b.val x.locPoint).symm

lemma ratSections_apply (b : A.ratPt) (x : (Sp k).GeomPt) (u) :
    (A.ratSections b).app x u = A.ratMap _ b := by
  rw [ratSections_def,ptSections_apply,map_ratMap]

variable {A} in
lemma onGlobal_ratSections_map {B : AGp (Sp k)} (f : A ⟶ B) (b : A.ratPt) :
    (f.et (𝟙 _)).arrow.onGlobal (A.ratSections b) = B.ratSections (f.pt _ b) := by
  rw [ratSections_def,ratSections_def]
  exact (onGlobal_ptSections_map f (A.ratMap basePt b)).trans
    (congrArg _ (pt_ratMap basePt f b))

lemma onGlobal_ratSections_pull (φ : k →+* R) (b : A.ratPt) :
    (A.etPull (Sp.map φ) (Category.comp_id _)).onGlobal (A.ratSections b) =
      A.ptSections (Sp.pt φ) (A.ratMap _ b) := by
  let e : (basePt).map φ = Sp.pt φ := Scheme.pt.ext (Category.comp_id _)
  rw [ratSections_def]
  conv_rhs => rw [← map_ratMap φ e]
  exact A.onGlobal_ptSections_pull φ e (A.ratMap basePt b)

end OAI.NumberTheory.Transcendence.AGp
