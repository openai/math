module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Bounds

/-!
# Shifting by the projective base
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Character CategoryTheory
section Hyper

variable {S : QP ℚ} {L : VB S} (l : L.Rank 1) {n : ℕ}
variable (t : S ⟶ Space n) (e : (VB.psHyper _).pull t ≅ L)
include e

lemma pow_of_ps (k : ℕ) :
    l.c ^ k = ((M.of t) ≫ᵐ Space.slice n k).mult := by
  induction k with
  | zero => rw [pow_zero,Space.slice_zero,of_top,mult_top]; rfl
  | succ k ih =>
    rw [pow_succ',ih,Space.slice_succ,of_cup,mult_cup,l.c_generated t e.symm,mul_def]

lemma nil_of_ps : l.c ^ n = 0 := by
  rw [pow_of_ps l t e, Space.slice_eq_zero le_rfl]
  simp

end Hyper

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)

abbrev proj := (B k a).projRestrict a ha
lemma rank_L' : (L' k a ha).Rank 1 := (VB.ps_rank _).pull _

lemma proj_square : IsPullback (proj k a ha) (oB k a ha)
    (QP.spec a ha).toTrivial (B0 k).toTrivial :=
  .mk' (Subsingleton.elim ..) (fun _ _ _ => QP.restrictCounit_ext a ha)
    (fun _ f g _ => QP.restrictCounit_lift a ha f g)

def deck : Balcony (Dia.of (QP.spec a ha)) (Dia.of (B' k a ha)) (k+1) where
  π := M.of (proj k a ha)
  h := (rank_L' k a ha).c
  pure_π := pure_of _
  pure_h := (rank_L' k a ha).pure_c
  decomp := by
    let K := Functor.const (Discrete Unit) (C := QP ℚ)
    let I := Fin (k+1)
    have c : (VRep.free _ I).Classifies (K.map (proj k a ha))
        ((VRep.psQuot _ I).pull (K.map (oB k a ha))) :=
      VRep.classifies_free (K.map (oB k a ha)) (fun _ => proj_square k a ha)
        (fun _ => VB.Carries.refl _)
    exact ((VRep.rank_freeFin _ _).classifiesBalcony c Dia.click).decomp

lemma deck_nil : (deck k a ha).h ^ (k+1) = 0 :=
  nil_of_ps (rank_L' k a ha) (oB k a ha) (.refl _)

lemma deck_total :
    (deck k a ha).β (Fin.last k) ≫ᵐ (deck k a ha).h.helix ≫ᵐ
      (deck k a ha).π = M.id _ := by
  let b := deck k a ha
  have e : b.cAsk = 1 :=
    b.cAsk_free (by dsimp only [b]; rw [deck_nil,zero_comp])
  have t : b.segre ≫ᵐ b.cAsk = M.id _ := b.segre_iso.hom_inv
  rw [e, comp_one, b.segre_eq (by omega)] at t
  exact t

abbrev paper := M.of (oB k a ha) ≫ᵐ Space.slice (k+1) k

lemma pure_paper : (paper k a ha).Pure (2*k) k := by
  apply ((pure_of _).comp (Space.pure_slice _ _)).rez; simp

lemma eval_paper : (paper k a ha).eval =
    (oB k a ha).BQ (Space.slice (k+1) k).eval := by
  rw [paper,eval_comp,pull_of]

lemma deck_pull_pick (x : (QP.spec a ha).BQ) :
    ((deck k a ha).pick (Fin.last k)).pull x =
      (B' k a ha).bqCup ((proj k a ha).BQ x) ((paper k a ha).eval) := by
  change (((rank_L' k a ha).c ^ k) ≫ᵐ M.of (proj k a ha)).pull x = _
  rw [pow_of_ps _ (oB k a ha) (.refl _), pull_comp,pull_of,pull_mult]
  refine (Sing.bCup_comm_left (X := (B' k a ha).pt archQ) (R := ℚ)
    (pure_paper k a ha).eval_deg _).trans ?_
  rw [DG.par, _root_.ite_eq_left (by simp)]
  rfl

lemma bottom_B (h : PathConnectedSpace ((QP.spec a ha).pt archQ)) :
    Bottom (X := Dia.of (B' k a ha)) 0 (B' k a ha).bqOne := by
  have t := Bottom.balcony (deck k a ha) (bottom_one _ h)
  change Bottom 0 ((M.of (proj k a ha)).pull _) at t
  rwa [pull_of,QP.Hom.BQ_one] at t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
