module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vectors

/-!
# Classifying cuts over a smaller base
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


open Filter Sch LineBundle

lemma Positive.eventually_generated {A : Sch R} [QuasiCompact A.scheme.hom]
    [IsSeparated A.scheme.hom] {L : LineBundle A} (h : Positive L) (M : LineBundle A) :
    ∀ᶠ n : ℕ in atTop, ∃ (I : Type) (_ : Finite I) (s : I → (M * L^n).Section),
      Generated s := by
  have hd : DivisorialFamily (fun _ : Unit => L) := by
    intro p
    obtain ⟨s,hp,ha⟩ := h p
    exact ⟨(),s,hp,⟨s.basicOpen.isAffineOpen_opens.mp ha⟩⟩
  obtain ⟨I,_,_,ht⟩ := M.eventually_covered hd
  filter_upwards [ht] with n hn
  obtain ⟨s,hs⟩ := hn
  refine ⟨I,inferInstance,s,generated_iff_cover.mpr fun p => ?_⟩
  have hp : p ∈ (⨆ i, (s i).basicOpen).opens := by rw [hs, OpenSub.opens_top]; trivial
  rwa [OpenSub.opens_iSup, TopologicalSpace.Opens.mem_iSup] at hp


namespace QP

variable (a) {A : QP S}

lemma classify_line (M : LineBundle A.space) :
    ∃ (Y : QP R) (L : LineBundle Y.space) (f : A ⟶ Y.bc a),
      Nonempty (((L.bc a).pull f.hom).Iso M) := by
  obtain ⟨L,h⟩ := A.qp.positive
  obtain ⟨n,⟨I,_,s,hs⟩,hn⟩ := ((h.eventually_generated M).and (eventually_gt_atTop 0)).exists
  obtain ⟨J,_,t,ht,-⟩ := (h.pow n hn).finite
  refine ⟨(ps R I).prod (ps R J),
    (PS.hyperplane R I).pull (prodFst _ _).hom * ((PS.hyperplane R J).pull (prodSnd _ _).hom)⁻¹,
    prodLift (X := ps S I) (Y := ps S J) ⟨hs.toPS⟩ ⟨ht.toPS⟩, cl_eq.mp ?_⟩
  change ((PS.hyperplane S I).pull hs.toPS * ((PS.hyperplane S J).pull ht.toPS)⁻¹).cl = _
  rw [cl_mul, cl_inv, cl_eq.mpr ⟨hs.iso⟩, cl_eq.mpr ⟨ht.iso⟩, cl_mul, add_neg_cancel_right]

lemma classify_cut (c : Cut A.space) :
    ∃ (Y : QP R) (d : Cut Y.space) (f : A ⟶ Y.bc a),
      Nonempty (((d.bc a).pull f.hom).Iso c) := by
  obtain ⟨Y,L,f,⟨i⟩⟩ := classify_line a c.L
  exact ⟨Y.vectors L,Y.vectorCut L,(Y.bc a).vectorLift _ f (i.sections.symm c.s),
    ⟨i,i.sections.apply_symm_apply _⟩⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
