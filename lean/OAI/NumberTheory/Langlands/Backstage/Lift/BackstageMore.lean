module

public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageRight
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

public section
namespace OAI.NumberTheory.Langlands.Backstage.Lift
open scoped Ac

variable {C M : Ac} [Tensor C] {W : Backstage C M} {X Y Z : C}
variable {A : W.Lift X} {B : W.Lift Y} {D : W.Lift Z}

lemma Has.cancel_left {f : IsoA X Y} {g : IsoA Y Z}
    (hf : A.Has B f) (h : A.Has D (f.trans g)) : B.Has D g := by
  simpa [← IsoA.trans_assoc] using hf.symm.trans h

lemma Has.cancel_right {f : IsoA X Y} {g : IsoA Y Z}
    (hg : B.Has D g) (h : A.Has D (f.trans g)) : A.Has B f := by
  simpa [IsoA.trans_assoc] using h.trans hg.symm

/-- Lifts equivalent by an iso lying over identity. -/
@[expose] def Like (A B : W.Lift X) := A.Has B (.refl _)

lemma like_refl (A : W.Lift X) : A.Like A := A.has_refl

lemma Like.symm {E : W.Lift X} (h : A.Like E) : E.Like A :=
  Has.symm h

lemma Like.pre {E : W.Lift X} {f : IsoA X Y}
    (h : A.Like E) (hf : E.Has B f) : A.Has B f := by
  simpa only [IsoA.refl_trans] using Has.trans h hf

lemma Like.post {E : W.Lift Y} {f : IsoA X Y}
    (h : B.Like E) (hf : A.Has B f) : A.Has E f := by
  simpa only [IsoA.trans_refl] using hf.trans h


lemma like_sum {I : Type*} [Finite I] {U : I → C}
    {E F : ∀ i, W.Lift (U i)} (h : ∀ i, (E i).Like (F i)) :
    (sum E).Like (sum F) := by
  have h' := has_sum h
  have : bipro.iso (fun i => IsoA.refl (U i)) = .refl _ := IsoA.ext (by simp)
  rw [this] at h'
  exact h'

variable [Abel C] [Abel M]

lemma Like.pad {E : W.Lift X} (h : A.Like E) (hw : W.Good) (Y : C) :
    (A.pad Y).Like (E.pad Y) := by
  simpa only [Like, IsoA.tensor_refl] using Has.pad h hw (.refl Y)

lemma Like.padRight {E : W.Lift X} (h : A.Like E) (hw : W.Good) (Y : C) :
    (A.padRight Y).Like (E.padRight Y) := by
  apply (A.has_braid Y).cancel_left
  rw [IsoA.trans_refl]
  exact (h.pad hw Y).pre (E.has_braid Y)

lemma has_assoc_mid (hw : W.Good) (X : C) (B : W.Lift Y) (Z : C) :
    ((B.pad X).padRight Z).Has ((B.padRight Z).pad X) (tAssoc X Y Z) := by
  apply ((B.pad X).has_braid Z).cancel_left
  apply (hw.has_assoc Z X B).cancel_left
  rw [tHexagon_iso]
  exact (B.has_refl.pad hw (tBraid ..)).trans
    ((hw.has_assoc ..).trans ((B.has_braid Z).pad hw (.refl X)))

lemma has_distribute_right {I : Type*} [Finite I] {U : I → C}
    (hw : W.Good) (E : ∀ i, W.Lift (U i)) (Y : C) :
    ((sum E).padRight Y).Has (sum fun i => (E i).padRight Y) ((tRight Y).biproIso U) := by
  apply ((sum E).has_braid Y).cancel_left
  have eq : (tBraid ..).trans ((tRight Y).biproIso U) =
      ((tLeft Y).biproIso U).trans (bipro.iso (fun i => tBraid Y (U i))) := by
    apply IsoA.ext
    apply ((tLeft Y).biproIso U).inv_isIso.cancel_left.mp
    simp
    apply bipro.ext_out
    intro i
    rw [← Mor.seq_assoc, AF.incl_biproIso_inv,
      ← Mor.seq_assoc, bipro.incl_map]
    erw [tBraid_nat, Mor.seq_assoc]
    congr 1
    exact (tRight Y).incl_biproIso_hom U i
  rw [eq]
  exact (has_distribute hw E Y).trans (has_sum (fun i => (E i).has_braid Y))

lemma has_sum_pad {I : Type*} [Finite I] (hw : W.Good) (U : I → C) (A : W.Lift Y) :
    (A.pad (bipro U)).Has (sum fun i => A.pad (U i)) ((tRight Y).biproIso U) := by
  suffices (sum fun i => A.pad (U i)).Has (A.pad (bipro U)) ((tRight Y).biproIso U).symm
    from this.symm
  refine ⟨((W.act.right A.obj).biproIso U).symm, ?_⟩
  apply shows_of_incl
  intro i
  erw [IsoA.symm_hom, IsoA.symm_hom, (W.act.right A.obj).incl_biproIso_inv U,
    (tRight Y).incl_biproIso_inv U]
  exact A.shows_aid.pad hw _

end OAI.NumberTheory.Langlands.Backstage.Lift
