import OAI.CategoryTheory.DG.MarkedTensor

/-!
A differential graded realization of a cohomology category keeps the object labels fixed and lifts
comparisons of maps.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category MonoidalCategory

namespace CategoryTheory.DG.MarkedDG

variable {X X' Y Y' : MarkedDG}

lemma tensor_cohomology (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).cohomology = f.cohomology ⊗ₘ g.cohomology := by
  apply CohomologyCat.extMap
  · exact (show _ = Prod.map f.obj g.obj from rfl).trans
      (CohomologyCat.tensorHom_obj f.cohomology g.cohomology).symm
  · intro i j
    apply heq_of_eq
    apply Morita.CohomologyMap.crossProduct_ext
    intro x y
    exact (tensor_pair f g x y).trans (CohomologyCat.tensorHom_both f.cohomology g.cohomology x
        y).symm

lemma assoc_cohomology (X Y Z : MarkedDG) :
    (α_ X Y Z).hom.cohomology = (α_ X.cohomologyObj Y.cohomologyObj Z.cohomologyObj).hom :=
  CohomologyCat.strict_cohomology (α_ X.dgCat Y.dgCat Z.dgCat).hom

lemma left_cohomology (X : MarkedDG) :
    (λ_ X).inv.cohomology = (λ_ X.cohomologyObj).inv :=
  CohomologyCat.strict_cohomology (λ_ X.dgCat).inv

lemma right_cohomology (X : MarkedDG) :
    (ρ_ X).inv.cohomology = (ρ_ X.cohomologyObj).inv :=
  CohomologyCat.strict_cohomology (ρ_ X.dgCat).inv

end CategoryTheory.DG.MarkedDG

namespace Geometry.Skein.DiskEnhancement

open OAI.CategoryTheory.DG

/-- A DG realization of a graded category. -/
structure DGModel (X : CohomologyCat) where
  dg : Morita.IndexedCategory X.Obj
  link : dg.asBimoduleObject ≅ X
  label : link.hom.obj = id

namespace DGModel

variable {X Y Z W : CohomologyCat}
variable (A : DGModel X) (B : DGModel Y) (C : DGModel Z) (D : DGModel W)

abbrev cat : MarkedDG := A.dg.indexed

lemma label_inv : A.link.inv.obj = id := by
  have e := congrArg (fun f => f.obj) A.link.inv_hom_id
  rw [CohomologyCat.comp_obj, A.label, CohomologyCat.id_obj] at e
  exact e

def box : DGModel (X ⊗ Y) where
  dg := (A.cat ⊗ B.cat).dg
  link := A.link ⊗ᵢ B.link
  label := by
    change (A.link.hom ⊗ₘ B.link.hom).obj = _
    rw [CohomologyCat.tensorHom_obj, A.label, B.label]; rfl

def canonical (X : CohomologyCat) : DGModel X :=
  ⟨X.dg, .refl _, rfl⟩

abbrev one : DGModel (𝟙_ CohomologyCat) := canonical _

def Over (f : A.cat ⟶ B.cat) (φ : X ⟶ Y) : Prop :=
  f.cohomology ≫ B.link.hom = A.link.hom ≫ φ

def onCohomology (φ : X ⟶ Y) : A.cat.cohomologyObj ⟶ B.cat.cohomologyObj :=
  A.link.hom ≫ φ ≫ B.link.inv

lemma onCohomology_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    onCohomology A C (φ ≫ ψ) = onCohomology A B φ ≫ onCohomology B C ψ := by
  unfold onCohomology
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]

lemma over_iff (f : A.cat ⟶ B.cat) (φ : X ⟶ Y) :
    Over A B f φ ↔ f.cohomology = onCohomology A B φ :=
  by rw [Over,onCohomology,← cancel_mono B.link.inv,Category.assoc,
    B.link.hom_inv_id, comp_id, Category.assoc]

lemma over_id : Over A A (𝟙 _) (𝟙 _) := by
  rw [Over, MarkedDG.id_cohomology, id_comp, comp_id]

lemma over_state (x : X.Obj) :
    Over one A (A.cat.point x) (CohomologyCat.state x) := by
  unfold Over
  apply CohomologyCat.unit_ext
  simp only [CohomologyCat.comp_obj, A.label, CohomologyCat.state_obj, Function.comp_apply]
  rfl

lemma over_assoc :
    Over ((A.box B).box C) (A.box (B.box C))
      (α_ A.cat B.cat C.cat).hom (α_ X Y Z).hom := by
  change (α_ A.cat B.cat C.cat).hom.cohomology ≫ _ = _
  rw [MarkedDG.assoc_cohomology]
  exact (associator_naturality A.link.hom B.link.hom C.link.hom).symm

lemma over_left :
    Over A (one.box A) (λ_ A.cat).inv (λ_ X).inv := by
  change (λ_ A.cat).inv.cohomology ≫ _ = _
  rw [MarkedDG.left_cohomology]
  exact (leftUnitor_inv_naturality A.link.hom).symm

lemma over_right :
    Over A (A.box one) (ρ_ A.cat).inv (ρ_ X).inv := by
  change (ρ_ A.cat).inv.cohomology ≫ _ = _
  rw [MarkedDG.right_cohomology]
  exact (rightUnitor_inv_naturality A.link.hom).symm

variable {A B C D} {f : A.cat ⟶ B.cat} {φ : X ⟶ Y}

namespace Over

lemma mat (h : Over A B f φ) : f.cohomology = onCohomology A B φ :=
  (over_iff ..).mp h

lemma comp {g : B.cat ⟶ C.cat} {ψ : Y ⟶ Z}
    (h : Over A B f φ) (k : Over B C g ψ) :
    Over A C (f ≫ g) (φ ≫ ψ) := by
  rw [over_iff, MarkedDG.comp_cohomology, h.mat, k.mat, onCohomology_comp A B C]

lemma obj (h : Over A B f φ) : f.obj = φ.obj := by
  have e := congrArg (fun k => k.obj) h.mat
  simp only [onCohomology, CohomologyCat.comp_obj, A.label, B.label_inv] at e
  exact e

lemma color (h : Over A B f φ) (t : ArrowUnit X.dg) :
    f.arrowUnit (A.link.inv.arrowUnit t) = B.link.inv.arrowUnit (φ.arrowUnit t) := by
  have e : A.link.inv ≫ f.cohomology = φ ≫ B.link.inv := by
    rw [h.mat, onCohomology, A.link.inv_hom_id_assoc]
  rw [← MarkedDG.Hom.cohomology_arrowUnit, ← CohomologyCat.comp_arrowUnit, e,
      CohomologyCat.comp_arrowUnit]

lemma tensor {g : C.cat ⟶ D.cat} {ψ : Z ⟶ W}
    (h : Over A B f φ) (k : Over C D g ψ) :
    Over (A.box C) (B.box D) (f ⊗ₘ g) (φ ⊗ₘ ψ) := by
  change (f ⊗ₘ g).cohomology ≫ (B.link.hom ⊗ₘ D.link.hom) =
    (A.link.hom ⊗ₘ C.link.hom) ≫ _
  unfold Over at h k
  rw [MarkedDG.tensor_cohomology, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, k]

lemma ff (h : Over A B f φ) (p : CohomologyCat.QuasiFullyFaithful φ) :
    MarkedDG.QuasiFullyFaithful f := by
  rw [← MarkedDG.cohomology_qff_iff, h.mat]
  exact (CohomologyCat.qff_of_iso A.link.hom).comp (p.comp (CohomologyCat.qff_of_iso B.link.inv))

lemma dk (h : Over A B f φ) (p : CohomologyCat.DKEquivalence φ) : MarkedDG.DKEquivalence f := by
  rw [← MarkedDG.cohomology_dk_iff, h.mat]
  exact (CohomologyCat.dk_of_iso A.link.hom).comp (p.comp (CohomologyCat.dk_of_iso B.link.inv))

lemma iso (h : Over A B f φ) [IsIso φ] : IsIso f :=
  (h.ff (CohomologyCat.qff_of_iso _)).isIso (by rw [h.obj]; exact CohomologyCat.obj_bij_of_iso _)

lemma post_cancel (h : Over A B f φ) (p : CohomologyCat.QuasiFullyFaithful φ)
    {g k : C.cat ⟶ A.cat} {ψ} (g' : Over C A g ψ) (k' : Over C A k ψ)
    (e : g ≫ f = k ≫ f) : g = k :=
  (h.ff p).cancel (congrFun (g'.obj.trans k'.obj.symm)) e

lemma post_lift (h : Over A B f φ) (p : CohomologyCat.QuasiFullyFaithful φ)
    {j : C.cat ⟶ B.cat} {ψ} (j' : Over C B j (ψ ≫ φ)) :
    ∃ g, Over C A g ψ ∧ g ≫ f = j := by
  have e : j.cohomology = onCohomology C A ψ ≫ f.cohomology := by
    rw [j'.mat, h.mat, onCohomology_comp C A B]
  simp only [over_iff]
  exact (h.ff p).cohomology_lift e

lemma pre_cancel (h : Over A B f φ) (p : CohomologyCat.DKEquivalence φ)
    {g k : B.cat ⟶ C.cat} {ψ} (g' : Over B C g ψ) (k' : Over B C k ψ)
    (e : f ≫ g = f ≫ k) : g = k :=
  (h.dk p).pre_cancel (g'.mat.trans k'.mat.symm) e

lemma pre_lift (h : Over A B f φ) (p : CohomologyCat.DKEquivalence φ)
    {j : A.cat ⟶ C.cat} {ψ} (j' : Over A C j (φ ≫ ψ)) :
    ∃ g, Over B C g ψ ∧ f ≫ g = j := by
  have e : j.cohomology = f.cohomology ≫ onCohomology B C ψ := by
    rw [j'.mat, h.mat, onCohomology_comp A B C]
  simp only [over_iff]
  exact (h.dk p).pre_lift e

end Over

def LiftsComparison (B : DGModel Y) {T : MarkedDG} (f g : T ⟶ B.cat) (p : T.Obj → ArrowUnit Y.dg) :
    Prop :=
  MarkedDG.Comparison f g (fun i => B.link.inv.arrowUnit (p i))

namespace LiftsComparison

variable {S T : MarkedDG} {f g k : T ⟶ B.cat} {p q : T.Obj → ArrowUnit Y.dg}

lemma congr (h : LiftsComparison B f g p) (e : ∀ i, p i = q i) : LiftsComparison B f g q :=
  funext e ▸ h

lemma one : LiftsComparison B f g 1 ↔ f = g := by
  simp only [LiftsComparison, Pi.one_apply, map_one]
  exact MarkedDG.comparison_one

lemma eq (h : LiftsComparison B f g p) (l : LiftsComparison B f k p) : g = k :=
  MarkedDG.Comparison.eq h l

lemma pre (h : LiftsComparison B f g p) (j : S ⟶ T) :
    LiftsComparison B (j ≫ f) (j ≫ g) (fun i => p (j.obj i)) :=
  MarkedDG.Comparison.pre h j

lemma post (h : LiftsComparison B f g p) {j ψ} (e : Over B C j ψ) :
    LiftsComparison C (f ≫ j) (g ≫ j) (fun i => ψ.arrowUnit (p i)) :=
  (MarkedDG.Comparison.post h j).congr fun _ => e.color _

end LiftsComparison

namespace Over
variable {g : A.cat ⟶ B.cat} {ψ : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
variable (h : Over A B f φ)
include h

lemma slide (m : CohomologyCat.Comparison φ ψ p) :
    ∃ g, Over A B g ψ ∧ LiftsComparison B f g p := by
  have t :
      CohomologyCat.Comparison f.cohomology (onCohomology A B ψ) (fun i => B.link.inv.arrowUnit
          (p i)) := by
    rw [h.mat]
    exact ((m.post B.link.inv).pre A.link.hom).congr fun i => by rw [A.label]; rfl
  obtain ⟨g, v, e⟩ := MarkedDG.cohomology_slide f t
  exact ⟨g, (over_iff ..).mpr e, v⟩

lemma post_liftsComparison {T : MarkedDG} {u v : T ⟶ A.cat} {q : T.Obj → ArrowUnit X.dg}
    (ff : CohomologyCat.QuasiFullyFaithful φ)
    (sq : ∀ i, ArrowUnit.RepresentsIso (u.obj i) (v.obj i) (q i))
    (e : LiftsComparison B (u ≫ f) (v ≫ f) (fun i => φ.arrowUnit (q i))) :
    LiftsComparison A u v q := by
  apply (h.ff ff).comparison
  · intro i
    have t := A.link.inv.representsIso (sq i)
    rw [A.label_inv] at t
    exact t
  · exact (MarkedDG.Comparison.congr e fun _ => (h.color _).symm)

lemma pre_liftsComparison {u v μ ν q} (dk : CohomologyCat.DKEquivalence φ)
    (u' : Over B C u μ) (v' : Over B C v ν) (m : CohomologyCat.Comparison μ ν q)
    (e : LiftsComparison C (f ≫ u) (f ≫ v) (fun i => q (φ.obj i))) :
    LiftsComparison C u v q := by
  obtain ⟨w, w', s⟩ := u'.slide m
  have t := s.pre f
  rw [h.obj] at t
  rwa [h.pre_cancel dk w' v' (t.eq e)] at s

end Over

lemma ff_pick {I J : Type} (A : Morita.IndexedCategory J) (f : I → J) :
    MarkedDG.QuasiFullyFaithful (A.inclusion f).markedMap := by
  intro i j
  rw [funext (MarkedDG.marked_map _), funext (A.inclusion_apply f)]
  exact Function.bijective_id

lemma ff_left {φ : X ⟶ Y} {ψ : Y ⟶ Z} (ff : CohomologyCat.QuasiFullyFaithful ψ)
    (h : CohomologyCat.QuasiFullyFaithful (φ ≫ ψ)) : CohomologyCat.QuasiFullyFaithful φ := by
  intro i j
  exact (Function.Bijective.of_comp_iff' (ff _ _) _).mp (h i j)

lemma pull (B : DGModel Y) (ff : CohomologyCat.QuasiFullyFaithful φ) :
    ∃ (A : DGModel X), ∃ f, Over A B f φ := by
  let G := B.dg.restrict φ.obj
  let f : G.indexed ⟶ B.cat := (B.dg.inclusion φ.obj).markedMap
  obtain ⟨l, hl, e⟩ := ff.lift_exists (f.cohomology ≫ B.link.hom) id (fun _ => by
    rw [CohomologyCat.comp_obj, B.label]; rfl)
  have lf : CohomologyCat.QuasiFullyFaithful l := ff_left ff (by
    rw [e]
    exact ((MarkedDG.cohomology_qff_iff f).mpr (ff_pick _ _)).comp (CohomologyCat.qff_of_iso _))
  have : IsIso l := lf.isIso (by rw [hl]; exact Function.bijective_id)
  exact ⟨⟨G, asIso l, hl⟩, f, e.symm⟩

lemma push (A : DGModel X) (dk : CohomologyCat.DKEquivalence φ) :
    ∃ (B : DGModel Y), ∃ f, Over A B f φ := by
  obtain ⟨ψ, p, v⟩ := dk.lift (𝟙 Y)
  have ff := ff_left dk.qff (v.qff (CohomologyCat.qff_id _))
  obtain ⟨B, g, g'⟩ := pull A ff
  have t : CohomologyCat.Comparison (𝟙 X ≫ φ) ((φ ≫ ψ) ≫ φ) (fun i => p (φ.obj i)) := by
    simpa only [id_comp, Category.assoc, comp_id] using v.pre φ
  obtain ⟨_, u, _⟩ := dk.qff.comparison_lift t
  obtain ⟨h, h', _⟩ := (over_id A).slide u
  obtain ⟨f, f', _⟩ := g'.post_lift ff h'
  exact ⟨B, f, f'⟩

end DGModel
end Geometry.Skein.DiskEnhancement

end

end OAI
