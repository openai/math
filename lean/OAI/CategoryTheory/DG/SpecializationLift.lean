import OAI.CategoryTheory.DG.TensorStable
import OAI.Geometry.Skein.DiskEnhancement.TensorRigidity

/-!
Unary specializations detect equality on cohomology and give a lifting criterion along quasi-fully
faithful arrows.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG
open _root_.CategoryTheory Category MonoidalCategory

namespace MarkedDG

variable {X Y Z : MarkedDG}

lemma state_cohomology (i : X.Obj) :
    (state (X := X) i).cohomology = CohomologyCat.state (X := X.cohomologyObj) i :=
  CohomologyCat.unit_ext rfl

lemma factorL_cohomology (y : Y.Obj) :
    (factorL X y).cohomology = CohomologyCat.factorL X.cohomologyObj (Y := Y.cohomologyObj) y := by
  rw [factorL, comp_cohomology, right_cohomology, tensor_cohomology, id_cohomology,
      state_cohomology]
  rfl

lemma factorR_cohomology (x : X.Obj) :
    (factorR x Y).cohomology = CohomologyCat.factorR (X := X.cohomologyObj) x Y.cohomologyObj := by
  rw [factorR, comp_cohomology, left_cohomology, tensor_cohomology, id_cohomology, state_cohomology]
  rfl

lemma cohomology_slots {f g : X ⊗ Y ⟶ Z}
    (l : ∀ y, (factorL X y ≫ f).cohomology = (factorL X y ≫ g).cohomology)
    (r : ∀ x, (factorR x Y ≫ f).cohomology = (factorR x Y ≫ g).cohomology) :
    f.cohomology = g.cohomology := by
  refine CohomologyCat.slots_ext (f := f.cohomology) (g := g.cohomology) (X := X.cohomologyObj)
    (Y := Y.cohomologyObj)
    (fun y => by rw [← factorL_cohomology (X := X) (Y := Y), ← comp_cohomology, ← comp_cohomology, l])
    (fun x => by rw [← factorR_cohomology (X := X) (Y := Y), ← comp_cohomology, ← comp_cohomology, r])

end MarkedDG

universe w
variable {I : Type} [Finite I] {X Y : I → MarkedDG} {A B : MarkedDG}

namespace TensorProducts

open MarkedDG

variable (C : IndexedTensor X) {s : Set I}

lemma project_label {i} (h : i ∈ s) (x y : ∀ i, (X i).Obj)
    (e : label C s x = label C s y) : x i = y i := by
  have t := congrArg (factorSlot C h).hom.obj e
  rw [factorSlot_label, factorSlot_label] at t
  exact Prod.mk.inj t |>.1

lemma evalFamily_pureLabel (s : Set I) (F : LaxLabels.{w} MarkedDG) (z : ∀ i, F.obj (X i))
    (x : ∀ i, (X i).Obj) (h : ∀ i ∈ s, z i = F.labelOfObj (x i)) :
    evalFamily C s F z = F.labelOfObj (label C s x) := by
  rw [show evalFamily C s F z = evalFamily C s F (fun i => F.labelOfObj (x i)) from ?_]
  · rw [evalFamily, F.labelInput_of_family]; rfl
  · exact C.get_congr _ (by simpa)

private def RepresentsSlot {i : I} (x : ∀ i, (X i).Obj) (k : X i ⟶ block C s) : Prop :=
  ∀ (F : LaxLabels.{1} MarkedDG) (z : ∀ i, F.obj (X i)),
    (∀ j ∈ s, j ≠ i → z j = F.labelOfObj (x j)) →
    F.map k (z i) = evalFamily C s F z

private lemma mat_ext (n : ∀ i, Nonempty (X i).Obj)
    {f g : block C s ⟶ A}
    (obj : ∀ l, f.obj l = g.obj l)
    (e : ∀ i ∈ s, ∀ x (k : X i ⟶ block C s), RepresentsSlot C x k →
      (k ≫ f).cohomology = (k ≫ g).cohomology) :
    f.cohomology = g.cohomology := by

  classical
  induction s using (wellFounded_lt (α:=Set I)).induction with | h s ih =>
  rcases Set.eq_empty_or_nonempty s with rfl|⟨i,p⟩
  · have : f = g := (cancel_epi C.diagram.unit.inv).mp (point_ext (obj _))
    rw [this]
  let g₀ := factorSlot C p
  have : IsIso g₀.inv.cohomology := inferInstanceAs (IsIso (cohomology.map g₀.inv))
  rw [← cancel_epi g₀.inv.cohomology, ← comp_cohomology, ← comp_cohomology]
  apply cohomology_slots
  · intro y
    obtain ⟨x, rfl⟩ := label_surjective C _ n y
    rw [← assoc, ← assoc]
    apply e i p x
    intro F z a
    apply F.map_injective g₀.hom
    rw [F.map_comp, F.map_inv_hom, map_factorL, factorSlot_evalFamily C p,
      evalFamily_pureLabel C _ F z x (fun j u => a j u.1 u.2)]
    rfl
  · intro x
    rw [← assoc, ← assoc]
    apply ih _ (Set.sdiff_singleton_ssubset.mpr p) (fun _ => obj _)
    intro j hj y k q
    rw [← assoc _ _ f, ← assoc _ _ g]
    refine e j hj.1 (Function.update y i x) _ ?_
    intro F z a
    apply F.map_injective g₀.hom
    have vi : z i = labelOfObj F x := by simpa [labelOfObj,LaxLabels.labelOfObj,state] using a i p (Ne.symm hj.2)
    rw [F.map_comp, F.map_comp, F.map_inv_hom, map_factorR, factorSlot_evalFamily C p, vi, q]
    intro l hl u
    rw [a l hl.1 u, Function.update_of_ne hl.2]

end TensorProducts

open TensorProducts

namespace SupportedMap

abbrev OnMarkedDG (X : I → MarkedDG) (A : MarkedDG) :=
  SupportedMap (IndexedTensor.choose X).diagram A

variable {s : Set I} {q q' : OnMarkedDG X A}

lemma tensorLabels_at (q : OnMarkedDG X A) (h : q.support = s)
    (F : LaxLabels.{w} MarkedDG) (x : ∀ i, F.obj (X i)) :
    F.map (q.atSupport h) (evalFamily _ _ _ x) = q.evalLabels F x :=
  (q.eval_atSupport h _).symm

private lemma specialize_at (q : OnMarkedDG X A) (h : q.support = s)
    {i x} (p : i ∈ q.support) {k} (u : RepresentsSlot (IndexedTensor.choose X) (s := s)
        (i := i) x k) :
    k ≫ q.atSupport h = q.specialize x p := by
  apply constObj_ext x
  intro F z a
  rw [F.map_comp, u F z (fun j _ => a j), q.tensorLabels_at, q.specialize_evalLabels x p z a]

lemma cohomology_at_eq (n : ∀ i, Nonempty (X i).Obj)
    (d : q.support = s) (d' : q'.support = s)
    (obj : ∀ x, q.evalLabels MarkedDG.objectLabels x = q'.evalLabels MarkedDG.objectLabels x)
    (e : ∀ x i (p : i ∈ q.support) (p' : i ∈ q'.support),
      (q.specialize x p).cohomology = (q'.specialize x p').cohomology) :
    (q.atSupport d).cohomology = (q'.atSupport d').cohomology := by
  refine mat_ext (IndexedTensor.choose X) n (fun l => ?_) ?_
  · obtain ⟨x, rfl⟩ := label_surjective (IndexedTensor.choose X) s n l
    exact (q.tensorLabels_at d MarkedDG.objectLabels x).trans
      ((obj x).trans (q'.tensorLabels_at d' MarkedDG.objectLabels x).symm)
  intro i hi x k u
  rw [specialize_at _ _ (d.symm ▸ hi) u, specialize_at _ _ (d'.symm ▸ hi) u, e x i _ (d'.symm ▸ hi)]

lemma at_inj (d : q.support = s) (d' : q'.support = s)
    (e : q.atSupport d = q'.atSupport d') : q = q' := by
  cases d'
  rw [atSupport_rfl q'] at e
  exact ext _ e

variable (f : ∀ i, X i ⟶ Y i)

abbrev precompFamily (r : OnMarkedDG Y B) : OnMarkedDG X B :=
  r.pre ((IndexedTensor.choose X).map _ f)

lemma precompFamily_evalLabels (r : OnMarkedDG Y B) (F : LaxLabels.{w} MarkedDG)
    (x : ∀ i, F.obj (X i)) :
    (r.precompFamily f).evalLabels F x = r.evalLabels F (fun i => F.map (f i) (x i)) :=
  pre_evalLabels ..

lemma precompFamily_specialize (r : OnMarkedDG Y B) (x : ∀ i, (X i).Obj) {i} (p : i ∈ r.support) :
    (r.precompFamily f).specialize x p = f i ≫ r.specialize (fun k => (f k).obj (x k)) p := by
  apply constObj_ext x
  intro F z a
  rw [specialize_evalLabels _ _ _ z a, precompFamily_evalLabels, F.map_comp]
  exact (specialize_evalLabels _ _ _ _ (fun k n => by rw [a k n, F.map_labelOfObj])).symm

lemma post_specialize (q : OnMarkedDG X A) (g : A ⟶ B) (x : ∀ i, (X i).Obj) {i}
    (p : i ∈ q.support) :
    (q.post g).specialize x p = q.specialize x p ≫ g := by
  apply constObj_ext x
  intro F z a
  rw [specialize_evalLabels _ _ _ z a, post_evalLabels, F.map_comp, specialize_evalLabels _ _ _ z a]

open MarkedDG

lemma raise_split (m : OnMarkedDG X A)
    (d : ∀ i, DKEquivalence (f i)) (k : ∀ i, Y i ⟶ X i) (h : ∀ i, k i ≫ f i = 𝟙 _)
    (e : m.map.cohomology = ((m.precompFamily k).precompFamily f).map.cohomology) :
    m = (m.precompFamily k).precompFamily f := by
  let C := IndexedTensor.choose X
  let D := IndexedTensor.choose Y
  let a := (D.map C k).app m.support
  let b := (C.map D f).app m.support
  have ab : a ≫ b = 𝟙 _ := congrArg (fun l => l.app m.support)
    (show D.map C k ≫ C.map D f = 𝟙 _ from by simp [IndexedTensor.map_comp, h, IndexedTensor.map_id])
  have db : DKEquivalence b := dk_tensorStable.map _ _ d _
  obtain ⟨l, -, t⟩ := db.pre_lift (e.trans (comp_cohomology b (a ≫ m.map)))
  refine ext rfl ?_
  rw [atSupport_rfl]
  change m.map = b ≫ a ≫ m.map
  rw [← t, ← assoc a b, ab, id_comp]

variable {g : A ⟶ B}

/-- Lift with prescribed output labels. -/
lemma qff_lift (w : OnMarkedDG X B) (hg : QuasiFullyFaithful g)
    (n : ∀ i, Nonempty (X i).Obj)
    (o : (∀ i, (X i).Obj) → A.Obj)
    (p : ∀ x y, (∀ i ∈ w.support, x i = y i) → o x = o y)
    (e : ∀ x, w.evalLabels objectLabels x = g.obj (o x)) :
    ∃ q : OnMarkedDG X A, q.post g = w ∧ ∀ x, q.evalLabels objectLabels x = o x := by
  let C := IndexedTensor.choose X
  choose x r using label_surjective C w.support n
  obtain ⟨l, obj, sq⟩ := hg.lift_exists w.map (o ∘ x) (fun i =>
    (congrArg w.map.obj (r i).symm).trans (e (x i)))
  refine ⟨⟨w.support, l⟩, ?_, ?_⟩
  · refine ext rfl ?_
    rw [atSupport_rfl]
    exact sq
  · intro y
    change l.obj (label C w.support y) = o y
    rw [obj]
    exact p _ _ (fun _ h => project_label C h _ _ (r _))

lemma qff_cancel (hg : QuasiFullyFaithful g) (n : ∀ i, Nonempty (X i).Obj)
    (obj : ∀ x, q.evalLabels objectLabels x = q'.evalLabels objectLabels x)
    (h : q.post g = q'.post g) : q = q' := by
  obtain ⟨s, f⟩ := q
  obtain ⟨t, l⟩ := q'
  have e : s = t := congrArg SupportedMap.support h
  cases e
  have d : f ≫ g = l ≫ g := eq_of_heq ((SupportedMap.mk.inj h).2)
  congr
  apply hg.cancel _ d
  intro i
  obtain ⟨x, rfl⟩ := label_surjective (IndexedTensor.choose X) s n i
  exact obj x

end SupportedMap

end

end OAI.CategoryTheory.DG
