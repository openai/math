import OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClasses
import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization
import OAI.CategoryTheory.DG.Height

/-!
Truncation describes maps from an even discrete source in terms of their maps on cohomology.
-/

namespace OAI.CategoryTheory.BigradedDG.EvenSource

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

open scoped Morita
open Morita.AlgebraMorphismClass

variable (h : DG.Height)
variable {X Y : Cochain}

lemma exists_lift (s : h.BoundedCohomologyAbove X) (f : Morita.CohomologyMap X Y)
    (x : Morita.Cohomology X) :
    ∃ y, (Morita.CohomologyMap.ofMap (h.cut 0 Y).inc) y = f x := by
  induction x using X.coh.cx.toGrading.induction with
  | A x y a b =>
    obtain ⟨u, eu⟩ := a
    obtain ⟨v, ev⟩ := b
    exact ⟨u+v, by rw [map_add, map_add, eu, ev]⟩
  | H d x g =>
    rcases le_or_gt (h.weight d) 0 with b|b
    · obtain ⟨y, _, e⟩ := h.class_lift (f.map_degree g) b
      exact ⟨y, e⟩
    · exact ⟨0, by rw [s d b x g, map_zero, map_zero]⟩

lemma lift_degree_zero (X : Cochain) :
    ∀ t : Morita.Cohomology X, Morita.Homogeneous 0 t →
    ∃ y, Morita.Homogeneous 0 y ∧ Morita.CohomologyMap.ofMap (h.cut 0 X).inc y = t :=
  fun _ g => h.class_lift g h.zero.le

lemma reflect_bij (f : Morita.CohomologyMap X Y)
    (g : Morita.CohomologyMap (h.cut 0 X).c (h.cut 0 Y).c)
    (e : ∀ x, Morita.CohomologyMap.ofMap (h.cut 0 Y).inc (g x) =
        f (Morita.CohomologyMap.ofMap (h.cut 0 X).inc x))
    (hf : Bijective f) :
    Bijective g := by
  constructor
  · intro x y eq
    exact h.class_injective (hf.injective (by rw [←e, ←e, eq]))
  · intro y
    obtain ⟨x, hx⟩ := exists_lift h (h.nonpositiveSupport_cut Y).upper
      ((f.inv hf).comp (Morita.CohomologyMap.ofMap (h.cut 0 Y).inc)) y
    exact ⟨x, h.class_injective
        (by rw [e, hx, Morita.CohomologyMap.comp_apply, Morita.CohomologyMap.apply_inv])⟩

variable {A B : Morita.DGAlgebra}

def incl (A : Morita.DGAlgebra) := ofFunctor (h.incl A)

lemma incl_iso (s : h.BoundedCohomologyAbove (A.homComplex () ())) : (incl h A).IsIso :=
  (ofMorphism_isIso (Morita.toQuasiFunctor (h.incl A))).mpr
    (h.incl_ff (fun _ _ => s))

lemma truncate (f : Morita.AlgebraMorphismClass A B) :
    ∃ F : Morita.AlgebraMorphism (h.truncateCategory A) (h.truncateCategory B),
      h.NonpositiveSupport (F.bimodule.c () ()) ∧ F.algebraClass ≫ₜ incl h B = incl h A ≫ₜ f := by
  induction f using ind with
  | ofAlgebraClass F =>
    let P := h.truncateBimodule 0 F.bimodule
    obtain ⟨t, gt, et⟩ :
        ∃ t : P.bimodule.cohomology () (), Morita.Homogeneous 0 t ∧ P.inc.mapCohomology t = F.mark () :=
      lift_degree_zero h _ _ (F.degree_mark ())
    let u := Morita.CohomologyMap.atLeft (F.bimodule.pairRight () () ()) (F.degree_mark ())
    let v := Morita.CohomologyMap.atLeft (P.bimodule.pairRight () () ()) gt
    have b : Bijective v := by
      refine reflect_bij h u v ?_ (F.universal () ())
      intro x
      have eq (z : P.bimodule.cohomology () ()) :
          (P.inc.mapCohomology (z ◁ x)) =
            (show F.bimodule.cohomology () () from P.inc.mapCohomology z) ◁
              (Morita.CohomologyMap.ofMap (h.cut 0 (B.homComplex () ())).inc x) := by
        obtain ⟨_, _, rfl⟩ := ((h.truncateCategory B).homComplex () ()).surj x
        obtain ⟨_, _, rfl⟩ := (P.bimodule.c () ()).surj z
        rfl
      exact (eq t).trans (congrArg (fun z : F.bimodule.cohomology () () => z ◁ _) et)
    let G : Morita.AlgebraMorphism (h.truncateCategory A) (h.truncateCategory B) :=
      ⟨P.bimodule, fun _ => t, fun _ => gt, fun _ _ => b⟩
    exact ⟨G, h.nonpositiveSupport_cut _, square G F _ _ P.inc.toZigzag
      ((Morita.BimoduleMap.toZigzag_h _ _).trans et)⟩

section
variable {h} (s : h.NonpositiveSupport (A.homComplex () ()))
  (u : h.NonpositiveSupport (B.homComplex () ()))
  (t : h.BoundedCohomologyBelow (B.homComplex () ()))

open DG.Height

/-- Strict-upper target reduction of an arrow by its class formula. -/
lemma reduce (F : Morita.AlgebraMorphism A B) (sn : h.NonpositiveSupport (F.bimodule.c () ()))
    (f : Morita.GradedAlgebraMap A B)
    (e : ∀ x, F.mapCohomology (i := ()) (i' := ()) x = f.toCohomologyMap x) :
    F.algebraClass ≫ₜ ofFunctor (project u t) = ofFunctor (toCohomology s t f) := by
  dsimp only [Morita.AlgebraMorphism, _root_.id] at *
  let k := Morita.CohomologyMap.atLeft (F.bimodule.pairRight () () ()) (F.degree_mark ())
  let r := k.inv (F.universal () ())
  have inv (y) : F.mark () ◁ r y = y := k.apply_inv _ y
  have left (x : A.cohomHom () ()) (y : F.bimodule.cohomology () ()) :
      r (x ▷ y) = f.toCohomologyMap x ⋄ r y := by
    apply (F.universal () ()).injective
    dsimp only
    rw [inv, ←e, ←Morita.rightAction_assoc, F.lift_mark, Morita.actions_commute, inv]
  have right (x : F.bimodule.cohomology () ()) (y : B.cohomHom () ()) : r (x ◁ y) = r x ⋄ y := by
    apply (F.universal () ()).injective
    dsimp only
    rw [inv, ←Morita.rightAction_assoc, inv]
  have mark : r (F.mark ()) = B.one () :=
    (F.universal () ()).injective ((inv _).trans (Morita.rightAction_one _).symm)
  let G : Morita.AlgebraMorphism A B.cohomologyCategory :=
    Morita.toQuasiFunctor (toCohomology s t f)
  let m : Morita.BimoduleMap F.bimodule (G.bimodule.resR (project u t)) := ⟨{
    f := fun _ _ => r.liftToCohomology
    left_natural := fun _ _ _ => liftToCohomology_pair s sn t (F.bimodule.pairLeft () () ()) (B.compPair () () ())
      f.toCohomologyMap r r left
    right_natural := fun _ _ _ => liftToCohomology_pair sn u t (F.bimodule.pairRight () () ()) (B.compPair () () ())
      r (Morita.CohomologyMap.id _) r right
  }⟩
  exact post F G _ m.toZigzag ((Morita.BimoduleMap.toZigzag_h _ _).trans
    ((r.liftToCohomology_cohomology _).trans (congrArg (Morita.CohomologyMap.iteratedCohomology _) mark)))

lemma project_iso : (ofFunctor (project u t)).IsIso :=
  (ofFunctor_isIso _).mpr (project_quasi u t)

include s u t

lemma exists_small (f : Morita.GradedAlgebraMap A B) :
    ∃ g : Morita.AlgebraMorphismClass A B, ∀ x, g.onCohomology x = f.toCohomologyMap x := by
  let p := ofFunctor (project u t)
  have i : p.IsIso := project_iso u t
  refine ⟨ofFunctor (toCohomology s t f) ≫ₜ i.inv, fun x => i.bijective.injective ?_⟩
  rw [←comp_onCohomology, assoc, i.right, Morita.AlgebraMorphismClass.comp_id]
  dsimp only [p]
  rw [ofFunctor_onCohomology, ofFunctor_onCohomology, toCohomology_h, project_h]
  rfl

lemma path_of_eq_truncated (F G : Morita.AlgebraMorphism A B)
    (sf : h.NonpositiveSupport (F.bimodule.c () ())) (sg : h.NonpositiveSupport
        (G.bimodule.c () ()))
    (e : ∀ x, G.algebraClass.onCohomology x = F.algebraClass.onCohomology x) : F.algebraClass =
      G.algebraClass := by
  let q : Morita.GradedAlgebraMap A B :=
    ⟨F.mapCohomology, F.mapCohomology_mul, F.mapCohomology_one ()⟩
  apply (project_iso u t).cancel_right
  exact (reduce s u t F sf q (fun _ => rfl)).trans (reduce s u t G sg q e).symm

end

lemma incl_inj : Injective (incl h B).onCohomology := by
  rw [incl, ofFunctor_onCohomology]
  exact h.class_injective

lemma path_of_eq_cohomology (s : h.BoundedCohomologyAbove (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (B.homComplex () ()))
    {f g : Morita.AlgebraMorphismClass A B} (e : ∀ x, f.onCohomology x = g.onCohomology x) : f =
      g := by
  obtain ⟨F, sf, ef⟩ := truncate h f
  obtain ⟨G, sg, eg⟩ := truncate h g
  apply (incl_iso h s).cancel_left
  refine ef.symm.trans ((congrArg (fun x => x ≫ₜ incl h B) ?_).trans eg)
  have a := h.nonpositiveSupport_cut (A.homComplex () ())
  have b := h.nonpositiveSupport_cut (B.homComplex () ())
  refine path_of_eq_truncated (A := h.truncateCategory A) (B := h.truncateCategory B) a b t.cut F G
    sf sg (fun x => incl_inj h ?_)
  rw [←comp_onCohomology, ←comp_onCohomology, ef, eg, comp_onCohomology, comp_onCohomology, e]

def cohomologyHom (f : Morita.AlgebraMorphismClass A B) : Morita.GradedAlgebraMap A B :=
  ⟨f.onCohomology, map_mul f.algebraMap, map_one f.algebraMap⟩

lemma lift_through_truncation (s : h.BoundedCohomologyAbove (A.homComplex () ()))
    (f : Morita.GradedAlgebraMap A B) :
    ∃ g : Morita.GradedAlgebraMap A (h.truncateCategory B), ∀ x, (incl h B).onCohomology
      (g.toCohomologyMap x) = f.toCohomologyMap x := by
  have lifts (x) : ∃ y, (incl h B).onCohomology y = f.toCohomologyMap x := by
    rw [incl, ofFunctor_onCohomology]
    exact exists_lift h s f.toCohomologyMap x
  choose g eg using lifts
  let k : Morita.CohomologyMap (A.homComplex () ()) ((h.truncateCategory B).homComplex () ()) := {
    toFun := g
    map_add' := fun x y => incl_inj h (by rw [map_add, eg, eg, eg, map_add])
    map_smul' := fun c x => incl_inj h (by rw [map_smul, eg, eg, map_smul]; rfl)
    graded := fun _ x p => (incl h B).onCohomology.reflects_degree (incl_inj h)
      (show Morita.Homogeneous _ ((incl h B).onCohomology (g x)) from (eg x).symm ▸ f.toCohomologyMap.map_degree p)
  }
  have mul := (cohomologyHom (incl h B)).mul
  have unit := (cohomologyHom (incl h B)).one
  dsimp only [cohomologyHom] at mul unit
  have m (x y) : g (x ⋄ y) = g x ⋄ g y :=
    incl_inj h (by rw [eg, mul, eg, eg, f.mul])
  have o : g (A.one ()) = (h.truncateCategory B).one () :=
    incl_inj h (by rw [eg, unit, f.one])
  exact ⟨⟨k, m, o⟩, eg⟩

def compCohomologyHom {C : Morita.DGAlgebra} (f : Morita.GradedAlgebraMap A B)
    (g : Morita.GradedAlgebraMap B C) :
    Morita.GradedAlgebraMap A C where
  toCohomologyMap := g.toCohomologyMap.comp f.toCohomologyMap
  mul _ _ := by simp [f.mul,g.mul]
  one := by simp [f.one,g.one]

lemma exists_realizing_map (s : h.BoundedCohomologyAbove (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (B.homComplex () ())) (f : Morita.GradedAlgebraMap A B) :
    ∃ g : Morita.AlgebraMorphismClass A B, g.onCohomology = f.toCohomologyMap := by
  obtain ⟨f', e⟩ := lift_through_truncation h s f
  have a : h.NonpositiveSupport ((h.truncateCategory A).homComplex () ()) :=
    h.nonpositiveSupport_cut _
  have b : h.NonpositiveSupport ((h.truncateCategory B).homComplex () ()) :=
    h.nonpositiveSupport_cut _
  obtain ⟨g, eg⟩ := exists_small a b t.cut (compCohomologyHom (cohomologyHom (incl h A)) f')
  have i := incl_iso h s
  refine ⟨i.inv ≫ₜ g ≫ₜ incl h B, DFunLike.ext _ _ fun x => ?_⟩
  rw [comp_onCohomology, comp_onCohomology, eg]
  change (incl h B).onCohomology (f'.toCohomologyMap ((incl h A).onCohomology _)) = _
  rw [e, ←comp_onCohomology, i.right, id_onCohomology]

lemma classify_maps (s : h.BoundedCohomologyAbove (A.homComplex () ()))
    (t : h.BoundedCohomologyBelow (B.homComplex () ())) :
    (∀ F G : Morita.AlgebraMorphism A B, F.ring = G.ring → Nonempty (F.MarkedIso G)) ∧
    (∀ f : Morita.AlgebraCohomology A →ₐ[ℂ] Morita.AlgebraCohomology B,
      (∀ g x, Morita.Homogeneous g (Morita.CohomologyEnd.val x) → Morita.Homogeneous g (f x).val) →
      ∃ F : Morita.AlgebraMorphism A B, F.ring = f) := by
  constructor
  · intro F G e
    exact ofMorphism_eq.mp (path_of_eq_cohomology h s t (fun x => DFunLike.congr_fun e
          (Morita.toEnd x)))
  · intro f gr
    obtain ⟨g, eg⟩ := exists_realizing_map h s t (.ofRing f gr)
    induction g using ind with
    | ofAlgebraClass F =>
      exact ⟨F, DFunLike.ext _ _ fun x => DFunLike.congr_fun eg x.val⟩

def deltaHeight : DG.Height where
  weight := totalDegree
  add := by intros; dsimp [totalDegree]; omega
  step := rfl

end

end OAI.CategoryTheory.BigradedDG.EvenSource

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex
open EvenSource

theorem maps_from_even_discrete : Morita.AntidiagonalMorphismClassification := by
  intro A B s t
  refine classify_maps deltaHeight ?_ t
  intro d b x g
  by_contra n
  obtain ⟨m, rfl⟩ := s.supported g n
  change 0 < -2*m+2*m at b
  omega

end

end OAI.CategoryTheory.BigradedDG
