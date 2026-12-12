import OAI.CategoryTheory.DG.Chains.Exactness
import OAI.CategoryTheory.DG.DGModule.Restriction

/-!
A family of complexes has a DG category of internal Homs. Module actions give classifying functors
to this category.
-/

/-!
## Classifying complexes

Homology of internal Hom. Invertibility for families of complexes. Classifying map of a dg
module.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

namespace ComplexFamily

set_option backward.isDefEq.respectTransparency false

open DGCat.HomComplex

variable {X Y Z : Cochain}

abbrev action :
    Morita.Cohomology (space X Y) →ₗ[ℂ] Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y :=
      (ev X Y).H.e

lemma mapH_sectionMap_class (x : Morita.Cohomology X) :
    mapH (DGCat.CohomologySection.sectionMap X) (X.coh.cl x rfl) = x := by
  induction x using X.coh.cx.toGrading.induction with
  | A x y hx hy =>
    rw [X.coh.cl_add rfl rfl, CochainMap.map_add, hx, hy]
  | H i x hx =>
    rw [← X.coh.includeDegree_elem (show x ∈ X.coh.cx.cycles i from ⟨hx, rfl⟩),
      mapH_degree, DGCat.CohomologySection.cohom_sectionMap, X.includeDegree_extract hx]

lemma action_pre (f : Hom X Y) (a : Morita.Cohomology (space Y Z)) (x : Morita.Cohomology X) :
    action (mapH (pre Z f) a) x = action a (mapH f x) := by
  obtain ⟨u, hu, rfl⟩ := (space Y Z).surj a
  obtain ⟨y, hy, rfl⟩ := X.surj x
  unfold action
  rw [mapH_cl, mapH_cl, Pairing.H_cl, Pairing.H_cl]
  exact Z.cl_congr (ev_pre ..)

lemma action_post (f : Hom Y Z) (a : Morita.Cohomology (space X Y)) (x : Morita.Cohomology X) :
    action (mapH (post X f) a) x = mapH f (action a x) := by
  obtain ⟨u, hu, rfl⟩ := (space X Y).surj a
  obtain ⟨y, hy, rfl⟩ := X.surj x
  unfold action
  rw [mapH_cl, Pairing.H_cl, Pairing.H_cl, mapH_cl]
  exact Z.cl_congr (ev_post ..)

lemma action_eq {a : Morita.Cohomology (space X Y)} {t : space X.coh Y.coh}
    {ht : (space X.coh Y.coh).d t = 0}
    (e : mapH (pre Y (DGCat.CohomologySection.sectionMap X)) a =
      mapH (post X.coh (DGCat.CohomologySection.sectionMap Y)) ((space X.coh Y.coh).cl t ht))
    (x : Morita.Cohomology X) :
    action a x = (ev X.coh Y.coh).e t x := by
  calc
    _ = action (mapH (pre Y (DGCat.CohomologySection.sectionMap X)) a) (X.coh.cl x rfl) := by
      rw [action_pre, mapH_sectionMap_class]
    _ = _ := by
      rw [e, action_post, action, Pairing.H_cl, mapH_sectionMap_class]

lemma action_injective :
    Function.Injective (action (X := X) (Y := Y)) := by
  intro a b h
  apply ((quasi_iff_total _).mp
    (pre_quasi (W := Y) (DGCat.CohomologySection.quasi_sectionMap X))).1
  have sur := ((quasi_iff_total _).mp
    (post_quasi (W := X.coh) (DGCat.CohomologySection.quasi_sectionMap Y))).2
  obtain ⟨x, hx⟩ := sur (mapH (pre Y (DGCat.CohomologySection.sectionMap X)) a)
  obtain ⟨y, hy⟩ := sur (mapH (pre Y (DGCat.CohomologySection.sectionMap X)) b)
  obtain ⟨t, ht, rfl⟩ := (space X.coh Y.coh).surj x
  obtain ⟨u, hu, rfl⟩ := (space X.coh Y.coh).surj y
  have : t = u := ev_ext' (fun z => by
    rw [← action_eq hx.symm, ← action_eq hy.symm, h])
  subst u
  exact hx.symm.trans hy

lemma action_lift (i : Degree) (f : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y)
    (hf : ∀ j x, Morita.Homogeneous j x → Morita.Homogeneous (i+j) (f x)) :
    ∃ a : Morita.Cohomology (space X Y), Morita.Homogeneous i a ∧ action a = f := by
  let θ : DGCat.HomComplex.HomogeneousMap X.coh Y.coh i := ⟨f, hf⟩
  have e : boundary X.coh Y.coh i θ = 0 := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    rw [boundary_apply]
    change (0 : Morita.Cohomology Y) - _ • f 0 = 0
    rw [map_zero, smul_zero, sub_zero]
  have ht : (space X.coh Y.coh).d (inclusion i θ) = 0 := by
    rw [d_inclusion, e, map_zero]
  refine ⟨reverse (pre Y (DGCat.CohomologySection.sectionMap X))
      (pre_quasi (DGCat.CohomologySection.quasi_sectionMap _))
    (mapH (post X.coh (DGCat.CohomologySection.sectionMap Y)) ((space X.coh Y.coh).cl _ ht)),
    CochainMap.preservesDegree _ (CochainMap.preservesDegree _ (Cochain.cl_G _ _ (inclusion_degree _))), ?_⟩
  ext x
  rw [action_eq (mapH_reverse ..), ev_inclusion]

lemma reflect_gr (i : Degree) (f : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y)
    (hf : ∀ j x, Morita.Homogeneous j x → Morita.Homogeneous (i+j) (f x))
      (inj : Function.Injective f)
    {j} {x} (h : Morita.Homogeneous j (f x)) :
    Morita.Homogeneous (-i+j) x := by
  have proj (y : Morita.Cohomology X) :
      f (X.coh.cx.proj (-i+j) y) = Y.coh.cx.proj j (f y) := by
    induction y using X.coh.cx.toGrading.induction with
    | A u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

    | H k y hy =>
      by_cases e : -i+j = k
      · subst k
        rw [X.coh.cx.mem_component.mp hy, Y.coh.cx.mem_component.mp (by
          simpa using hf _ _ hy : Morita.Homogeneous j (f y))]
      have ne : j ≠ i+k := fun w => e (by rw [w]; abel)
      rw [X.coh.cx.proj_eq_zero_of_ne e hy, Y.coh.cx.proj_eq_zero_of_ne ne (hf _ _ hy), map_zero]
  apply X.coh.cx.mem_component.mpr
  exact inj ((proj _).trans (Y.coh.cx.mem_component.mp h))

lemma action_comp (a : Morita.Cohomology (space X Y)) (b : Morita.Cohomology (space Y Z))
    (x : Morita.Cohomology X) :
    action ((DGCat.HomComplex.comp X Y Z).H.e b a) x = action b (action a x) := by
  obtain ⟨_, _, rfl⟩ := (space X Y).surj a
  obtain ⟨_, _, rfl⟩ := (space Y Z).surj b
  obtain ⟨_, _, rfl⟩ := X.surj x
  unfold action
  rw [Pairing.H_cl, Pairing.H_cl, Pairing.H_cl, Pairing.H_cl]
  exact Z.cl_congr (comp_ev ..)

lemma action_id (x : Morita.Cohomology X) :
    action ((space X X).cl _ (unit_closed X)) x = x := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  rw [action, Pairing.H_cl]
  exact X.cl_congr (unit_ev ..)

lemma action_deg {i} {a : Morita.Cohomology (space X Y)} (ha : Morita.Homogeneous i a)
    (j : Degree) (x : Morita.Cohomology X) (hx : Morita.Homogeneous j x) :
    Morita.Homogeneous (i+j) (action a x) := (ev X Y).H.deg ha hx

lemma inv_action {i} {a : Morita.Cohomology (space X Y)} (ha : Morita.Homogeneous i a)
    (h : Function.Bijective (action a)) :
    ∃ b : Morita.Cohomology (space Y X), Morita.Homogeneous (-i) b ∧
      (∀ y, action a (action b y) = y) ∧ ∀ x, action b (action a x) = x := by
  let e := LinearEquiv.ofBijective (action a) h
  obtain ⟨b, hb, he⟩ := action_lift (-i) e.symm.toLinearMap (fun j y hy =>
    reflect_gr _ (action a) (action_deg ha) h.1
      (by change Morita.Homogeneous j (e (e.symm y)); simpa))
  exact ⟨b, hb, fun y => by rw [he]; exact e.apply_symm_apply _,
    fun x => by rw [he]; exact e.symm_apply_apply _⟩

variable {I : Type} {L : I → Cochain}

abbrev dg (L : I → Cochain) : DGCat := complexes I L

lemma invertible_iff (s : HomogeneousClass (dg L)) :
    s.Invertible ↔ Function.Bijective (action s.cls) := by
  constructor
  · rintro ⟨b, r, t⟩
    have r' (y) : action s.cls (action b y) = y :=
      (action_comp b s.cls y).symm.trans
        ((congrArg (fun z => action z y) r).trans (action_id _))
    have t' (x) : action b (action s.cls x) = x :=
      (action_comp s.cls b x).symm.trans
        ((congrArg (fun z => action z x) t).trans (action_id _))
    exact ⟨Function.LeftInverse.injective t', Function.RightInverse.surjective r'⟩
  · intro h
    obtain ⟨b, _, r, t⟩ := inv_action s.gr h
    exact ⟨b,
      action_injective (LinearMap.ext (fun y =>
        (action_comp b s.cls y).trans ((r y).trans (action_id _).symm))),
      action_injective (LinearMap.ext (fun x =>
        (action_comp s.cls b x).trans ((t x).trans (action_id _).symm)))⟩

abbrev taut (L : I → Cochain) : DGModule (dg L) where
  C := L
  act i j := ev (L i) (L j)
  assoc' := by intros; exact (comp_ev ..).symm
  unit := fun _ _ => unit_ev ..

variable {A B : DG.DGCat}

abbrev unpack (f : A ⟶ dg L) := DGModule.restrict f (taut L)

lemma action_unpack (f : A ⟶ dg L) (a b) (r : Morita.Cohomology (A.homComplex a b)) (x) :
    action (mapH (f.map a b) r) x = ((unpack f).act a b).H.e r x := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj r
  obtain ⟨_, _, rfl⟩ := ((unpack f).C a).surj x
  rfl

abbrev classify (M : DGModule A) : A ⟶ dg M.C where
  obj := id
  map a b := DGCat.HomComplex.curry (M.act a b)
  map_comp := by
    intro a b c y x
    apply ev_ext'
    intro z
    simpa only [dg, complexes, id, comp_ev, ev_curry] using (M.assoc' y x z).symm
  map_unit := by
    intro a
    apply ev_ext'
    intro z
    erw [ev_curry (M.act a a), show (M.act a a).e (A.unit a) z = z from M.unit _ _]
    exact (unit_ev _ _).symm

lemma unpack_classify (M : DGModule A) : unpack (classify M) = M := by
  obtain ⟨⟨C, act, e⟩, u⟩ := M
  unfold unpack DGModule.restrict
  congr 2

  funext a b
  have ex : ∀ {X Y Z : Cochain} (p q : Pairing X Y Z), p.e = q.e → p = q := by
    rintro _ _ _ ⟨⟩ ⟨⟩ h; cases h; rfl
  apply ex
  apply LinearMap.ext
  exact ev_curry (act a b)

end ComplexFamily

end

end OAI.CategoryTheory.DG
