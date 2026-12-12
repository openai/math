import OAI.CategoryTheory.BigradedDG.Morita.DistinguishedTriangles
import OAI.CategoryTheory.DGCat.Collage
import OAI.CategoryTheory.DGCat.PerfectHullFunctor

/-!
The perfect hull carries distinguished triangles. Graded exactness and full faithfulness allow
transfer of triangles and splittings along the embedding.
-/

/-! ## Triangles, intrinsic version -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] perf inject

variable (S : BundledCategory) {x y z x' y' z' : S}

abbrev embed : S ⥤ₕ S.perf := S.inject.toQuasiFunctor

def PerfectTriangle (f : S.cohomology x y) (g : S.cohomology y z) (h : S.cohomology z x) : Prop :=
  S.perf.Distinguished ((toQuasiFunctor S.inject).mapCohomology f)
    ((toQuasiFunctor S.inject).mapCohomology g) ((toQuasiFunctor S.inject).mapCohomology h)

variable {S} {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}
variable {f' : S.cohomology x' y'} {g' : S.cohomology y' z'} {h' : S.cohomology z' x'}

lemma perfectTriangle_iff [S.HasConesAndShifts] : S.PerfectTriangle f g h ↔ S.Distinguished f g h :=
  Distinguished.strictFunctor_iff S.inject S.inject_fullyFaithful

namespace PerfectTriangle

lemma gr₁ (w : S.PerfectTriangle f g h) : Homogeneous 0 f :=
  (toQuasiFunctor S.inject).mapCohomology.reflects_degree (S.inject_fullyFaithful ..).1
    (Distinguished.gr₁ w)

lemma gr₂ (w : S.PerfectTriangle f g h) : Homogeneous 0 g :=

  (toQuasiFunctor S.inject).mapCohomology.reflects_degree (S.inject_fullyFaithful ..).1 (Distinguished.gr₂ w)

lemma gr₃ (w : S.PerfectTriangle f g h) : Homogeneous step h :=
  (toQuasiFunctor S.inject).mapCohomology.reflects_degree (S.inject_fullyFaithful ..).1
    (Distinguished.gr₃ w)

private lemma sq {a : S.cohomology x x'} {b : S.cohomology y y'} :
    (toQuasiFunctor S.inject).mapCohomology b ⋄ (toQuasiFunctor S.inject).mapCohomology f =
      (toQuasiFunctor S.inject).mapCohomology f' ⋄ (toQuasiFunctor S.inject).mapCohomology a ↔
      b ⋄ f = f' ⋄ a := by
  rw [←QuasiFunctor.mapCohomology_mul, ←QuasiFunctor.mapCohomology_mul]
  exact (S.inject_fullyFaithful ..).1.eq_iff

lemma iso (w : S.PerfectTriangle f g h)
    (a : S.Iso x x') (b : S.Iso y y') (c : S.Iso z z')
    (hf : b.val ⋄ f = f' ⋄ a.val)
    (hg : c.val ⋄ g = g' ⋄ b.val)
    (hh : a.val ⋄ h = h' ⋄ c.val) :
    S.PerfectTriangle f' g' h' :=
  Distinguished.iso w (a.map (toQuasiFunctor S.inject)) (b.map (toQuasiFunctor S.inject))
    (c.map (toQuasiFunctor S.inject))
    (PerfectTriangle.sq.mpr hf) (PerfectTriangle.sq.mpr hg) (PerfectTriangle.sq.mpr hh)

lemma conjugate (w : S.PerfectTriangle f g h)
    (a : S.Iso x x') (b : S.Iso y y') (c : S.Iso z z') :
    S.PerfectTriangle (b.val ⋄ f ⋄ a.inv) (c.val ⋄ g ⋄ b.inv) (a.val ⋄ h ⋄ c.inv) :=
  w.iso a b c
    (by rw [cohomComp_assoc _ _ a.val, cohomComp_assoc f, a.inverse_laws.2, cohomComp_id])
    (by rw [cohomComp_assoc _ _ b.val, cohomComp_assoc g, b.inverse_laws.2, cohomComp_id])
    (by rw [cohomComp_assoc _ _ c.val, cohomComp_assoc h, c.inverse_laws.2, cohomComp_id])

lemma last (w : S.PerfectTriangle f g h) (c : S.Iso z z') :
    S.PerfectTriangle f (c.val ⋄ g) (h ⋄ c.inv) :=
  w.iso (CohomologyIso.refl ..) (CohomologyIso.refl ..) c
    ((id_cohomComp _).trans (cohomComp_id _).symm)
    (cohomComp_id _).symm
    ((id_cohomComp _).trans (by rw [cohomComp_assoc, c.inverse_laws.2, cohomComp_id]))

lemma completeIso (w : S.PerfectTriangle f g h) (w' : S.PerfectTriangle f' g' h')
    (a : S.Iso x x') (b : S.Iso y y')
    (comm : b.val ⋄ f = f' ⋄ a.val) :
    ∃ c : S.Iso z z', c.val ⋄ g = g' ⋄ b.val ∧ a.val ⋄ h = h' ⋄ c.val := by
  obtain ⟨c, hg, hh⟩ :=
    Distinguished.completeIso w w' (a.map (toQuasiFunctor S.inject))
      (b.map (toQuasiFunctor S.inject))
    (PerfectTriangle.sq.mpr comm)
  have e : (toQuasiFunctor S.inject).mapCohomology (c.lift S.inject_fullyFaithful).val = c.val :=
    (toQuasiFunctor S.inject).mapCohomology.apply_inv (S.inject_fullyFaithful ..) c.val
  refine ⟨c.lift S.inject_fullyFaithful, PerfectTriangle.sq.mp ?_, PerfectTriangle.sq.mp ?_⟩
  · rw [e]; exact hg
  · rw [e]; exact hh

lemma completeMorphism (w : S.PerfectTriangle f g h) (w' : S.PerfectTriangle f' g' h')
    (a : S.cohomology x x') (b : S.cohomology y y') (ha : Homogeneous 0 a) (hb : Homogeneous 0 b)
    (comm : b ⋄ f = f' ⋄ a) :
    ∃ c : S.cohomology z z', Homogeneous 0 c ∧ c ⋄ g = g' ⋄ b ∧ a ⋄ h = h' ⋄ c := by

  obtain ⟨c, hc, hg, hh⟩ :=
    Distinguished.completeMorphism w w' _ _ ((toQuasiFunctor S.inject).mapCohomology.map_degree ha)
    ((toQuasiFunctor S.inject).mapCohomology.map_degree hb) (PerfectTriangle.sq.mpr comm)
  refine ⟨_, ((toQuasiFunctor S.inject).mapCohomology.inv (S.inject_fullyFaithful ..)).map_degree
      hc, PerfectTriangle.sq.mp ?_, PerfectTriangle.sq.mp ?_⟩
  · rw [CohomologyMap.apply_inv]; exact hg
  · rw [CohomologyMap.apply_inv]; exact hh

lemma unique {g' : S.cohomology y z'} {h' : S.cohomology z' x}
    (w : S.PerfectTriangle f g h) (w' : S.PerfectTriangle f g' h') :
    ∃ c : S.Iso z z', c.val ⋄ g = g' ∧ h = h' ⋄ c.val := by
  obtain ⟨c, u, v⟩ := w.completeIso w' (CohomologyIso.refl ..) (CohomologyIso.refl ..)
    ((id_cohomComp _).trans (cohomComp_id _).symm)
  exact ⟨c, u.trans (cohomComp_id _), (id_cohomComp _).symm.trans v⟩

private lemma rotateAux {T : BundledCategory} [T.HasConesAndShifts]
    {j : S → T} (A : Morita.QuasiFunctor S.underlying T.underlying j)
      (p : S.ShiftedIso x x' (-step))
    (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) (hh : Homogeneous step h) :
    T.Distinguished (A.mapCohomology f) (A.mapCohomology g) (A.mapCohomology h) ↔
      T.Distinguished (A.mapCohomology g) (A.mapCohomology (p.val ⋄ h))
        (A.mapCohomology (-(f ⋄ p.inv))) := by
  rw [map_neg, QuasiFunctor.mapCohomology_mul, QuasiFunctor.mapCohomology_mul]
  exact Distinguished.rotateIff (p.map ⟨j, A⟩)
    (A.mapCohomology.map_degree hf) (A.mapCohomology.map_degree hg) (A.mapCohomology.map_degree hh)

lemma rotateIff (p : S.ShiftedIso x x' (-step))
    (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) (hh : Homogeneous step h) :
    S.PerfectTriangle f g h ↔ S.PerfectTriangle g (p.val ⋄ h) (-(f ⋄ p.inv)) := by
  exact rotateAux (toQuasiFunctor S.inject) p hf hg hh

lemma rotate (w : S.PerfectTriangle f g h) (p : S.ShiftedIso x x' (-step)) :
    S.PerfectTriangle g (p.val ⋄ h) (-(f ⋄ p.inv)) :=
  (rotateIff p w.gr₁ w.gr₂ w.gr₃).mp w

end PerfectTriangle

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! Strict functoriality of triangle predicate. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S T U : BundledCategory} {x y z : S} {f : S.cohomology x y} {g : S.cohomology y z}
  {h : S.cohomology z x}

lemma perfMap_fullyFaithful (F : S ⥤₀ T) (ff : (toQuasiFunctor F).FullyFaithful) :
    (toQuasiFunctor (perfMap F)).FullyFaithful :=
  (toQuasiFunctor_fullyFaithful_iff _).mpr (DGCat.TwistedComplex.CountableHull.quasi_perfectHullMap
      F ((toQuasiFunctor_fullyFaithful_iff F).mp ff))

attribute [local irreducible] perf inject perfMap

private lemma strictFunctorComp (F : S ⥤₀ T) (G : T ⥤₀ U) (f : S.cohomology x y) :
    (toQuasiFunctor G).mapCohomology ((toQuasiFunctor F).mapCohomology f) =
      (toQuasiFunctor (G.comp F)).mapCohomology f := by
  rw [toQuasiFunctor_cohomology, toQuasiFunctor_cohomology, toQuasiFunctor_cohomology]
  obtain ⟨f, cf, rfl⟩ := (S.homComplex ..).surj f
  rfl

private lemma compDistinguished [U.HasConesAndShifts] (F : S ⥤₀ T) (G : T ⥤₀ U) :
    U.Distinguished ((toQuasiFunctor G).mapCohomology ((toQuasiFunctor F).mapCohomology f))
      ((toQuasiFunctor G).mapCohomology ((toQuasiFunctor F).mapCohomology g))
      ((toQuasiFunctor G).mapCohomology ((toQuasiFunctor F).mapCohomology h)) ↔
      U.Distinguished ((toQuasiFunctor (G.comp F)).mapCohomology f)
        ((toQuasiFunctor (G.comp F)).mapCohomology g)
        ((toQuasiFunctor (G.comp F)).mapCohomology h) := by
  rw [strictFunctorComp, strictFunctorComp, strictFunctorComp]
  rfl

private lemma map_triangle_iff (F : S ⥤₀ T) :
    T.PerfectTriangle ((toQuasiFunctor F).mapCohomology f) ((toQuasiFunctor F).mapCohomology g)
      ((toQuasiFunctor F).mapCohomology h) ↔
      T.perf.Distinguished ((toQuasiFunctor (perfMap F)).mapCohomology
          ((toQuasiFunctor S.inject).mapCohomology f))
        ((toQuasiFunctor (perfMap F)).mapCohomology ((toQuasiFunctor S.inject).mapCohomology g))
        ((toQuasiFunctor (perfMap F)).mapCohomology ((toQuasiFunctor S.inject).mapCohomology
              h)) := by
  refine (compDistinguished F T.inject).trans (Iff.trans ?_ (compDistinguished S.inject
        (perfMap F)).symm)
  exact Iff.of_eq (congrArg
    (fun G : S ⥤₀ T.perf => T.perf.Distinguished ((toQuasiFunctor G).mapCohomology f)
      ((toQuasiFunctor G).mapCohomology g) ((toQuasiFunctor G).mapCohomology h))
    (inject_natural F))

lemma PerfectTriangle.strictFunctor (F : S ⥤₀ T) (w : S.PerfectTriangle f g h) :
    T.PerfectTriangle ((toQuasiFunctor F).mapCohomology f) ((toQuasiFunctor F).mapCohomology g)
      ((toQuasiFunctor F).mapCohomology h) :=
  (map_triangle_iff F).mpr (Distinguished.strictFunctor (perfMap F) w)

lemma PerfectTriangle.strictFunctor_iff (F : S ⥤₀ T) (ff : (toQuasiFunctor F).FullyFaithful) :
    T.PerfectTriangle ((toQuasiFunctor F).mapCohomology f) ((toQuasiFunctor F).mapCohomology g)
      ((toQuasiFunctor F).mapCohomology h) ↔
      S.PerfectTriangle f g h :=
  (map_triangle_iff F).trans (Distinguished.strictFunctor_iff (perfMap F)
      (perfMap_fullyFaithful F ff))

lemma perfectTriangleConeDiagram {f : S.homComplex x y} {g : S.homComplex y z}
    {h : S.homComplex z x}
    (b : DGCat.GradedTriangles.ConeData (R := S.dgCategory) f g h) :
    S.PerfectTriangle ((S.homComplex ..).cl f b.first_closed)
      ((S.homComplex ..).cl g b.second_closed) ((S.homComplex ..).cl h b.third_closed) := by
  change S.perf.Distinguished ((toQuasiFunctor S.inject).mapCohomology _)
    ((toQuasiFunctor S.inject).mapCohomology _) ((toQuasiFunctor S.inject).mapCohomology _)
  rw [toQuasiFunctor_cohomology, toQuasiFunctor_cohomology, toQuasiFunctor_cohomology]
  exact distinguishedConeDiagram (DGCat.GradedTriangles.mapConeData S.inject b)

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! ## Triangle exactness on any bimodule -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {X Y Z : Cochain}

structure GradedExact (r : Degree) (f : Cohomology X → Cohomology Y)
    (g : Cohomology Y → Cohomology Z) :
    Prop where
  linear : ∃ m : Cohomology X →ₗ[ℂ] Cohomology Y, f = m
  degree : ∀ {d x}, Homogeneous d x → Homogeneous (d+r) (f x)
  exact : ∀ y, g y = 0 ↔ ∃ x, f x = y

structure GradedExactTriangle (r s t : Degree) (f : Cohomology X → Cohomology Y)
    (g : Cohomology Y → Cohomology Z)
    (h : Cohomology Z → Cohomology X) : Prop where
  fg : GradedExact r f g
  gh : GradedExact s g h
  hf : GradedExact t h f

section
variable {r s t : Degree} {f : Cohomology X → Cohomology Y} {g : Cohomology Y → Cohomology Z}
  {h : Cohomology Z → Cohomology X}

lemma GradedExact.lift (e : GradedExact r f g) {y} (k : g y = 0) : ∃ x, f x = y :=
  (e.exact y).mp k

lemma GradedExact.comp (e : GradedExact r f g) (x) : g (f x) = 0 :=
  (e.exact _).mpr ⟨x, rfl⟩

lemma Homogeneous.exists_lift {d} (f : Cohomology X →ₗ[ℂ] Cohomology Y)
    (gr : ∀ {d x}, Homogeneous d x → Homogeneous (d+r) (f x))
    {y} (dy : Homogeneous (d+r) y) (ey : ∃ x, f x = y) :
    ∃ x, Homogeneous d x ∧ f x = y := by
  obtain ⟨x, rfl⟩ := ey
  exact ⟨_, X.coh.cx.mem_component.mpr (X.coh.cx.proj_idempotent ..),
    (X.coh.cx.map_proj_of_shift Y.coh.cx.toGrading f r (fun _ _ => gr) d x).trans
      (Y.coh.cx.mem_component.mp dy)⟩

lemma GradedExact.graded (e : GradedExact r f g) {d y} (dy : Homogeneous (d+r) y) (k : g y = 0) :
    ∃ x, Homogeneous d x ∧ f x = y := by
  obtain ⟨m, rfl⟩ := e.linear
  exact dy.exists_lift m e.degree (e.lift k)

lemma GradedExact.graded_zero (e : GradedExact 0 f g) {d y} (dy : Homogeneous d y) (k : g y = 0) :
    ∃ x, Homogeneous d x ∧ f x = y :=
  e.graded (by rwa [add_zero]) k

lemma GradedExact.subsingleton (e : GradedExact r f g)
    (x : Subsingleton (Cohomology X)) (z : Subsingleton (Cohomology Z)) :
      Subsingleton (Cohomology Y) := by
  have key y : ∃ v, f v = y := e.lift (z.elim ..)
  refine ⟨fun y y' => ?_⟩
  obtain ⟨v, rfl⟩ := key y
  obtain ⟨v', rfl⟩ := key y'
  exact congrArg f (Subsingleton.elim ..)

lemma GradedExactTriangle.rotate (e : GradedExactTriangle r s t f g h) :
    GradedExactTriangle s t r g h f :=
  ⟨e.gh, e.hf, e.fg⟩

lemma GradedExactTriangle.bijective_iff (e : GradedExactTriangle r s t f g h) :
    Bijective f ↔ Subsingleton (Cohomology Z) := by
  obtain ⟨f, rfl⟩ := e.fg.linear
  obtain ⟨h, rfl⟩ := e.hf.linear
  constructor
  · intro b
    have nil (z : Cohomology Z) : z = 0 := by
      obtain ⟨y, rfl⟩ := e.gh.lift (b.injective ((e.hf.comp z).trans (map_zero f).symm))
      obtain ⟨x, rfl⟩ := b.surjective y
      exact e.fg.comp x
    exact ⟨fun z z' => (nil z).trans (nil z').symm⟩
  · intro n
    refine ⟨?_, fun y => e.fg.lift (Subsingleton.elim ..)⟩
    apply (injective_iff_map_eq_zero f).mpr
    intro x k
    obtain ⟨z, rfl⟩ := e.hf.lift k
    exact (congrArg h (Subsingleton.elim z 0)).trans (map_zero _)

structure CyclicExact (f : Cohomology X → Cohomology Y) (g : Cohomology Y → Cohomology Z)
    (h : Cohomology Z → Cohomology X) :
    Prop where
  fg : ∀ y, g y = 0 ↔ ∃ x, f x = y
  gh : ∀ z, h z = 0 ↔ ∃ y, g y = z
  hf : ∀ x, f x = 0 ↔ ∃ z, h z = x

variable {X' Y' Z' : Cochain} {f' : Cohomology X' → Cohomology Y'}
  {g' : Cohomology Y' → Cohomology Z'} {h' : Cohomology Z' → Cohomology X'}

private lemma pullback_exact (a : Cohomology X →ₗ[ℂ] Cohomology X')
    (b : Cohomology Y →ₗ[ℂ] Cohomology Y') (c : Cohomology Z →ₗ[ℂ] Cohomology Z')
    (ia : Bijective a) (ib : Bijective b) (ic : Bijective c)
    (F : ∀ x, b (f x) = f' (a x))
    (G : ∀ x, c (g x) = g' (b x))
    (e : ∀ y, g' y = 0 ↔ ∃ x, f' x = y)
    (y) : g y = 0 ↔ ∃ x, f x = y := by
  rw [← ic.injective.eq_iff, G, map_zero, e]
  rw [ia.surjective.exists]
  exact exists_congr (fun x => by rw [← F, ib.injective.eq_iff])

lemma CyclicExact.pull (e : CyclicExact f' g' h')
    (a : Cohomology X →ₗ[ℂ] Cohomology X') (b : Cohomology Y →ₗ[ℂ] Cohomology Y')
      (c : Cohomology Z →ₗ[ℂ] Cohomology Z')
    (ia : Bijective a) (ib : Bijective b) (ic : Bijective c)
    (F : ∀ x, b (f x) = f' (a x))
    (G : ∀ x, c (g x) = g' (b x))
    (H' : ∀ x, a (h x) = h' (c x)) :
    CyclicExact f g h :=
  ⟨pullback_exact a b c ia ib ic F G e.fg, pullback_exact b c a ib ic ia G H' e.gh,
    pullback_exact c a b ic ia ib H' F e.hf⟩

end

namespace BundledCategory

open DGCat

attribute [local irreducible] perf inject

variable {S : BundledCategory} {x y z : S} {f : S.cohomology x y} {g : S.cohomology y z}
  {h : S.cohomology z x}

def ShiftedIso.pt {d} (p : S.ShiftedIso x y d) :
    GradedTriangles.GradedIso (R := S.dgCategory) d x y where
  hom := p.val
  inv := p.inv
  hom_degree := (Bigraded.hasDegree_iff_mem ..).mpr p.gr
  inv_degree := (Bigraded.hasDegree_iff_mem ..).mpr p.grInv
  inv_hom := p.cancel.1
  hom_inv := p.cancel.2

def ShiftedIso.ofPt {d} (p : GradedTriangles.GradedIso (R := S.dgCategory) d x y) :
    S.ShiftedIso x y d where
  val := p.hom
  inv := p.inv
  gr := (Bigraded.hasDegree_iff_mem ..).mp p.hom_degree
  grInv := (Bigraded.hasDegree_iff_mem ..).mp p.inv_degree
  cancel := ⟨p.inv_hom, p.hom_inv⟩

abbrev coneTriangle (f : S.cohomology x y) (g : S.cohomology y z) (h : S.cohomology z x) :=
  GradedTriangles.Distinguished (R := S.dgCategory) (X := x) (Y := y) (Z := z) 0 0 step f g h

private lemma coneTriangleLast {z' : S} {g' : S.cohomology y z'} {h' : S.cohomology z' x}
    (k : coneTriangle f g h) (c : S.Iso z z') (G : c.val ⋄ g = g') (H : h = h' ⋄ c.val) :
    coneTriangle f g' h' := by
  have u := k.transport (GradedTriangles.reflIso x) (GradedTriangles.reflIso y) c.change.pt
  change GradedTriangles.Distinguished (R := S.dgCategory) (0+0-0) (0+0-0) (0+step-0)
    (S.underlying.one y ⋄ f ⋄ S.underlying.one x) (c.val ⋄ g ⋄ S.underlying.one y) (S.underlying.one x ⋄ h ⋄ c.inv) at u
  rw [cohomComp_id, id_cohomComp, cohomComp_id, G, id_cohomComp, H, cohomComp_assoc,
      c.inverse_laws.1, cohomComp_id,
    sub_zero, zero_add, sub_zero, zero_add] at u
  exact u

lemma PerfectTriangle.coneTriangle [S.HasConesAndShifts] (t : S.PerfectTriangle f g h) :
    coneTriangle f g h := by
  obtain ⟨a, ga, ca, rfl⟩ := (S.homComplex ..).surj_G t.gr₁
  obtain ⟨z', b, d, ⟨u⟩⟩ := S.exists_coneDiagram x y a ga ca
  obtain ⟨c, G, H⟩ := (perfectTriangleConeDiagram u).unique t
  exact coneTriangleLast (GradedTriangles.Distinguished.cone _ _ _ u) c G H

private lemma postcompose_cyclicExact (w : S) (k : coneTriangle f g h) :
    CyclicExact (X := S.homComplex w x) (S.underlying.mul f) (S.underlying.mul g)
      (S.underlying.mul h) := by
  have q := k.exact_post (W := w)
  exact ⟨q.exact₁₂, q.exact₂₃, q.exact₃₁⟩

private lemma precompose_cyclicExact (w : S) (k : coneTriangle f g h) :
    CyclicExact (X := S.homComplex y w) (· ⋄ f) (· ⋄ h) (· ⋄ g) := by
  have q := k.exact_pre (W := w)
  exact ⟨q.exact₁₂, q.exact₂₃, q.exact₃₁⟩

lemma PerfectTriangle.post (t : S.PerfectTriangle f g h) (w : S) :
    GradedExactTriangle (X := S.homComplex w x) 0 0 step (S.underlying.mul f) (S.underlying.mul g)
      (S.underlying.mul h) := by
  let F := toQuasiFunctor S.inject
  have q :
      CyclicExact (X := S.homComplex w x) (S.underlying.mul f) (S.underlying.mul g)
        (S.underlying.mul h) :=
    (postcompose_cyclicExact (S.inject.obj w) (t.strictFunctor S.inject).coneTriangle).pull
      F.mapCohomology.toLinearMap F.mapCohomology.toLinearMap F.mapCohomology.toLinearMap
      (S.inject_fullyFaithful ..) (S.inject_fullyFaithful ..) (S.inject_fullyFaithful ..)
      (F.mapCohomology_mul f) (F.mapCohomology_mul g) (F.mapCohomology_mul h)
  exact {
    fg := ⟨⟨_, rfl⟩, fun {d _} e => add_comm 0 d ▸ t.gr₁.mul e, q.fg⟩
    gh := ⟨⟨_, rfl⟩, fun {d _} e => add_comm 0 d ▸ t.gr₂.mul e, q.gh⟩
    hf := ⟨⟨_, rfl⟩, fun {d _} e => add_comm step d ▸ t.gr₃.mul e, q.hf⟩
  }

lemma PerfectTriangle.pre (t : S.PerfectTriangle f g h) (w : S) :
    GradedExactTriangle (X := S.homComplex y w) 0 step 0 (· ⋄ f) (· ⋄ h) (· ⋄ g) := by
  let F := toQuasiFunctor S.inject
  have q : CyclicExact (X := S.homComplex y w) (· ⋄ f) (· ⋄ h) (· ⋄ g) :=
    (precompose_cyclicExact (S.inject.obj w) (t.strictFunctor S.inject).coneTriangle).pull
      F.mapCohomology.toLinearMap F.mapCohomology.toLinearMap F.mapCohomology.toLinearMap
      (S.inject_fullyFaithful ..) (S.inject_fullyFaithful ..) (S.inject_fullyFaithful ..)
      (F.mapCohomology_mul · f) (F.mapCohomology_mul · h) (F.mapCohomology_mul · g)
  exact {
    fg := ⟨⟨S.underlying.mul.flip f, funext (fun x => (S.underlying.mul.flip_apply ..).symm)⟩, fun e => e.mul t.gr₁, q.fg⟩
    gh := ⟨⟨S.underlying.mul.flip h, funext (fun x => (S.underlying.mul.flip_apply ..).symm)⟩, fun e => e.mul t.gr₃, q.gh⟩
    hf := ⟨⟨S.underlying.mul.flip g, funext (fun x => (S.underlying.mul.flip_apply ..).symm)⟩, fun e => e.mul t.gr₂, q.hf⟩
  }

variable {I : Type} {B : IndexedCategory I}

lemma PerfectTriangle.left (t : S.PerfectTriangle f g h) (P : Morita.Bimodule S.underlying B)
    (i : I) :
    GradedExactTriangle (X := P.c x i) 0 0 step (P.leftAction f) (P.leftAction g)
      (P.leftAction h) := by
  have u := t.strictFunctor (T := P.collage.bundled) P.sourceInclusion
  have e := u.post (P.targetInclusion.obj i)
  rw [P.sourceInclusion_h, P.sourceInclusion_h, P.sourceInclusion_h] at e
  exact e

lemma PerfectTriangle.right (t : S.PerfectTriangle f g h) (P : Morita.Bimodule B S.underlying)
    (i : I) :
    GradedExactTriangle (X := P.c i y) 0 step 0 (· ◁ f) (· ◁ h) (· ◁ g) := by
  have u := t.strictFunctor (T := P.collage.bundled) P.targetInclusion
  have e := u.pre (P.sourceInclusion.obj i)
  rw [P.targetInclusion_h, P.targetInclusion_h, P.targetInclusion_h] at e
  exact e

lemma PerfectTriangle.gf (t : S.PerfectTriangle f g h) : g ⋄ f = 0 := by
  simpa only [cohomComp_id] using (t.post x).fg.comp (S.underlying.one x)

lemma PerfectTriangle.hg (t : S.PerfectTriangle f g h) : h ⋄ g = 0 := by
  simpa only [cohomComp_id] using (t.post y).gh.comp (S.underlying.one y)

lemma PerfectTriangle.fh (t : S.PerfectTriangle f g h) : f ⋄ h = 0 := by
  simpa only [cohomComp_id] using (t.post z).hf.comp (S.underlying.one z)

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Open data to triangles. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open DGCat DGCat.TwistedComplex DGCat.TwistedComplex.CountableHull
open DGCat.GradedTriangles (chainComp)

variable {S : BundledCategory} {x y z a : S}

def ShiftedIso.ofChainShiftIso {d} (p : ShiftIso S.dgCategory x y d) : S.ShiftedIso x y d :=
  ShiftedIso.ofPt (hull.Cone.cohomologyShiftIso p)

def shiftPerfect (S : BundledCategory) : S.perf → Degree → S.perf := perfectHull.shift

def chainShiftIso (S : BundledCategory) (x : S.perf) (d) :
    ShiftIso S.perf.dgCategory x (S.shiftPerfect x d) d :=
  perfectHull.shiftIso x d

def perfShift (S : BundledCategory) : S.perf.Shift where
  obj d x := S.shiftPerfect x d
  iso d x := ShiftedIso.ofChainShiftIso (S.chainShiftIso x d)

section

private lemma shift_class_eq (J : ShiftIso S.dgCategory a x (-step))
    {f : S.homComplex x y} {g : S.homComplex a y} (dg : g ∈ (S.homComplex a y).G 0)
      (cg : (S.homComplex a y).d g = 0)
    (eq : hull.Cone.shiftSource g J = f) (o : ExtensionData S.dgCategory x y z f) :
    S.PerfectTriangle ((S.homComplex ..).cl o.inr o.d_inr) ((S.homComplex ..).cl o.fst o.d_fst)
      (- ((S.homComplex ..).cl f o.cocycle)) := by
  subst f
  let bag := hull.Cone.coneData dg cg J o
  let p := ShiftedIso.ofChainShiftIso J
  have u : p.val ⋄ (S.homComplex ..).cl _ bag.third_closed = (S.homComplex ..).cl _ o.d_fst := by

    change p.val ⋄ (p.inv ⋄ (S.homComplex ..).cl _ o.d_fst) = _
    rw [← cohomComp_assoc, p.cancel.1, id_cohomComp]
  rw [← u]
  exact (perfectTriangleConeDiagram bag).rotate p

private lemma openChainShiftIso (J : ShiftIso S.dgCategory a x (-step)) {f : S.homComplex x y}
    (o : ExtensionData S.dgCategory x y z f) :
    S.PerfectTriangle ((S.homComplex ..).cl o.inr o.d_inr) ((S.homComplex ..).cl o.fst o.d_fst)
      (- ((S.homComplex ..).cl f o.cocycle)) := by
  refine shift_class_eq J (g := chainComp f J.hom) ?_ ?_ ?_ o
  · rw [← add_neg_cancel (a := step)]
    exact (S.dgCategory.comp ..).deg o.degree J.hom_degree
  · exact (S.dgCategory.comp ..).deriv_closed o.cocycle J.hom_closed
  · rw [hull.Cone.shiftSource, GradedTriangles.chainComp_assoc, show chainComp J.hom J.inv =
        _ from J.inv_hom]
    exact S.dgCategory.id_comp f

attribute [local irreducible] perf inject shiftPerfect chainShiftIso

lemma perfectTriangleOpen {f : S.homComplex x y} (o : ExtensionData S.dgCategory x y z f) :
    S.PerfectTriangle ((S.homComplex ..).cl o.inr o.d_inr) ((S.homComplex ..).cl o.fst o.d_fst)
      (- ((S.homComplex ..).cl f o.cocycle)) := by
  apply (PerfectTriangle.strictFunctor_iff S.inject S.inject_fullyFaithful).mp
  rw [map_neg, toQuasiFunctor_cohomology, toQuasiFunctor_cohomology, toQuasiFunctor_cohomology]
  exact openChainShiftIso (S := S.perf) (perfectHull.reverseShift (S.chainShiftIso _ step))
    (Functoriality.mapExtension S.inject o)

end

lemma unit_nil (h : S.underlying.id x = 0) : S.one x = 0 :=
  ((S.homComplex x x).cl_congr h).trans ((S.homComplex x x).cl_zero (map_zero _))

def Retract.ofSplitting (p : RetractData S.dgCategory (X := x) (Y := y)) : S.Retract x y where
  inl := p.inclusion
  out := p.projection
  deg_inl := (Bigraded.hasDegree_iff_mem ..).mp p.inclusion_degree
  deg_out := (Bigraded.hasDegree_iff_mem ..).mp p.projection_degree
  id := p.retract

lemma perfInduction (S : BundledCategory) (P : S.perf → Prop)
    (atom : ∀ i, P (S.inject.obj i))
    (zero : ∀ x, S.perf.one x = 0 → P x)
    (shift : ∀ x y d, S.perf.ShiftedIso x y d → P x → P y)
    (ext : ∀ x y z (f : S.perf.cohomology x y) (g : S.perf.cohomology y z) h,
      S.perf.PerfectTriangle f g h → P x → P z → P y)
    (retract : ∀ x y, S.perf.Retract x y → P y → P x) :
    ∀ x, P x :=
  perfectHull.induction (A := S.dgCategory) P atom
    (fun x h => zero x (unit_nil h))
    (fun x y d p => shift x y d (ShiftedIso.ofChainShiftIso p))
    (fun x y z _ o a b => ext y z x _ _ _ (perfectTriangleOpen o) b a)
    (fun x y p => retract x y (Retract.ofSplitting p))

lemma perfZero (S : BundledCategory) : ∃ x, S.perf.one x = 0 :=
  ⟨perfectHull.zero S.dgCategory, unit_nil perfectHull.unit_zero⟩

lemma perfPretri (S : BundledCategory) : GradedTriangles.HasTriangles S.perf.dgCategory :=
  perfectHull.pretriangulated S.dgCategory

lemma perfSplit (S : BundledCategory) (x : S.perf) (e : S.perf.cohomology x x)
    (g : Homogeneous 0 e) (i : e ⋄ e = e) :
    ∃ y, ∃ r : S.perf.Retract y x, r.inl ⋄ r.out = e := by
  obtain ⟨y, ⟨p⟩⟩ :=
    perfectHull.splits_idempotent (A := S.dgCategory) x e ((Bigraded.hasDegree_iff_mem ..).mpr g) i
  exact ⟨y, ⟨p.incl, p.proj, (Bigraded.hasDegree_iff_mem ..).mp p.incl_degree_zero,
        (Bigraded.hasDegree_iff_mem ..).mp p.proj_degree_zero, p.proj_incl⟩, p.incl_proj⟩

lemma inject_bij (S : BundledCategory) (x y) : Function.Bijective (S.inject.map x y) :=
  perfectHull.fullyFaithful_inclusion S.dgCategory x y

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
