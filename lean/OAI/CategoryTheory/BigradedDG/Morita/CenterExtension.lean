import OAI.CategoryTheory.DG.BasedEndomorphism
import OAI.CategoryTheory.GradedTensor.UnitAndAssociator

/-!
Extension of a central endomorphism along a fully faithful quasi-functor whose image generates by
retracts.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Cochain.coh Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose
variable {S T U V : Morita.BundledCategory}

/-- Every object retracts from the image. -/
def CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.RetractDense (i : S ⥤ₕ T) :
    Prop :=
  ∀ y, ∃ x, Nonempty (T.Retract y (i.obj x))

def CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.IntertwinesCenters (i : S ⥤ₕ T)
    (z : S.Center) (w : T.Center) :
    Prop :=
  ∀ x, w.cls (i.obj x) = i.mapCohomology (z.cls x)

variable {i : S ⥤ₕ T} {j : T ⥤ₕ U}
variable {z : S.Center} {w : T.Center} {v : U.Center}

namespace CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.IntertwinesCenters

lemma one (i : S ⥤ₕ T) : i.IntertwinesCenters 1 1 := fun _ => (i.h_one _).symm

lemma mul {a b} (h : i.IntertwinesCenters z w) (k : i.IntertwinesCenters a b) :
    i.IntertwinesCenters (z*a) (w*b) := by
  intro x
  change w.cls _ ⋄ b.cls _ = _
  rw [h, k, ← i.h_mul]; rfl

lemma cohomologyNatIso (h : i.IntertwinesCenters z w) {i' : S ⥤ₕ T} (p : CohomologyNatIso i i') :
    i'.IntertwinesCenters z w := by
  intro x
  have e := p.conjugateMaps (z.cls x)
  rw [← h] at e
  exact e.symm.eq.symm

lemma trans (h : i.IntertwinesCenters z w) (k : j.IntertwinesCenters w v) :
    (j.after i).IntertwinesCenters z v := by
  intro x
  change v.cls (j.obj (i.obj x)) = _
  rw [after_h, k, h]

lemma cancel_post (t : j.IntertwinesCenters w v) (h : (j.after i).IntertwinesCenters z v)
    (f : j.underlying.FullyFaithful) :
    i.IntertwinesCenters z w := by
  intro x
  apply (f (i.obj x) _).1
  change j.mapCohomology _ = _
  rw [← t]
  exact (h x).trans (j.after_h ..)

lemma at_retract {x y} (r : S.Retract x y)
    (h : w.cls (i.obj y) = i.mapCohomology (z.cls y)) :
    w.cls (i.obj x) = i.mapCohomology (z.cls x) := by
  calc
    _ = i.mapCohomology r.out ⋄ w.cls (i.obj y) ⋄ i.mapCohomology r.inl := by
      rw [w.nat, ← cohomComp_assoc, ← i.h_mul, r.id, i.h_one, id_cohomComp]
    _ = _ := by rw [h,← i.h_mul,← i.h_mul,z.nat,← cohomComp_assoc,r.id,id_cohomComp]

lemma cancel_pre (t : i.IntertwinesCenters z w) (h : (j.after i).IntertwinesCenters z v)
    (d : i.RetractDense) :
    j.IntertwinesCenters w v := by
  intro y
  obtain ⟨x, ⟨r⟩⟩ := d y
  apply at_retract r
  rw [t]
  exact (h x).trans (j.after_h ..)

variable {k : U ⥤ₕ V} {q : V.Center}

lemma tensor (h : i.IntertwinesCenters z w) (d : k.IntertwinesCenters v q) :
    (i.tensor k).IntertwinesCenters (z.tensorHom v) (w.tensorHom q) := by
  rintro ⟨x, y⟩
  change crossProduct (w.cls (i.obj x)) (q.cls (k.obj y)) = (i.tensor k).mapCohomology₂ (z.cls x)
    (v.cls y)
  rw [tensor_mapCohomology₂, h, d]

lemma square_pull {m : S ⥤ₕ U} {n : T ⥤ₕ V}
    (p : CohomologyNatIso (k.after m) (n.after i))
    (h : i.IntertwinesCenters z w) (d : k.IntertwinesCenters v q)
    (ff : k.underlying.FullyFaithful)
    (u : n.IntertwinesCenters w q) :
    m.IntertwinesCenters z v :=
  d.cancel_post ((h.trans u).cohomologyNatIso p.symm) ff

lemma square_push {m : S ⥤ₕ U} {n : T ⥤ₕ V}
    (p : CohomologyNatIso (k.after m) (n.after i))
    (h : i.IntertwinesCenters z w) (d : k.IntertwinesCenters v q)
    (r : i.RetractDense)
    (u : m.IntertwinesCenters z v) :
    n.IntertwinesCenters w q :=
  h.cancel_pre ((u.trans d).cohomologyNatIso p) r

lemma pull_unique {z'} (h : i.IntertwinesCenters z w) (u : i.IntertwinesCenters z' w)
    (ff : i.underlying.FullyFaithful) : z = z' :=
  Center.unique fun x => (ff x x).1 ((h x).symm.trans (u x))

lemma push_unique {w'} (h : i.IntertwinesCenters z w) (u : i.IntertwinesCenters z w')
    (r : i.RetractDense) : w = w' := by
  apply Center.unique
  intro y
  obtain ⟨x, ⟨l⟩⟩ := r y
  rw [← T.identity_h (w'.cls y)]
  apply at_retract (i := T.identity) l
  exact ((h x).trans (u x).symm).trans (T.identity_h _).symm

lemma vac_isomorphic {x y} (s : S.Isomorphic x y) (h : z.cls x = S.one _) :
    z.cls y = S.one y := by
  have a : IsConjugate (z.cls y) ((1 : S.Center).cls x) := by
    change IsConjugate _ (S.one x)
    rw [← h]
    exact ⟨_, z.square s.some.symm⟩
  exact a.eq

lemma vac_push (h : i.IntertwinesCenters z w) {x y} (s : T.Isomorphic (i.obj x) y)
    (u : z.cls x = S.one _) :
    w.cls y = T.one _ :=
  vac_isomorphic s (by rw [h, u, i.h_one])

lemma vac_pull (h : i.IntertwinesCenters z w) (ff : i.underlying.FullyFaithful) {x y}
    (s : T.Isomorphic (i.obj x) y)
    (u : w.cls y = T.one _) :
    z.cls x = S.one _ := by
  apply (ff x x).1
  exact (h x).symm.trans ((vac_isomorphic s.symm u).trans (i.h_one _).symm)

end CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.IntertwinesCenters

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.RetractDense.tensor {k : U ⥤ₕ V}
    (d : i.RetractDense) (e : k.RetractDense) :
    (i.tensor k).RetractDense := by
  rintro ⟨x, y⟩
  obtain ⟨a, ⟨r⟩⟩ := d x
  obtain ⟨b, ⟨s⟩⟩ := e y
  refine ⟨(a, b), ⟨Morita.crossProduct r.inl s.inl, Morita.crossProduct r.out s.out, ?_, ?_, ?_⟩⟩
  · exact (zero_add (0 : Degree)) ▸ r.deg_inl.crossProduct s.deg_inl
  · exact (zero_add (0 : Degree)) ▸ r.deg_out.crossProduct s.deg_out
  · exact (Morita.CohomologyIso.tensor_mul _ _ _ _ (.inl s.deg_out)).trans (by rw [r.id, s.id]; exact Morita.CohomologyIso.tensor_one ..)

section FF

variable (i)

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.exists_centerLift
    (f : i.underlying.FullyFaithful) (w : T.Center) :
    ∃ z, i.IntertwinesCenters z w := by
  let u (x) : Morita.DegreeZeroEnd S.underlying x :=
    ⟨_, (i.underlying.mapCohomology.inv (f x x)).map_degree (w.gr (i.obj x))⟩
  have eq (x) : i.mapCohomology (u x).cls = w.cls (i.obj x) :=
    i.underlying.mapCohomology.apply_inv (f x x) _
  exact ⟨Morita.BundledCategory.Center.mk u (by
    intro x y a
    apply (f x y).1
    change i.mapCohomology _ = i.mapCohomology _
    rw [i.h_mul, i.h_mul, eq, eq, w.nat]), fun x => (eq x).symm⟩

def CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.pullCenter
    (f : i.underlying.FullyFaithful) :
    T.Center →* S.Center where
  toFun w := (i.exists_centerLift f w).choose
  map_one' := (i.exists_centerLift f 1).choose_spec.pull_unique (.one i) f
  map_mul' a b := (i.exists_centerLift f _).choose_spec.pull_unique
    ((i.exists_centerLift f a).choose_spec.mul (i.exists_centerLift f b).choose_spec) f

lemma CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.pull_intertwinesCenters
    (f : i.underlying.FullyFaithful) (w) :
    i.IntertwinesCenters (i.pullCenter f w) w :=
  (i.exists_centerLift f w).choose_spec

end FF

/-- Pushing centers is possible. -/
structure CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.ExtendsCenter (i : S ⥤ₕ T) :
    Prop where
  retracts : i.RetractDense
  intertwinesCenters (z : S.Center) : ∃ w, i.IntertwinesCenters z w

namespace CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.ExtendsCenter

def center (d : i.ExtendsCenter) : S.Center →* T.Center where
  toFun z := (d.intertwinesCenters z).choose
  map_one' := (d.intertwinesCenters 1).choose_spec.push_unique (.one i) d.retracts
  map_mul' a b := (d.intertwinesCenters _).choose_spec.push_unique
    ((d.intertwinesCenters a).choose_spec.mul (d.intertwinesCenters b).choose_spec) d.retracts

lemma center_intertwinesCenters (d : i.ExtendsCenter) (z) : i.IntertwinesCenters z (d.center z) :=
  (d.intertwinesCenters z).choose_spec

lemma from_image (d : i.RetractDense) (nat : ∀ (z : S.Center) {x y} (u : T.cohomology (i.obj x)
        (i.obj y)),
    i.mapCohomology (z.cls y) ⋄ u = u ⋄ i.mapCohomology (z.cls x)) :
    i.ExtendsCenter := by
  refine ⟨d, fun z => ?_⟩
  choose k r using (show ∀ y, ∃ x, Nonempty (T.Retract y (i.obj x)) from d)
  let s y := (r y).some
  let w y : DegreeZeroEnd T.underlying y :=
    ⟨(s y).out ⋄ i.mapCohomology (z.cls (k y)) ⋄ (s y).inl,
      by simpa using! (s y).deg_out.mul ((i.underlying.mapCohomology.map_degree (z.gr _)).mul (s y).deg_inl)⟩
  have aux {x y} (a : T.cohomology (i.obj x) y) :
      (w y).cls ⋄ a = a ⋄ i.mapCohomology (z.cls x) := by
    change ((s y).out ⋄ i.mapCohomology _ ⋄ _) ⋄ _ = _
    rw [cohomComp_assoc, cohomComp_assoc (i.mapCohomology _), nat, ← cohomComp_assoc,
        ← cohomComp_assoc, (s y).id, id_cohomComp]
  have ew : T.IsCentral w := by
    intro x y a
    calc
      _ = (w y).cls ⋄ (a ⋄ (s x).out) ⋄ (s x).inl := by rw [cohomComp_assoc a,(s x).id,cohomComp_id]
      _ = _ := by rw [← cohomComp_assoc,aux,cohomComp_assoc,cohomComp_assoc]
  exact ⟨Center.mk w ew, fun x => by
    have t := aux (T.one (i.obj x))
    rw [cohomComp_id, id_cohomComp] at t; exact t⟩

end CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.ExtendsCenter

end

end OAI
