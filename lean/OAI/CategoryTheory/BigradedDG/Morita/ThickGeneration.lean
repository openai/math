import OAI.CategoryTheory.BigradedDG.Morita.PerfectTriangles

/-!
Generation by shifts, cofibers and retracts. Yoneda detects isomorphisms in the perfect hull and the
essential image of a fully faithful exact functor is thick under suitable closure hypotheses.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] perf inject

/-- Module-test closure. -/
def BuiltFrom (S : BundledCategory) (P : S → Prop) (x : S) : Prop :=
  ∀ M : Morita.RightModule S.underlying, (∀ i, P i → Subsingleton (M.cohomology () i)) →
    Subsingleton (M.cohomology () x)

variable {S : BundledCategory} {x y z : S} {P Q : S → Prop}

lemma generates_iff {I : Type*} {a : I → S} :
    S.Generates a ↔ ∀ x, S.BuiltFrom (Set.range a) x := by
  refine ⟨fun g x M h => g M (fun i => h _ ⟨i, rfl⟩) x,
    fun g M h x => g x M ?_⟩
  rintro _ ⟨i, rfl⟩; exact h i

lemma Generates.builtFrom {I : Type*} {a : I → S} (g : S.Generates a) (x : S) :
    S.BuiltFrom (Set.range a) x := generates_iff.mp g x

namespace BuiltFrom

lemma of (p : P x) : S.BuiltFrom P x := fun _ h => h _ p

lemma bind (p : S.BuiltFrom P x) (f : ∀ x, P x → S.BuiltFrom Q x) : S.BuiltFrom Q x :=
  fun M h => p M (fun x i => f x i M h)

lemma mono (p : S.BuiltFrom P x) (f : ∀ x, P x → Q x) : S.BuiltFrom Q x :=
  p.bind fun _ i => of (f _ i)

lemma zero (e : S.one x = 0) : S.BuiltFrom P x := by
  refine fun M _ => ⟨fun a b => ?_⟩
  unfold one at e
  rw [← rightAction_one a, ← rightAction_one b, e, map_zero, map_zero]

lemma split (i : S.cohomology x y) (p : S.cohomology y x) (e : p ⋄ i = S.underlying.one x)
    (v : S.BuiltFrom P y) : S.BuiltFrom P x := by
  refine fun M h => ⟨fun a b => ?_⟩
  rw [← rightAction_one a, ← rightAction_one b, ← e, ← rightAction_assoc, ← rightAction_assoc,
      (v M h).elim (a ◁ p) (b ◁ p)]

lemma shift {d} (p : S.ShiftedIso x y d) (v : S.BuiltFrom P x) : S.BuiltFrom P y :=
  split _ _ p.cancel.1 v

lemma retract (p : S.Retract x y) (v : S.BuiltFrom P y) : S.BuiltFrom P x :=
  split _ _ p.id v

lemma isomorphic (v : S.BuiltFrom P x) (p : S.Isomorphic x y) : S.BuiltFrom P y :=
  v.shift p.some.change

variable {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}

lemma third (t : S.PerfectTriangle f g h) (a : S.BuiltFrom P x) (b : S.BuiltFrom P y) :
    S.BuiltFrom P z :=
  fun M e => (t.right M ()).gh.subsingleton (a M e) (b M e)

lemma second (t : S.PerfectTriangle f g h) (a : S.BuiltFrom P x) (b : S.BuiltFrom P z) :
    S.BuiltFrom P y :=
  fun M e => (t.right M ()).hf.subsingleton (b M e) (a M e)

lemma first (t : S.PerfectTriangle f g h) (a : S.BuiltFrom P y) (b : S.BuiltFrom P z) :
    S.BuiltFrom P x :=
  fun M e => (t.right M ()).fg.subsingleton (a M e) (b M e)

end BuiltFrom

lemma perfGenerates (S : BundledCategory) : S.perf.Generates S.inject.obj :=
  generates_iff.mpr <| S.perfInduction _
    (fun i => .of ⟨i, rfl⟩)
    (fun _ => BuiltFrom.zero)
    (fun _ _ _ => BuiltFrom.shift)
    (fun _ _ _ _ _ _ => BuiltFrom.second)
    (fun _ _ => BuiltFrom.retract)

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! Testing isomorphisms on generators. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {S T : BundledCategory} {P : S → Prop} {x y z : S}

namespace BundledCategory

variable {I : Type} {A : IndexedCategory I}

lemma BuiltFrom.test {M N : Morita.Bimodule A S.underlying} (e : S.BuiltFrom P x)
    (g : BimoduleMap M N) (i)
    (q : ∀ z, P z → Bijective (g.mapCohomology (i := i) (j := z))) :
    Bijective (g.mapCohomology (i := i) (j := x)) := by
  let Q := g.cone.resL (A.scalar i)

  have criterion (z : S) :
      Subsingleton (Q.cohomology () z) ↔ Bijective (g.mapCohomology (i := i) (j := z)) :=
    ((acyclic_iff_subsingleton _).symm.trans
      (CochainMap.quasiIso_iff_acyclic_cone (g.app i z)).symm).trans (quasi_iff_total _)
  exact (criterion x).mp (e Q (fun z p => (criterion z).mpr (q z p)))

lemma BuiltFrom.testPoint {M : Morita.RightModule S.underlying} (e : S.BuiltFrom P z)
    {t : M.cohomology () x} (g : Homogeneous 0 t)
    (q : ∀ y, P y → Bijective (fun a : S.cohomology y x => t ◁ a)) :
    Bijective (fun a : S.cohomology z x => t ◁ a) := by
  let m : BimoduleMap (S.yoneda x) M :=
    BimoduleMap.fromYoneda g.representative.degree g.representative.closed
  have v : m.evalClass = t := (BimoduleMap.evalClass_fromYoneda ..).trans g.representative.class_eq

  have eq (y : S) : (fun a : S.cohomology y x => t ◁ a) = (m.mapCohomology (i := ()) (j := y)) := by
    rw [← v]
    exact funext (fun k => m.evalClass_app k)
  rw [eq]
  exact e.test m () (fun y p => by rw [← eq]; exact q y p)

abbrev postH (f : S.cohomology x y) (z : S) : S.cohomology z x →ₗ[ℂ] S.cohomology z y :=
  S.underlying.mul f

lemma BuiltFrom.testPost (e : S.BuiltFrom P z) {f : S.cohomology x y} (g : Homogeneous 0 f)
    (q : ∀ w, P w → Bijective (postH f w)) : Bijective (postH f z) :=
  e.testPoint (M := S.yoneda y) g q

def postIso {f : S.cohomology x y} (g : Homogeneous 0 f)
    (hx : Injective (postH f x)) (hy : Bijective (postH f y)) : S.Iso x y :=
  let m := CohomologyMap.atLeft (S.underlying.compPair y x y) g
  let a := m.inv hy (S.underlying.one y)
  have h : f ⋄ a = S.underlying.one y := m.apply_inv hy _
  ⟨_, g, a, (m.inv hy).map_degree (S.underlying.one_degree y), h, hx (by
    unfold postH; rw [← cohomComp_assoc, h, id_cohomComp, cohomComp_id])⟩

def Generates.iso {J : Type*} {s : J → S} (gen : S.Generates s)
    {f : S.cohomology x y} (g : Homogeneous 0 f)
    (q : ∀ i, Bijective (postH f (s i))) : S.Iso x y :=
  have h (z) : Bijective (postH f z) :=
    (gen.builtFrom z).testPost g (by rintro _ ⟨i, rfl⟩; exact q i)
  postIso g (h x).1 (h y)

end BundledCategory

lemma CohomologyIso.post_bijective (p : S.Iso x y) (z : S) :
    Bijective (BundledCategory.postH p.val z) := by
  apply bijective_iff_has_inverse.mpr
  unfold BundledCategory.postH
  exact ⟨S.underlying.mul p.inv, fun _ => by rw [←cohomComp_assoc,p.inverse_laws.2,id_cohomComp],
    fun _ => by rw [←cohomComp_assoc,p.inverse_laws.1,id_cohomComp]⟩

namespace BundledCategory

lemma resYoneda_iff (F : S ⥤₀ T) (ff : (toQuasiFunctor F).FullyFaithful)
    (gen : T.Generates F.obj) (x : S) (y : T) :
    Nonempty (DerivedEquivalence (S.yoneda x) ((T.yoneda y).resR F)) ↔
      T.Isomorphic (F.obj x) y := by
  let P := (T.yoneda y).resR F
  have eq (t : T.cohomology (F.obj x) y) (z : S) (a : S.cohomology z x) :
      P.rightAction (i := ()) t a = t ⋄ (toQuasiFunctor F).mapCohomology a := by
    rw [toQuasiFunctor_cohomology]
    obtain ⟨_, _, rfl⟩ := (T.homComplex ..).surj t
    obtain ⟨_, _, rfl⟩ := (S.homComplex ..).surj a
    rfl

  have test (t : T.cohomology (F.obj x) y) (z : S) :
      Bijective (fun a : S.cohomology z x => P.rightAction (i := ()) t a) ↔ Bijective (postH t (F.obj z)) := by
    rw [funext (eq t z)]
    exact Bijective.of_comp_iff _ (ff z x)
  refine (representable_iff_derivedEquivalence P x).symm.trans ?_
  constructor
  · rintro ⟨t, r⟩
    exact ⟨gen.iso r.gr (fun z => (test t z).mp (r.bij z))⟩
  · rintro ⟨p⟩
    exact ⟨p.val, p.degree, fun z => (test p.val z).mpr (p.post_bijective _)⟩

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Realization of the cone of a module map -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function
open DGCat DGCat.GradedTriangles

namespace ConeDiagramCone

section
variable {R : DGCategory} {x y z : R.Obj} {f : R.homComplex x y} {g : R.homComplex y z}
  {h : R.homComplex z x}
variable (b : ConeData f g h) (w : R.Obj)

private lemma reduce_bij :
    Bijective (fun a : (R.homComplex w x).V × (R.homComplex w y).V => chainComp b.inl a.1 +
        chainComp g a.2) := by
  refine bijective_iff_has_inverse.mpr ⟨fun v => (chainComp h v, chainComp b.snd v), ?_, ?_⟩
  · rintro ⟨u, v⟩
    dsimp only
    rw [chainComp_add, ← chainComp_assoc, b.inl_fst, unit_chainComp, ← chainComp_assoc, b.inr_fst,
        zero_chainComp, add_zero,
      chainComp_add, ← chainComp_assoc, b.inl_snd, zero_chainComp, zero_add, ← chainComp_assoc, b.inr_snd, unit_chainComp]
  · intro v
    dsimp only
    rw [add_comm, ← chainComp_assoc, ← chainComp_assoc, ← add_chainComp, b.total, unit_chainComp]

end

variable {S T : BundledCategory} (F : S ⥤₀ T)

private lemma map_comp {i j k : S} (a : S.dgCategory.homComplex j k)
    (b : S.dgCategory.homComplex i j) :
    F.map _ _ (chainComp a b) = chainComp (F.map _ _ a) (F.map _ _ b) := F.map_comp _ _

variable {x y : S} {z : T}

variable (m : BimoduleMap (S.yoneda x) (S.yoneda y))
variable {g : T.dgCategory.homComplex (F.obj y) z} {h : T.dgCategory.homComplex z (F.obj x)}
variable (b : ConeData (R := T.dgCategory) (F.map x y m.value) g h)

private def forward (i : S) :
    Hom (m.cone.c () i) (T.homComplex (F.obj i) z) where
  map :=
    LinearMap.coprod
      (((T.dgCategory.comp ..).e b.inl).comp (F.map i x).map)
      (((T.dgCategory.comp ..).e g).comp (F.map i y).map)
  preservesDegree := by
    rintro d ⟨u, v⟩ e
    change S.dgCategory.homComplex i x at u
    change S.dgCategory.homComplex i y at v
    obtain ⟨du, dv⟩ := (m.app () i).mem_cone_component.mp e
    change chainComp b.inl (F.map _ _ u) + chainComp g (F.map _ _ v) ∈
      (T.dgCategory.homComplex _ _).G d
    refine Submodule.add_mem _ ?_ ?_
    · simpa only [show -step + (d+step) = d by abel] using! (T.dgCategory.comp ..).deg b.inl_degree
        ((F.map i x).preservesDegree du)
    · simpa only [zero_add] using! (T.dgCategory.comp ..).deg b.second_degree
        ((F.map i y).preservesDegree dv)
  comm := by

    rintro ⟨u, v⟩
    change S.dgCategory.homComplex i x at u
    change S.dgCategory.homComplex i y at v
    let target : S.dgCategory.homComplex i y := m.app () i u
    change chainComp b.inl (F.map i x (-(S.dgCategory.homComplex ..).d u)) +
        chainComp g (F.map i y (target + (S.dgCategory.homComplex ..).d v)) =
      (T.dgCategory.homComplex _ _).d (chainComp b.inl (F.map _ _ u) + chainComp g (F.map _ _ v))
    have E : chainComp (R := S.dgCategory) (B := x) (C' := y) m.value u = target := m.value_app u
    erw [← E, CochainMap.map_add, CochainMap.map_neg, CochainMap.commute_d, CochainMap.commute_d,
        map_comp,
      map_add, d_comp, d_comp, b.d_inl, b.second_closed, b.parity_inl, b.parity_second, zero_chainComp, zero_add, chainComp_assoc,
      neg_chainComp, chainComp_neg, chainComp_add]
    abel

def compare : BimoduleMap m.cone ((T.yoneda z).resR F) :=
  BimoduleMap.ofRight {
    hom := forward F m b
    naturality := by
      rintro i j ⟨u, v⟩ a
      change S.dgCategory.homComplex j x at u
      change S.dgCategory.homComplex j y at v
      change chainComp b.inl (F.map i x (chainComp (R := S.dgCategory) u a)) +
        chainComp g (F.map i y (chainComp (R := S.dgCategory) v a)) =
        chainComp (chainComp b.inl (F.map j x u) + chainComp g (F.map j y v)) (F.map i j a)
      rw [map_comp, map_comp, add_chainComp, chainComp_assoc, chainComp_assoc]
  }

lemma compare_bij (ff : ∀ i j, Bijective (F.map i j)) (i) :
    Bijective ((compare F m b).app () i) :=
  (reduce_bij b (F.obj i)).comp ((ff i x).prodMap (ff i y))

def equiv (ff : ∀ i j, Bijective (F.map i j)) :
    DerivedEquivalence m.cone ((T.yoneda z).resR F) :=
  (compare F m b).toDerivedIso fun _ i => bijective_quasi _ (compare_bij F m b ff i)

end ConeDiagramCone

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! ## Cone predicate equivalence -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open DGCat

attribute [local irreducible] perf inject

variable (S : BundledCategory) {T : BundledCategory} {x y z z' : S}

/-- The given object completes the given morphism. -/
def Cofiber (f : S.cohomology x y) (z : S) : Prop :=
  ∃ g : S.cohomology y z, ∃ h : S.cohomology z x, S.PerfectTriangle f g h

variable {S} {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}

lemma PerfectTriangle.cofiber (t : S.PerfectTriangle f g h) : S.Cofiber f z := ⟨_, _, t⟩

lemma Cofiber.isomorphic (p : S.Cofiber f z) (e : S.Isomorphic z z') : S.Cofiber f z' := by
  obtain ⟨_, _, t⟩ := p
  exact (t.last e.some).cofiber

lemma Cofiber.unique (p : S.Cofiber f z) (q : S.Cofiber f z') : S.Isomorphic z z' := by
  obtain ⟨_, _, t⟩ := p
  obtain ⟨_, _, u⟩ := q
  obtain ⟨e, _⟩ := t.unique u
  exact ⟨e⟩

lemma Cofiber.strictFunctor (F : S ⥤₀ T) (p : S.Cofiber f z) :
    T.Cofiber ((toQuasiFunctor F).mapCohomology f) (F.obj z) := by
  obtain ⟨_, _, t⟩ := p
  exact (t.strictFunctor F).cofiber

lemma Cofiber.strictFunctor_iff (F : S ⥤₀ T) (ff : (toQuasiFunctor F).FullyFaithful) :
    T.Cofiber ((toQuasiFunctor F).mapCohomology f) (F.obj z) ↔ S.Cofiber f z := by
  refine ⟨?_, Cofiber.strictFunctor F⟩
  rintro ⟨g', h', t⟩
  obtain ⟨g, rfl⟩ := (ff _ _).2 g'
  obtain ⟨h, rfl⟩ := (ff _ _).2 h'
  exact ((PerfectTriangle.strictFunctor_iff F ff).mp t).cofiber

lemma Cofiber.exists_coneAndShiftData [S.HasConesAndShifts] (g : Homogeneous 0 f) :
    ∃ z, S.Cofiber f z := by
  rw [← g.representative.class_eq]
  obtain ⟨z, _, _, ⟨b⟩⟩ :=
    S.exists_coneDiagram _ _ _ g.representative.degree g.representative.closed
  exact ⟨z, (perfectTriangleConeDiagram b).cofiber⟩

/-- Class of the map on representables. -/
def coneArrow (m : BimoduleMap (S.yoneda x) (S.yoneda y)) : S.cohomology x y :=
  m.evalClass

private lemma exists_cofiber_and_comparison (F : S ⥤₀ T) [T.HasConesAndShifts]
    (ff : ∀ i j, Function.Bijective (F.map i j))
    (m : BimoduleMap (S.yoneda x) (S.yoneda y)) :
    ∃ z : T, T.Cofiber ((toQuasiFunctor F).mapCohomology (coneArrow m)) z ∧
      Nonempty (DerivedEquivalence m.cone ((T.yoneda z).resR F)) := by
  obtain ⟨z, _, _, ⟨b⟩⟩ := T.exists_coneDiagram _ _ _ ((F.map x y).preservesDegree m.value_deg)
    (map_closed _ m.value_closed)
  rw [toQuasiFunctor_cohomology]
  exact ⟨z, (perfectTriangleConeDiagram b).cofiber, ⟨ConeDiagramCone.equiv F m b ff⟩⟩

lemma realizesCone_iff (m : BimoduleMap (S.yoneda x) (S.yoneda y)) (z) :
    S.realizesCone x y m z ↔ S.Cofiber (coneArrow m) z := by
  obtain ⟨v, p, ⟨e⟩⟩ := exists_cofiber_and_comparison S.inject S.inject_bij m
  rw [← Cofiber.strictFunctor_iff S.inject S.inject_fullyFaithful]
  constructor
  · rintro ⟨d⟩
    exact p.isomorphic ((resYoneda_iff _ S.inject_fullyFaithful S.perfGenerates z v).mp
      ⟨d.symm.trans e⟩).symm
  · intro q
    obtain ⟨d⟩ := (resYoneda_iff _ S.inject_fullyFaithful S.perfGenerates z v).mpr (q.unique p)
    exact ⟨e.trans d.symm⟩

lemma gr_coneArrow (m : BimoduleMap (S.yoneda x) (S.yoneda y)) : Homogeneous 0 (coneArrow m) :=
  m.gr_evalClass

lemma exists_coneArrow (g : Homogeneous 0 f) :
    ∃ m, coneArrow m = f :=
  ⟨BimoduleMap.fromYoneda g.representative.degree g.representative.closed,
      (BimoduleMap.evalClass_fromYoneda ..).trans g.representative.class_eq⟩

lemma Cofiber.formsTriangle (p : S.Cofiber f z) : S.FormsTriangle x y z := by
  have g : Homogeneous 0 f := by obtain ⟨_,_,t⟩ := p; exact t.gr₁
  obtain ⟨m, rfl⟩ := exists_coneArrow g
  exact ⟨m, (realizesCone_iff m z).mpr p⟩

lemma PerfectTriangle.formsTriangle (t : S.PerfectTriangle f g h) : S.FormsTriangle x y z :=
  t.cofiber.formsTriangle

lemma formsTriangle_iff :
    S.FormsTriangle x y z ↔ ∃ f : S.cohomology x y, ∃ g : S.cohomology y z, ∃ h : S.cohomology z x,
      S.PerfectTriangle f g h := by

  constructor
  · rintro ⟨m, p⟩
    exact ⟨_, (realizesCone_iff m z).mp p⟩
  · rintro ⟨_, _, _, t⟩
    exact t.formsTriangle

lemma FormsTriangle.perfectTriangle (p : S.FormsTriangle x y z) :
    ∃ f : S.cohomology x y, ∃ g : S.cohomology y z, ∃ h : S.cohomology z x,
      S.PerfectTriangle f g h :=
  formsTriangle_iff.mp p

lemma IsComplete.cofiber (d : S.IsComplete) (g : Homogeneous 0 f) : ∃ z, S.Cofiber f z := by
  obtain ⟨m, rfl⟩ := exists_coneArrow g
  obtain ⟨z, p⟩ := d.cone x y m
  exact ⟨z, (realizesCone_iff m z).mp p⟩

lemma IsComplete.perfectTriangle (d : S.IsComplete) (gf : Homogeneous 0 f) :
    ∃ z, ∃ g : S.cohomology y z, ∃ h : S.cohomology z x, S.PerfectTriangle f g h :=
  d.cofiber gf

lemma perfIsComplete (S : BundledCategory) : S.perf.IsComplete where
  shift := ⟨S.perfShift⟩
  zero := S.perfZero
  cone _ _ m := by
    obtain ⟨z, p⟩ := Cofiber.exists_coneAndShiftData (gr_coneArrow m)
    exact ⟨z, (realizesCone_iff m z).mpr p⟩
  split := S.perfSplit

def perfHull (S : BundledCategory) : PerfectHull S.underlying where
  category := S.perf
  includeObj := S.inject.obj
  inclusion := toQuasiFunctor S.inject
  fullyFaithful := S.inject_fullyFaithful
  perfect := S.perfIsComplete
  generates := S.perfGenerates

lemma PerfectTriangle.unrotate (t : S.PerfectTriangle f g h) (p : S.ShiftedIso z' z (-step)) :
    S.PerfectTriangle (-(h ⋄ p.val)) f (p.inv ⋄ g) := by
  have a : Homogeneous 0 (-(h ⋄ p.val)) :=
    Submodule.neg_mem _ (add_neg_cancel step ▸ t.gr₃.mul p.gr)
  have b : Homogeneous step (p.inv ⋄ g) := by simpa using p.grInv.mul t.gr₂
  apply (PerfectTriangle.rotateIff p a t.gr₁ b).mpr
  rw [← cohomComp_assoc, p.cancel.1, id_cohomComp, map_neg, LinearMap.neg_apply, neg_neg,
      cohomComp_assoc, p.cancel.1, cohomComp_id]
  exact t

def Shift.down (s : S.Shift) (z : S) : S.ShiftedIso (s.obj step z) z (-step) :=
  (s.iso step z).symm

def Shift.up (s : S.Shift) (x : S) : S.ShiftedIso x (s.obj (-step) x) (-step) :=
  s.iso _ _

lemma IsComplete.perfectTriangle_middle (d : S.IsComplete) (gg : Homogeneous 0 g) :
    ∃ x, ∃ f : S.cohomology x y, ∃ h : S.cohomology z x, S.PerfectTriangle f g h := by
  obtain ⟨w, _, _, t⟩ := d.perfectTriangle gg
  exact ⟨_, _, _, t.unrotate (d.shift.some.down w)⟩

lemma IsComplete.perfectTriangle_last (d : S.IsComplete) (gh : Homogeneous step h) :
    ∃ y, ∃ f : S.cohomology x y, ∃ g : S.cohomology y z, S.PerfectTriangle f g h := by
  let p := d.shift.some.up x
  have q : Homogeneous 0 (p.val ⋄ h) := neg_add_cancel step ▸ p.gr.mul gh
  obtain ⟨_, _, _, t⟩ := d.perfectTriangle_middle q
  have u := t.unrotate p
  rw [← cohomComp_assoc, p.cancel.2, id_cohomComp] at u
  exact ⟨_, _, _, u⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! Thick closure and `FullyFaithful` descent. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] perf inject

variable {S T : BundledCategory} {P : S → Prop} {x y z : S}

lemma Thick.builtFrom (t : S.Thick P x) : S.BuiltFrom P x := by
  induction t with
  | of h => exact .of h
  | zero h => exact .zero h
  | shift p _ u => exact .shift p u
  | retract p _ u => exact .retract p u
  | cone c _ _ a b =>
    obtain ⟨_, _, _, t⟩ := c.perfectTriangle
    exact .third t a b

lemma Thick.extension (d : S.Shift) (p : S.FormsTriangle x y z)
    (a : S.Thick P x) (b : S.Thick P z) : S.Thick P y := by
  obtain ⟨_, _, _, t⟩ := p.perfectTriangle
  let c := d.down z
  exact .cone (t.unrotate c).formsTriangle (.shift c.symm b) a

lemma perfThick (S : BundledCategory) :
    ∀ x, S.perf.Thick (Set.range S.inject.obj) x :=
  S.perfInduction _ (fun i => .of ⟨i, rfl⟩) (fun _ => Thick.zero)
    (fun _ _ _ => Thick.shift)
    (fun _ _ _ _ _ _ t => Thick.extension S.perfShift t.formsTriangle)
    (fun _ _ => Thick.retract)

def QuasiFunctor.Exact (F : S ⥤ₕ T) : Prop :=
  ∀ ⦃x y z : S⦄ ⦃f : S.cohomology x y⦄ ⦃g : S.cohomology y z⦄ ⦃h : S.cohomology z x⦄,
    S.PerfectTriangle f g h → T.PerfectTriangle (F.mapCohomology f) (F.mapCohomology g)
      (F.mapCohomology h)

lemma strictFunctor_exact (F : S ⥤₀ T) : F.toQuasiFunctor.Exact :=
  fun _ _ _ _ _ _ t => t.strictFunctor F

namespace QuasiFunctor.Exact

variable {F : S ⥤ₕ T}

lemma formsTriangle (h : F.Exact) (p : S.FormsTriangle x y z) :
    T.FormsTriangle (F.obj x) (F.obj y) (F.obj z) := by
  obtain ⟨_, _, _, t⟩ := p.perfectTriangle
  exact (h t).formsTriangle

lemma thick (h : F.Exact) {Q : T → Prop} (v : S.Thick P x)
    (atom : ∀ i, P i → T.Thick Q (F.obj i)) :
    T.Thick Q (F.obj x) := by
  induction v with
  | of p => exact atom _ p
  | zero p => exact .zero (F.zero p)
  | shift p _ a => exact .shift (p.map F) a
  | retract p _ a => exact .retract (p.map F) a
  | cone p _ _ a b => exact .cone (h.formsTriangle p) a b

end QuasiFunctor.Exact

lemma IsComplete.liftRetract (d : S.IsComplete) {F : S ⥤ₕ T} (ff : F.underlying.FullyFaithful)
    {z : T} (r : T.Retract z (F.obj x)) :
    ∃ y, Nonempty (S.Retract y x) ∧ T.Isomorphic z (F.obj y) := by
  let e := F.underlying.mapCohomology.inv (ff x x) r.idem

  have eq : F.underlying.mapCohomology e = r.idem := F.underlying.mapCohomology.apply_inv _ _
  obtain ⟨y, p, h⟩ := d.split x e ((F.underlying.mapCohomology.inv (ff x x)).map_degree r.gr_idem)
    ((ff x x).1 (by rw [QuasiFunctor.mapCohomology_mul, eq, r.mul_idem]))
  refine ⟨y, ⟨p⟩, ⟨r.compare (p.map F) ?_⟩⟩
  rw [← eq, ← h, QuasiFunctor.mapCohomology_mul]
  rfl

namespace QuasiFunctor.Exact

variable {F : S ⥤ₕ T}

lemma liftCone (h : F.Exact) (d : S.IsComplete) (ff : F.underlying.FullyFaithful)
    {u v w : T} (a : T.Isomorphic u (F.obj x)) (b : T.Isomorphic v (F.obj y))
    (p : T.FormsTriangle u v w) :
    ∃ z, S.FormsTriangle x y z ∧ T.Isomorphic w (F.obj z) := by
  obtain ⟨f, g, k, t⟩ := p.perfectTriangle
  obtain ⟨f', g', k', t'⟩ :=
    (t.conjugate a.some b.some (CohomologyIso.refl ..)).formsTriangle.perfectTriangle
  obtain ⟨s, rfl⟩ := (ff x y).2 f'
  obtain ⟨z, _, _, q⟩ :=
    d.perfectTriangle (F.underlying.mapCohomology.reflects_degree (ff x y).1 t'.gr₁)
  exact ⟨z, q.formsTriangle, t'.cofiber.unique (h q).cofiber⟩

lemma liftThick (h : F.Exact) (d : S.IsComplete) (ff : F.underlying.FullyFaithful)
    {Q : T → Prop} {w} (p : T.Thick Q w)
    (atom : ∀ u, Q u → ∃ x, S.Thick P x ∧ T.Isomorphic u (F.obj x)) :
    ∃ x, S.Thick P x ∧ T.Isomorphic w (F.obj x) := by
  induction p with
  | of q => exact atom _ q

  | zero q =>
    obtain ⟨x, e⟩ := d.zero
    exact ⟨x, .zero e, ⟨zeroIso q (F.zero e)⟩⟩
  | @shift _ _ g c _ ih =>
    obtain ⟨x, a, u⟩ := ih
    let b := d.shift.some.iso g x
    exact ⟨_, .shift b a, ⟨c.compare
      (by simpa only [add_zero] using u.some.change.trans (b.map F))⟩⟩
  | retract r _ ih =>
    obtain ⟨x, a, u⟩ := ih
    obtain ⟨y, ⟨p⟩, v⟩ := d.liftRetract ff (r.trans u.some.retract)
    exact ⟨y, .retract p a, v⟩
  | cone p _ _ i j =>
    obtain ⟨x, a, u⟩ := i
    obtain ⟨y, b, v⟩ := j
    obtain ⟨z, q, e⟩ := h.liftCone d ff u v p
    exact ⟨z, .cone q a b, e⟩

lemma essential (h : F.Exact) (d : S.IsComplete) (ff : F.underlying.FullyFaithful)
    {w} (p : T.Thick (Set.range F.obj) w) :
    ∃ x, T.Isomorphic w (F.obj x) := by
  obtain ⟨x, _, u⟩ := h.liftThick (P := fun _ => True) d ff p (by
    rintro _ ⟨x, rfl⟩; exact ⟨x, .of trivial, .refl ..⟩)
  exact ⟨x, u⟩

end QuasiFunctor.Exact

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
