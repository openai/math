import OAI.CategoryTheory.DG.PointedDiagrams
import OAI.RepresentationTheory.Graded.MatrixDiagram

/-!
Paths of isomorphisms in differential graded categories and their use in lifting maps.
-/

namespace OAI.CategoryTheory.DG.Truncation.IsoPath

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open DG

attribute [local instance] DGCat.relativeDK
open Function (Bijective Surjective)

variable {A B C : DG.DGCat}

private def pairRight {X Y Z : Cochain} (p : Pairing X Y Z) {y}
    (g : y ∈ Y.G 0) (d : Y.d y = 0) : X ⟶ Z where
  map := p.e.flip y
  preservesDegree _ _ h := by
    have ht := p.deg h g
    rw [add_zero] at ht
    exact ht
  comm x := by
    change p.e _ y = Z.d (p.e x y)
    rw [p.deriv, d, map_zero, add_zero]

private def pairLeft {X Y Z : Cochain} (p : Pairing X Y Z) {x}
    (g : x ∈ X.G 0) (d : X.d x = 0) : Y ⟶ Z where
  map := p.e x
  preservesDegree _ _ h := by simpa only [zero_add] using p.deg g h
  comm y := by
    change p.e x _ = Z.d (p.e x y)
    rw [p.diff g, d]
    simp

/-- A strict isomorphism. -/
@[ext] structure StrictIso (A : DG.DGCat) (a b : A.Obj) where
  hom : A.homComplex a b
  inv : A.homComplex b a
  hom_degree : hom ∈ (A.homComplex a b).G 0
  inv_degree : inv ∈ (A.homComplex b a).G 0
  hom_closed : (A.homComplex a b).d hom = 0
  inv_closed : (A.homComplex b a).d inv = 0
  inv_hom : (A.comp b a b).e hom inv = A.units.u b
  hom_inv : (A.comp a b a).e inv hom = A.units.u a

def StrictIso.id (a : A.Obj) : StrictIso A a a :=
  ⟨_, _, A.units.deg a, A.units.deg a, A.units.d a, A.units.d a, A.units.after .., A.units.after ..⟩

variable {a b c d : A.Obj}

def StrictIso.rev (k : StrictIso A a b) : StrictIso A b a :=
  ⟨_, _, k.inv_degree, k.hom_degree, k.inv_closed, k.hom_closed, k.hom_inv, k.inv_hom⟩

private lemma closed {X Y : Cochain} (f : X ⟶ Y) {x} (h : X.d x = 0) :
    Y.d (RepresentationTheory.Graded.chainMap f x) = 0 :=
  (f.comm _).symm.trans ((congrArg (RepresentationTheory.Graded.chainMap f) h).trans (map_zero _))

def StrictIso.map (f : A ⟶ B) (k : StrictIso A a b) : StrictIso B (f.obj a) (f.obj b) where
  hom := RepresentationTheory.Graded.chainMap (f.map ..) k.hom
  inv := RepresentationTheory.Graded.chainMap (f.map ..) k.inv
  hom_degree := (f.map ..).preservesDegree k.hom_degree
  inv_degree := (f.map ..).preservesDegree k.inv_degree
  hom_closed := closed _ k.hom_closed
  inv_closed := closed _ k.inv_closed

  inv_hom := (f.map_comp ..).symm.trans ((congrArg (RepresentationTheory.Graded.chainMap (f.map ..)) k.inv_hom).trans (f.map_unit _))
  hom_inv := (f.map_comp ..).symm.trans ((congrArg (RepresentationTheory.Graded.chainMap (f.map ..)) k.hom_inv).trans (f.map_unit _))

def chainCompatible (k : StrictIso A a c) (l : StrictIso A b d) :
    A.homComplex a b ⟶ A.homComplex c d :=
  pairRight (A.comp c a b) k.inv_degree k.inv_closed ≫ pairLeft (A.comp c b d) l.hom_degree
    l.hom_closed

lemma chainCompatible_rev (k : StrictIso A a c) (l : StrictIso A b d) (x) :
    RepresentationTheory.Graded.chainMap (chainCompatible k.rev l.rev)
      (RepresentationTheory.Graded.chainMap (chainCompatible k l) x) = x := by
  change (A.comp ..).e l.inv ((A.comp ..).e ((A.comp ..).e l.hom
    ((A.comp ..).e x k.inv)) k.hom) = x
  rw [← A.assoc' l.hom, ← A.assoc' x, k.hom_inv, A.units.before, A.assoc', l.hom_inv, A.units.after]

lemma chainCompatible_bij (k : StrictIso A a c) (l : StrictIso A b d) :
    Bijective (RepresentationTheory.Graded.chainMap (chainCompatible k l)) :=
  ⟨(Function.LeftInverse.injective (chainCompatible_rev k l)),
      fun x => ⟨_, chainCompatible_rev k.rev l.rev x⟩⟩

structure Endpoints (A : DG.DGCat) where
  src : A.Obj
  dst : A.Obj
  strictIso : StrictIso A src dst

def pathCategory (A : DG.DGCat) : DGCat := relabel (A := A) (↾Endpoints.src)

def source (A : DG.DGCat) : pathCategory A ⟶ A := relabelMap _

def target (A : DG.DGCat) : pathCategory A ⟶ A where
  obj := Endpoints.dst
  map x y := chainCompatible x.strictIso y.strictIso
  map_comp := by
    intro x y z f g
    change Endpoints A at x y z
    change A.homComplex y.src z.src at f
    change A.homComplex x.src y.src at g
    change (A.comp ..).e z.strictIso.hom ((A.comp ..).e ((A.comp ..).e f g) x.strictIso.inv) =
        (A.comp ..).e ((A.comp ..).e z.strictIso.hom ((A.comp ..).e f y.strictIso.inv))
          ((A.comp ..).e y.strictIso.hom ((A.comp ..).e g x.strictIso.inv))
    conv_lhs => rw [← A.assoc' f]
    conv_rhs => rw [← A.assoc' z.strictIso.hom, ← A.assoc' f, A.assoc' y.strictIso.inv, y.strictIso.hom_inv, A.units.after]
  map_unit x := by
    change (A.comp ..).e x.strictIso.hom ((A.comp ..).e (A.units.u _) x.strictIso.inv) = _
    rw [A.units.after]
    exact x.strictIso.inv_hom

def mapPath (f : A ⟶ B) : pathCategory A ⟶ pathCategory B where
  obj x := (⟨_, _, x.strictIso.map f⟩ : Endpoints B)
  map _ _ := f.map _ _
  map_comp := f.map_comp
  map_unit _ := f.map_unit _

lemma source_full (A : DG.DGCat) : RepresentationTheory.Graded.FullyFaithfulOnChains (source A) :=
  fun _ _ => Function.bijective_id

lemma target_full (A : DG.DGCat) : RepresentationTheory.Graded.FullyFaithfulOnChains (target A) :=
  fun x y => chainCompatible_bij x.strictIso y.strictIso

lemma source_we (A : DG.DGCat) : WeakEq (source A) :=
  ⟨(source_full _).ff, RepresentationTheory.Graded.ess_obj fun a => ⟨⟨_, _, StrictIso.id a⟩, rfl⟩⟩

lemma target_we (A : DG.DGCat) : WeakEq (target A) :=
  ⟨(target_full _).ff, RepresentationTheory.Graded.ess_obj fun a => ⟨⟨_, _, StrictIso.id a⟩, rfl⟩⟩

lemma source_mapPath (f : A ⟶ B) : mapPath f ≫ source B = source A ≫ f := rfl

lemma mapPath_comp (f : A ⟶ B) (g : B ⟶ C) :
    mapPath (f ≫ g) = mapPath f ≫ mapPath g := rfl

lemma target_mapPath (f : A ⟶ B) : mapPath f ≫ target B = target A ≫ f := by
  refine DGCat.hom_ext (fun _ => rfl) fun s t => CochainMap.eq_of_apply_eq fun u => ?_
  exact ((f.map_comp t.strictIso.hom ((A.comp ..).e u s.strictIso.inv)).trans
    (congrArg _ (f.map_comp u s.strictIso.inv))).symm

end

end OAI.CategoryTheory.DG.Truncation.IsoPath

/-! Lower path witnesses through a strict equivalence. -/

namespace OAI.CategoryTheory.DG.Truncation.IsoPath

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category MonoidalCategory
open DG

attribute [local instance] DGCat.relativeDK
open Function (Bijective Surjective)

variable {A B C : DG.DGCat}

variable {i : A ⟶ B}

lemma iso (h : RepresentationTheory.Graded.FullyFaithfulOnChains i) (e : Bijective i.obj) :
    IsIso i := by
  refine DGCat.iso_of i e ?_
  rintro a b _ _ rfl rfl
  exact (Chains.iso_iff _).mpr (h a b)

private abbrev relabelLift (i : A ⟶ B) :=
  DG.relabelLift (objectsFunctor.map i) i (𝟙 _) rfl

private lemma re_iso (h : RepresentationTheory.Graded.FullyFaithfulOnChains i) :
    IsIso (IsoPath.relabelLift i) :=
  iso (fun a b => h a b) Function.bijective_id

lemma lower (h : RepresentationTheory.Graded.FullyFaithfulOnChains i) (g : C ⟶ B)
    (p : C.Obj → A.Obj)
    (e : ∀ x, i.obj (p x) = g.obj x) :
    ∃ f : C ⟶ A, f.obj = p ∧ f ≫ i = g := by
  have := re_iso h
  let l := DG.relabelLift (objectsFunctor.map i) g (↾p) (ConcreteCategory.hom_ext _ _ e)
  have m : l ≫ inv (IsoPath.relabelLift i) ≫ IsoPath.relabelLift i = l := by rw [IsIso.inv_hom_id,comp_id]
  exact ⟨l ≫ inv (IsoPath.relabelLift i), congrArg (·.obj) m, by
    change _ ≫ IsoPath.relabelLift i ≫ relabelMap _ = _
    rw [← assoc, assoc l, m]
    exact relabelLift_map ..⟩

lemma unique (h : RepresentationTheory.Graded.FullyFaithfulOnChains i) {f g : C ⟶ A}
    (e : f.obj = g.obj) (m : f ≫ i = g ≫ i) : f = g := by
  have := re_iso h
  exact (cancel_mono (IsoPath.relabelLift i)).mp (relabel_ext _ (ConcreteCategory.hom_ext _ _
        (congrFun e)) m)

private lemma lift_closed {X Y : Cochain} (f : X ⟶ Y)
    (h : Bijective (RepresentationTheory.Graded.chainMap f)) {y}
    (g : y ∈ Y.G 0) (k : Y.d y = 0) :
    ∃ x ∈ X.G 0, X.d x = 0 ∧ RepresentationTheory.Graded.chainMap f x = y := by
  have := (Chains.iso_iff f).mpr h
  refine ⟨_, (inv f).preservesDegree g, ((inv f).comm _).symm.trans
    ((congrArg (RepresentationTheory.Graded.chainMap (inv f)) k).trans (map_zero _)), ?_⟩
  exact congrArg (fun l : Y ⟶ Y => RepresentationTheory.Graded.chainMap l y) (IsIso.inv_hom_id _)

lemma strictIso_up (h : RepresentationTheory.Graded.FullyFaithfulOnChains i) {a b : A.Obj}
    (k : StrictIso B (i.obj a) (i.obj b)) :
    ∃ t : StrictIso A a b, t.map i = k := by
  rcases k with ⟨y, z, g, r, d, l, c, m⟩
  obtain ⟨v, vg, vd, rfl⟩ := lift_closed _ (h a b) g d
  obtain ⟨w, wg, wd, rfl⟩ := lift_closed _ (h b a) r l
  exact ⟨⟨v, w, vg, wg, vd, wd,
    (h ..).1 ((i.map_comp ..).trans (c.trans (i.map_unit _).symm)),
    (h ..).1 ((i.map_comp ..).trans (m.trans (i.map_unit _).symm))⟩, rfl⟩

structure DeformationEquivalence (i : A ⟶ B) where
  j : B ⟶ A
  uv : B ⟶ pathCategory B
  vu : A ⟶ pathCategory A
  head : uv ≫ source B = 𝟙 _
  head' : vu ≫ source A = 𝟙 _
  tip : uv ≫ target B = j ≫ i
  tip' : vu ≫ target A = i ≫ j
  natural : i ≫ uv = vu ≫ mapPath i

lemma sectioning (h : RepresentationTheory.Graded.FullyFaithfulOnChains i) (t : B.Obj → A.Obj)
    (k : ∀ b, StrictIso B b (i.obj (t b))) :
    Nonempty (DeformationEquivalence i) := by
  choose u e using fun a => strictIso_up h (k (i.obj a))
  let uv : B ⟶ pathCategory B :=
    DG.relabelLift _ (𝟙 _) (↾(fun b => ⟨_, _, k b⟩)) rfl
  let vu : A ⟶ pathCategory A :=
    DG.relabelLift _ (𝟙 _) (↾(fun a => ⟨_, _, u a⟩)) rfl
  obtain ⟨j, jt, tip⟩ := lower h (uv ≫ target B) t (fun _ => rfl)
  have n : i ≫ uv = vu ≫ mapPath i :=
    unique (source_full _) (funext fun a => congrArg (Endpoints.mk _ _) (e a).symm) rfl
  refine ⟨⟨j, uv, vu, ?_, rfl, tip.symm, ?_, n⟩⟩
  · rfl
  · apply unique h
    · exact (funext fun a => congrFun jt.symm (i.obj a))
    · rw [assoc, ← target_mapPath, ← assoc, ← n, assoc, assoc, tip]

lemma intertwinesAlong {f : A ⟶ C} (b : Bijective f.obj)
    (u : A ⟶ pathCategory A) (src : u ≫ source A = 𝟙 _) :
    ∃ v : C ⟶ pathCategory C, v ≫ source C = 𝟙 _ ∧ f ≫ v = u ≫ mapPath f := by
  have h : (u ≫ mapPath f) ≫ source C = f := by
    rw [assoc, source_mapPath, ← assoc, src, id_comp]
  let e := Equiv.ofBijective f.obj b
  obtain ⟨v, l, r⟩ := lower (source_full C) (𝟙 _)
    (fun c => (u ≫ mapPath f).obj (e.symm c))
    (fun c => (DGCat.obj_congr h _).trans (e.apply_symm_apply _))
  refine ⟨v, r, unique (source_full C) (funext fun a => ?_) ?_⟩
  · exact (congrFun l _).trans (congrArg _ (e.symm_apply_apply a))
  · rw [assoc, r, comp_id, h]

open _root_.CategoryTheory.Limits

variable {f : A ⟶ C} {D : DG.DGCat} {g : B ⟶ D} {p : C ⟶ D}

theorem extend (k : IsPushout i f g p) (b : Bijective f.obj)
    (q : DeformationEquivalence i) : Nonempty (DeformationEquivalence p) := by
  obtain ⟨v, e, n⟩ := intertwinesAlong b q.vu q.head'
  have w : i ≫ q.uv ≫ mapPath g = f ≫ v ≫ mapPath p := by
    rw [← assoc, q.natural, ← assoc f, n, assoc, assoc, ← mapPath_comp,
      ← mapPath_comp, k.w]
  have z : i ≫ q.j ≫ f = f ≫ v ≫ target C := by
    rw [← assoc f, n, assoc, target_mapPath, ← assoc q.vu, q.tip', assoc]
  refine ⟨⟨k.desc _ _ z, k.desc _ _ w, v, ?_, e, ?_, (k.inr_desc ..).symm, k.inr_desc ..⟩⟩
  · apply k.hom_ext
    · rw [← assoc, k.inl_desc, assoc, source_mapPath, ← assoc, q.head, id_comp, comp_id]
    · rw [← assoc, k.inr_desc, assoc, source_mapPath, ← assoc, e, id_comp, comp_id]
  · apply k.hom_ext
    · rw [← assoc, k.inl_desc, assoc, target_mapPath, ← assoc, q.tip, assoc, k.w,
        ← assoc g, k.inl_desc, assoc]
    · rw [← assoc, k.inr_desc, assoc, target_mapPath, ← assoc p, k.inr_desc, assoc]

namespace DeformationEquivalence

lemma we (q : DeformationEquivalence i) : WeakEq i := by
  have l : WeakEq (q.j ≫ i) :=
    q.tip ▸ ((source_we _).left.mp (q.head ▸ WeakEq.id _)).comp (target_we _)
  have r : WeakEq (i ≫ q.j) :=
    q.tip' ▸ ((source_we _).left.mp (q.head' ▸ WeakEq.id _)).comp (target_we _)
  refine @DGCat.dk_sat _ _ i ?_
  have a := l.isIso
  have b := r.isIso
  rw [ho_comp] at a b
  refine ⟨ho q.j ≫ inv (ho i ≫ ho q.j), ?_, ?_⟩
  · rw [← assoc, IsIso.hom_inv_id]
  · apply (cancel_epi (ho q.j ≫ ho i)).mp
    rw [comp_id, assoc, assoc, ← assoc (ho i), ← assoc (ho i ≫ ho q.j), IsIso.hom_inv_id, id_comp]

lemma injective (q : DeformationEquivalence i) (a b) :
    Function.Injective (RepresentationTheory.Graded.chainMap (q.j.map a b)) := by
  have h : Function.Injective (RepresentationTheory.Graded.chainMap ((q.j ≫ i).map a b)) := by
    rw [← q.tip]
    apply (target_full _ _ _).1.comp
    have k :
        Function.Injective (RepresentationTheory.Graded.chainMap ((q.uv ≫ source B).map a b)) := by
      rw [q.head]
      exact Function.injective_id
    intro x y e
    exact k (congrArg (RepresentationTheory.Graded.chainMap ((source _).map ..)) e)
  intro x y e
  exact h (congrArg (RepresentationTheory.Graded.chainMap (i.map ..)) e)

end DeformationEquivalence

end

end OAI.CategoryTheory.DG.Truncation.IsoPath
