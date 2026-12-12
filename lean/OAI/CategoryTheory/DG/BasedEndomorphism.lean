import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.Denominators
import OAI.CategoryTheory.DG.MarkedTensor

/-!
A degree-zero endomorphism class is paired with its object. Strict and marked maps preserve tensor
products and conjugacy of these pairs.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

open _root_.CategoryTheory Category MonoidalCategory BraidedCategory
open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C D : DG.DGCat}

abbrev DG.DGCat.End₀ (A : DG.DGCat) (a : A.Obj) := Morita.DegreeZeroEnd A.bundled.underlying a

structure DG.BasedEnd₀ (A : DG.DGCat) where
  obj : A.Obj
  endo : DG.DGCat.End₀ A obj

abbrev BigradedDG.Morita.BundledCategory.Center.markedEnd {X : Morita.BundledCategory}
    (z : X.Center) (i : X) :
    DG.BasedEnd₀ X.dgCategory :=
  ⟨i, z.at i⟩

namespace DG.BasedEnd₀

abbrev cls (x : BasedEnd₀ A) : A.bundled.cohomology x.obj x.obj := x.endo.cls

lemma ext_mk (i : A.Obj) {x y : DGCat.End₀ A i} :
    (mk i x : BasedEnd₀ A) = mk i y ↔ x = y := by
  simp only [mk.injEq, heq_eq_eq, true_and]

/-- Identity endomorphism. -/
abbrev one (i : A.Obj) : BasedEnd₀ A := ⟨i, 1⟩

end DG.BasedEnd₀

namespace DG.MarkedDG

variable {X Y Z : MarkedDG}

/-- Map on degree-zero endomorphisms. -/
def Hom.mapEnd₀ (f : X ⟶ Y) (i : X.Obj) :
    Morita.DegreeZeroEnd X.dg i →ₐ[ℂ] Morita.DegreeZeroEnd Y.dg (f.obj i) :=
  let e : Morita.CohomologyEnd X.dg i →ₐ[ℂ] Morita.CohomologyEnd Y.dg (f.obj i) :=
    AlgHom.ofLinearMap f.map.toLinearMap (f.map_one _) f.map_mul
  (e.comp (Morita.degreeZeroSubalgebra X.dg i).val).codRestrict _ fun a => f.map.map_degree
    a.property

lemma Hom.mapEnd₀_cls (f : X ⟶ Y) (i : X.Obj) (a) :
    (f.mapEnd₀ i a).cls = f.map a.cls := rfl

lemma QuasiFullyFaithful.mapEnd₀ {f : X ⟶ Y} (hf : QuasiFullyFaithful f) (i) :
    Function.Bijective (f.mapEnd₀ i) := by
  constructor
  · intro a b h
    apply Morita.DegreeZeroEnd.unique
    exact (hf i i).1 (congrArg Morita.DegreeZeroEnd.cls h)
  · intro a
    obtain ⟨b, k⟩ := (hf i i).2 a.cls
    exact ⟨⟨b, f.map.reflects_degree (hf i i).1 (k.symm ▸ a.gr)⟩, Morita.DegreeZeroEnd.unique k⟩

end DG.MarkedDG

namespace DG.DGCat

abbrev mapEnd₀ (f : A ⟶ B) (i : A.Obj) : End₀ A i →ₐ[ℂ] End₀ B (f.obj i) :=
  (MarkedDG.strict f).mapEnd₀ i

lemma mapEnd₀_cls (f : A ⟶ B) (i : A.Obj) (x : Morita.DegreeZeroEnd A.bundled.underlying i) :
    (mapEnd₀ f i x).cls = mapH (f.map i i) x.cls :=
  ((MarkedDG.strict f).mapEnd₀_cls i x).trans (MarkedDG.strict_map f x.cls)

lemma QuasiFullyFaithful.mapEnd₀ {f : A ⟶ B} (hf : QuasiFullyFaithful f) (i) :
    Function.Bijective (mapEnd₀ f i) :=
  MarkedDG.QuasiFullyFaithful.mapEnd₀ (f := MarkedDG.strict f) ((qff_iff_quasiFunctor f).mp hf) i

end DG.DGCat

namespace DG.BasedEnd₀

def mapMarked (f : A.marked ⟶ B.marked) (x : BasedEnd₀ A) : BasedEnd₀ B :=
  ⟨_, f.mapEnd₀ x.obj x.endo⟩

def map (f : A ⟶ B) (x : BasedEnd₀ A) : BasedEnd₀ B :=
  x.mapMarked (MarkedDG.strict f)

lemma map_obj (f : A ⟶ B) (x : BasedEnd₀ A) : (x.map f).obj = f.obj x.obj := rfl

lemma map_mk (f : A ⟶ B) (i : A.Obj) (x) :
    (mk i x).map f = mk _ (DGCat.mapEnd₀ f i x) := rfl

lemma map_cls (f : A ⟶ B) (x : BasedEnd₀ A) :
    (x.map f).cls = mapH (f.map x.obj x.obj) x.cls :=
  DGCat.mapEnd₀_cls f _ _

lemma mapMarked_one (f : A.marked ⟶ B.marked) (i : A.Obj) :
    (one i).mapMarked f = one (f.obj i) :=
  (ext_mk _).mpr (_root_.map_one (f.mapEnd₀ i))

lemma map_one (f : A ⟶ B) (i : A.Obj) :
    (one i).map f = one (f.obj i) :=
  mapMarked_one (MarkedDG.strict f) i

lemma mapMarked_eq (f : A.marked ⟶ B.marked) (x : BasedEnd₀ A)
    {y : DGCat.End₀ B (f.obj x.obj)}
    (e : f.map x.cls = y.cls) : x.mapMarked f = mk _ y :=
  (ext_mk _).mpr (Morita.DegreeZeroEnd.unique ((f.mapEnd₀_cls _ _).trans e))

attribute [local irreducible] Cochain.coh

lemma mapMarked_id (x : BasedEnd₀ A) : x.mapMarked (𝟙 _) = x :=
  mapMarked_eq (𝟙 A.marked) x (y := x.endo) (MarkedDG.id_map (X := A.marked) x.cls)

lemma mapMarked_comp (f : A.marked ⟶ B.marked) (g : B.marked ⟶ C.marked)
    (x : BasedEnd₀ A) :
    x.mapMarked (f ≫ g) = (x.mapMarked f).mapMarked g :=
  (ext_mk _).mpr (Morita.DegreeZeroEnd.unique (MarkedDG.comp_map f g x.cls))

lemma map_id (x : BasedEnd₀ A) : x.map (𝟙 _) = x := mapMarked_id x

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) (x : BasedEnd₀ A) :
    x.map (f ≫ g) = (x.map f).map g := by
  unfold map
  rw [MarkedDG.strict_comp, mapMarked_comp]

lemma cancel {f : A ⟶ B} (hf : DGCat.QuasiFullyFaithful f) {x y : BasedEnd₀ A} (e : x.obj = y.obj)
    (k : x.map f = y.map f) : x = y := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  change i = j at e
  subst j
  rw [map_mk, map_mk, ext_mk] at k
  exact (ext_mk _).mpr ((hf.mapEnd₀ i).1 k)

lemma lift {f : A ⟶ B} (hf : DGCat.QuasiFullyFaithful f) (x : BasedEnd₀ B) {i : A.Obj}
    (e : f.obj i = x.obj) :
    ∃ q, (mk i q).map f = x := by
  obtain ⟨j, x⟩ := x
  change _ = j at e
  subst j
  simp_rw [map_mk, ext_mk]
  exact (hf.mapEnd₀ i).2 x

def denominator (x : BasedEnd₀ A) : HomogeneousClass A :=
  ⟨_, _, 0, x.cls, x.endo.gr⟩

lemma map_denominator (f : A ⟶ B) (x : BasedEnd₀ A) :
    x.denominator.map f = (x.map f).denominator :=
  HomogeneousClass.ext rfl rfl rfl (heq_of_eq (x.map_cls f).symm)

lemma denominator_invertible (x : BasedEnd₀ A) :
    x.denominator.Invertible ↔ IsUnit x.endo :=
  (Morita.DegreeZeroEnd.unit_iff_invH x.endo).symm

attribute [local irreducible] OAI.CategoryTheory.BigradedDG.tensor

def pair (x : BasedEnd₀ A) (y : BasedEnd₀ B) : BasedEnd₀ (A ⊗ B) :=
  ⟨(x.obj, y.obj), MarkedDG.pair (X := A.marked) (Y := B.marked) x.cls y.cls,
      x.endo.gr.crossProduct_zero y.endo.gr⟩

lemma pair_mapMarked (f : A.marked ⟶ C.marked) (g : B.marked ⟶ D.marked)
    (x : BasedEnd₀ A) (y : BasedEnd₀ B) :
    (x.pair y).mapMarked (f ⊗ₘ g) = (x.mapMarked f).pair (y.mapMarked g) := by
  apply mapMarked_eq
  exact MarkedDG.tensor_pair f g x.cls y.cls

lemma pair_map (f : A ⟶ C) (g : B ⟶ D) (x : BasedEnd₀ A) (y : BasedEnd₀ B) :
    (x.pair y).map (f ⊗ₘ g) = (x.map f).pair (y.map g) := by
  unfold map
  rw [MarkedDG.strict_tensor]
  exact pair_mapMarked ..

lemma pair_whiskerLeft (g : B ⟶ D) (x : BasedEnd₀ A) (y : BasedEnd₀ B) :
    (x.pair y).map (A ◁ g) = x.pair (y.map g) := by
  rw [← id_tensorHom, pair_map, map_id]

lemma pair_whiskerRight (f : A ⟶ C) (x : BasedEnd₀ A) (y : BasedEnd₀ B) :
    (x.pair y).map (f ▷ B) = (x.map f).pair y := by
  rw [← tensorHom_id, pair_map, map_id]

private lemma mapMarked_eq_mk {X Y : MarkedDG} (f : X ⟶ Y) (x : BasedEnd₀ X.dgCat)
    (y : DGCat.End₀ Y.dgCat (f.obj x.obj))
    (e : f.map x.cls = y.cls) : x.mapMarked f = (mk _ y : BasedEnd₀ Y.dgCat) :=
  mapMarked_eq (A := X.dgCat) (B := Y.dgCat) f x e

lemma pair_assoc (x : BasedEnd₀ A) (y : BasedEnd₀ B) (z : BasedEnd₀ C) :
    ((x.pair y).pair z).map (α_ A B C).hom = x.pair (y.pair z) := by
  unfold map
  rw [MarkedDG.strict_assoc]
  refine mapMarked_eq_mk (α_ A.marked B.marked C.marked).hom ((x.pair y).pair z)
    (x.pair (y.pair z)).endo ?_
  exact MarkedDG.assoc_pair (X := A.marked) (Y := B.marked) (Z := C.marked) x.cls y.cls z.cls

lemma pair_swap (x : BasedEnd₀ A) (y : BasedEnd₀ B) :
    (x.pair y).map (β_ A B).hom = y.pair x := by
  unfold map
  rw [MarkedDG.strict_swap]
  have h := MarkedDG.swap_pair (X := A.marked) (Y := B.marked) x.endo.gr y.endo.gr
  rw [zero_koszulSign, one_smul] at h
  exact mapMarked_eq_mk (MarkedDG.swap A.marked B.marked).hom (x.pair y) (y.pair x).endo h

lemma pair_left (x : BasedEnd₀ A) :
    ((one ()).pair x).map (λ_ A).hom = x := by
  unfold map
  rw [MarkedDG.strict_left]
  apply mapMarked_eq
  exact MarkedDG.left_pair (X := A.marked) x.cls

lemma pair_right (x : BasedEnd₀ A) :
    (x.pair (one ())).map (ρ_ A).hom = x := by
  unfold map
  rw [MarkedDG.strict_right]
  apply mapMarked_eq
  exact MarkedDG.right_pair (X := A.marked) x.cls

lemma map_inv (e : A ≅ B) {x : BasedEnd₀ B} {y : BasedEnd₀ A}
    (h : y.map e.hom = x) : x.map e.inv = y := by
  rw [← h, ← map_comp, e.hom_inv_id, map_id]

lemma map_leftPt (i : A.Obj) (x : BasedEnd₀ B) :
    x.map (DGCat.leftPt i B) = (one i).pair x := by
  rw [DGCat.leftPt, map_comp, map_inv _ (pair_left x), pair_map, map_one, map_id]
  rfl

lemma map_rightPt (x : BasedEnd₀ A) (j : B.Obj) :
    x.map (DGCat.rightPt A j) = x.pair (one j) := by
  rw [DGCat.rightPt, map_comp, map_inv _ (pair_right x), pair_map, map_one, map_id]
  rfl

end DG.BasedEnd₀

namespace DG.DGCat

open DGCat.TensorUnit in
lemma rightPt_fst (A : DG.DGCat) (j : B.Obj) :
    rightPt A j = A.bundled.underlying.leftFactor B.bundled.underlying j := by
  refine hom_ext (fun _ => rfl) ?_
  intro i i'
  apply CochainMap.eq_of_apply_eq; intro x
  change Tensor.map (A.homComplex i i').id ((DGCat.point j).map () ())
      ((rightUnitorIso (A.homComplex i i')).inv x) = _
  rw [rightUnitor_inv]
  exact congrArg ((product (A.homComplex i i') (B.homComplex j j)).e x) (one_smul ℂ (B.unit j))

end DG.DGCat

namespace DG.BasedEnd₀
attribute [local irreducible] Cochain.coh

/-- Natural family of endomorphisms. -/
def NaturalAlong (f : A.marked ⟶ B.marked) (z : A.Obj → BasedEnd₀ B) : Prop :=
  ∃ q : ∀ i, DGCat.End₀ B (f.obj i),
    (∀ i, z i = mk _ (q i)) ∧
    ∀ ⦃i j⦄ (x : A.bundled.cohomology i j),
      (q j).cls ⋄ f.map x = f.map x ⋄ (q i).cls

lemma naturalAlong_mk (f : A.marked ⟶ B.marked) (q : ∀ i, DGCat.End₀ B (f.obj i)) :
    NaturalAlong f (fun i => mk _ (q i)) ↔
    ∀ ⦃i j⦄ (x : A.bundled.cohomology i j),
      (q j).cls ⋄ f.map x = f.map x ⋄ (q i).cls := by
  constructor
  · rintro ⟨q', e, p⟩
    simp_rw [ext_mk] at e
    rwa [funext e]
  · exact fun p => ⟨q, fun _ => rfl, p⟩

private lemma naturalAlong_comp_iff (f : A.marked ⟶ B.marked) (g : B.marked ⟶ C.marked)
    (q : ∀ i, DGCat.End₀ B (f.obj i)) :
    NaturalAlong (f ≫ g) (fun i => (mk _ (q i)).mapMarked g) ↔
    ∀ ⦃i j⦄ (x : A.bundled.cohomology i j),
      g.map ((q j).cls ⋄ f.map x) =
      g.map (f.map x ⋄ (q i).cls) := by
  change NaturalAlong _ (fun i => mk _ (g.mapEnd₀ _ (q i))) ↔ _
  refine (naturalAlong_mk (f ≫ g) _).trans ?_
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun x => ?_
  erw [MarkedDG.Hom.map_mul, MarkedDG.Hom.map_mul,
    MarkedDG.Hom.mapEnd₀_cls, MarkedDG.Hom.mapEnd₀_cls, MarkedDG.comp_map]
  rfl

lemma NaturalAlong.post {f : A.marked ⟶ B.marked} {z} (h : NaturalAlong f z)
    (g : B.marked ⟶ C.marked) :
    NaturalAlong (f ≫ g) (fun i => (z i).mapMarked g) := by
  obtain ⟨q, e, p⟩ := h
  simp_rw [e]
  rw [naturalAlong_comp_iff]
  intro _ _ _
  rw [p]

lemma naturalAlong_of_qff {g : B.marked ⟶ C.marked} (hg : MarkedDG.QuasiFullyFaithful g)
    (f : A.marked ⟶ B.marked) (q : ∀ i, DGCat.End₀ B (f.obj i))
    (h : NaturalAlong (f ≫ g) (fun i => (mk _ (q i)).mapMarked g)) :
    NaturalAlong f (fun i => mk _ (q i)) := by
  rw [naturalAlong_comp_iff] at h
  exact (naturalAlong_mk ..).mpr fun _ _ x => (hg ..).1 (h x)

private theorem naturalAlong_strict {I J : Type} {U : Morita.IndexedCategory I}
    {V : Morita.IndexedCategory J}
    (f : Morita.DGFunctor U V) (q : ∀ i, Morita.DegreeZeroEnd V (f.obj i))
    (h : ∀ i j (x : U.cohomHom i j),
      V.mul (q j).cls (mapH (f.map i j) x) =
      V.mul (mapH (f.map i j) x) (q i).cls) :
    NaturalAlong (A := U.toCategory) (B := V.toCategory) (MarkedDG.strict f)
      (fun i => mk _ (q i)) := by
  refine (naturalAlong_mk ..).mpr ?_
  intro i j x
  erw [MarkedDG.strict_map]
  exact h i j x

private theorem leftInclusion_map {I J : Type} (U : Morita.IndexedCategory I)
    (V : Morita.IndexedCategory J) (j : J) {i i'} (x : U.cohomHom i i') :
    mapH ((U.leftFactor V j).map i i') x = Morita.crossProduct x (V.one j) := by
  obtain ⟨_, _, rfl⟩ := (U.homComplex i i').surj x
  rfl

attribute [local irreducible] OAI.CategoryTheory.BigradedDG.tensor

attribute [local irreducible] Morita.IndexedCategory.one Morita.IndexedCategory.mul

private theorem naturalAlong_leftInclusion {I J : Type} (U : Morita.IndexedCategory I)
    (V : Morita.IndexedCategory J) (j : J) (t : Morita.DegreeZeroEnd V j) :
    NaturalAlong (A := U.toCategory) (B := (U ⊠ V).toCategory) (MarkedDG.strict (U.leftFactor V j))
      (fun i => mk (i, j) ⟨Morita.crossProduct (U.one i) t.cls,
            (U.one_degree i).crossProduct_zero t.gr⟩) := by
  refine naturalAlong_strict (U.leftFactor V j) (fun i => ⟨Morita.crossProduct (U.one i) t.cls,
    (U.one_degree i).crossProduct_zero t.gr⟩) ?_
  intro i i' x
  rw [leftInclusion_map]
  have l := Morita.CohomologyIso.tensor_mul (U.one i') t.cls x (V.one j) (.inl t.gr)
  have r := Morita.CohomologyIso.tensor_mul x (V.one j) (U.one i) t.cls (.inl (V.one_degree j))
  rw [Morita.id_cohomComp x, Morita.cohomComp_id t.cls] at l
  rw [Morita.cohomComp_id x, Morita.id_cohomComp t.cls] at r
  exact l.trans r.symm

lemma naturalAlong_rightPt (A : DG.DGCat) (j : B.Obj) (t : DGCat.End₀ B j) :
    NaturalAlong (MarkedDG.strict (DGCat.rightPt A j)) (fun i => (one i).pair (mk _ t)) := by
  rw [DGCat.rightPt_fst]
  exact naturalAlong_leftInclusion A.bundled.underlying B.bundled.underlying j t

lemma NaturalAlong.center {z : A.Obj → BasedEnd₀ A} (h : NaturalAlong (𝟙 A.marked) z) :
    ∃ c : A.bundled.Center, ∀ i, z i = c.markedEnd i := by
  obtain ⟨q, e, p⟩ := h
  refine ⟨.mk q ?_, e⟩
  intro i j x
  have v := p x
  erw [MarkedDG.id_map] at v
  exact v

end DG.BasedEnd₀

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open _root_.CategoryTheory Category DG OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] Cochain.coh tensor

namespace DG.BasedEnd₀

variable {A B : DG.DGCat} {x y z : BasedEnd₀ A}

def Conjugate (x y : BasedEnd₀ A) : Prop :=
  ∃ p : A.bundled.Iso x.obj y.obj, Morita.CohomologyIso.Square p p x.cls y.cls

lemma Conjugate.refl (x : BasedEnd₀ A) : Conjugate x x :=
  ⟨_, .refl _⟩

lemma Conjugate.symm : Conjugate x y → Conjugate y x :=
  fun ⟨_, h⟩ => ⟨_, h.symm⟩

lemma Conjugate.trans : Conjugate x y → Conjugate y z → Conjugate x z :=
  fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.trans k⟩

lemma Conjugate.unit (h : Conjugate x y) (u : IsUnit x.endo) : IsUnit y.endo := by
  obtain ⟨p, w⟩ := h
  have k : y.endo = p.conjugateEnd x.endo :=
    Morita.DegreeZeroEnd.unique (w.unique (p.conjugateEnd_square _))
  rw [k]
  exact u.map p.conjugateEnd

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

lemma Conjugate.mapMarked (h : Conjugate x y) (f : A.marked ⟶ B.marked) :
    Conjugate (x.mapMarked f) (y.mapMarked f) := by
  induction f using MarkedDG.induction with | named _ F =>
  obtain ⟨p, h⟩ := h
  exact ⟨_, h.map F⟩

lemma Conjugate.map (h : Conjugate x y) (f : A ⟶ B) :
    Conjugate (x.map f) (y.map f) :=
  h.mapMarked _

lemma reflect_mapMarked {f : A.marked ⟶ B.marked} (ff : MarkedDG.QuasiFullyFaithful f)
    (h : Conjugate (x.mapMarked f) (y.mapMarked f)) : Conjugate x y := by
  induction f using MarkedDG.induction with | named _ F =>
  have f' : F.FullyFaithful := ff
  obtain ⟨p, h⟩ := h
  refine ⟨p.lift f', ?_⟩
  have k : F.mapCohomology (p.lift f').val = p.val :=
    F.mapCohomology.apply_inv (f' _ _) p.val
  apply (f' x.obj y.obj).1
  erw [F.mapCohomology_mul, F.mapCohomology_mul, k]
  exact h

lemma reflect_map {f : A ⟶ B} (ff : DGCat.QuasiFullyFaithful f)
    (h : Conjugate (x.map f) (y.map f)) : Conjugate x y :=
  reflect_mapMarked (f := MarkedDG.strict f) ((DGCat.qff_iff_quasiFunctor _).mp ff) h

lemma Conjugate.inverts (h : Conjugate x y) (f : A ⟶ B)
    (k : (x.denominator.map f).Invertible) :
    (y.denominator.map f).Invertible := by
  rw [map_denominator, denominator_invertible] at k ⊢
  exact (h.map f).unit k

open ArrowUnit

variable {f g : A.marked ⟶ B.marked} {t : A.Obj → ArrowUnit B.marked.dg}

lemma conjugate_of_comparison (h : MarkedDG.Comparison f g t) (x : BasedEnd₀ A) :
    Conjugate (x.mapMarked f) (x.mapMarked g) := by
  induction f using MarkedDG.induction with | named _ F =>
  induction g using MarkedDG.induction with | named _ G =>
  obtain ⟨p, _, ⟨k⟩⟩ := MarkedDG.comparison_marked.mp h
  exact ⟨p x.obj, (k.nat x.cls).symm⟩

end DG.BasedEnd₀

namespace BigradedDG.Morita.BundledCategory.Center
variable {S T : BundledCategory}
variable (z : S.Center) (w : T.Center)

lemma markedEnd_isomorphic {i j : S} (h : S.Isomorphic i j) :
    (z.markedEnd i).Conjugate (z.markedEnd j) :=
  ⟨_, z.square h.some⟩

lemma markedEnd_spread {i} {x : BasedEnd₀ S.dgCategory} (h : x.Conjugate (z.markedEnd i)) :
    x = z.markedEnd x.obj := by
  obtain ⟨p, n⟩ := h
  exact (BasedEnd₀.ext_mk _).mpr (DegreeZeroEnd.unique (z.contra p n))

lemma markedEnd_eq {i j} {x : BasedEnd₀ S.dgCategory} (h : x.Conjugate (z.markedEnd i))
    (e : x.obj = j) :
    x = z.markedEnd j := by
  subst j
  exact z.markedEnd_spread h

private lemma mixed (i i' : S) (j j' : T)
    (a : Cohomology (tensor (S.homComplex i i') (T.homComplex j j'))) :
    (S.underlying ⊠ T.underlying).mul (i := (i, j)) (j := (i', j')) (k := (i', j'))
      (crossProduct (z.cls i') (w.cls j')) a =
      (S.underlying ⊠ T.underlying).mul (i := (i, j)) (j := (i, j)) (k := (i', j')) a
        (crossProduct (z.cls i) (w.cls j)) := by
  induction a using Kunneth.induction with
  | zero => simp
  | add a b u v =>
    rw [map_add, map_add, LinearMap.add_apply, u, v]
  | outer x y =>
    rw [CohomologyIso.tensor_mul _ _ x y (.inl (w.gr j')),
        CohomologyIso.tensor_mul x y _ _ (.inr (z.gr i)), z.nat, w.nat]

def tensorHom : (S.tensorProduct T).Center :=
  mk (fun p => ((z.markedEnd p.1).pair (w.markedEnd p.2)).endo)
    (fun {_ _} a => mixed z w _ _ _ _ a)

lemma isomorphic_l {p p' : S.tensorProduct T} (h : (S.tensorProduct T).Isomorphic p p') :
    ((z.markedEnd p.1).pair (BasedEnd₀.one (A := T.dgCategory) p.2)).Conjugate
      ((z.markedEnd p'.1).pair (BasedEnd₀.one (A := T.dgCategory) p'.2)) :=
  (z.tensorHom (1 : T.Center)).markedEnd_isomorphic h

lemma isomorphic_r {p p' : S.tensorProduct T} (h : (S.tensorProduct T).Isomorphic p p') :
    ((BasedEnd₀.one (A := S.dgCategory) p.1).pair (w.markedEnd p.2)).Conjugate
      ((BasedEnd₀.one (A := S.dgCategory) p'.1).pair (w.markedEnd p'.2)) :=
  ((1 : S.Center).tensorHom w).markedEnd_isomorphic h

end BigradedDG.Morita.BundledCategory.Center

end

end OAI.CategoryTheory
