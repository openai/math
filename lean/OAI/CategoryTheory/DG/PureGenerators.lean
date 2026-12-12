import OAI.CategoryTheory.DG.CoherentScalar
import OAI.CategoryTheory.DG.MoritaMultimap
import OAI.Geometry.Skein.CompositionSystems

/-!
Positive simple objects and binary generators detect equality of maps of marked DG categories.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace CategoryTheory.DG.MarkedDG
variable {W X Y Z : MarkedDG}

open CoherentScalar

def HasPureGenerators (X : MarkedDG) : Prop :=
  ∃ (I : Type) (s : I → X.Obj), X.model.Generates s ∧
    ∀ i j, PureDegreeZero (X.dg.homComplex (s i) (s j))

def NonnegQuantum (C : Cochain) : Prop :=
  ∀ d (x : Morita.Cohomology C), Morita.Homogeneous d x → x ≠ 0 → d.1 = 0 ∧ 0 ≤ d.2

structure PositiveSimple (X : MarkedDG) (x : X.Obj) : Prop where
  low : NonnegQuantum (X.dg.homComplex x x)
  scalar : ∀ (u : X.dg.cohomHom x x), Morita.Homogeneous 0 u → ∃ c : ℂ, u = c • X.dg.one x

section

private lemma support_tensor {C D : Cochain} (P : Degree → Prop)
    (add : ∀ d e, P d → P e → P (d+e))
    (h : ∀ d (x : Morita.Cohomology C), Morita.Homogeneous d x → x ≠ 0 → P d)
    (k : ∀ d (x : Morita.Cohomology D), Morita.Homogeneous d x → x ≠ 0 → P d) :
    ∀ d (x : Morita.Cohomology (tensor C D)), Morita.Homogeneous d x → x ≠ 0 → P d := by
  intro d x g
  refine Morita.Kunneth.fixedDegree_induction (fun x => x ≠ 0 → P d) (by simp) ?_ ?_ x g
  · intro u v _ _ hu hv ne
    by_cases z : u = 0
    · exact hv (by simpa [z] using ne)
    · exact hu z
  · rintro a b u v gu gv rfl ne
    exact add _ _ (h _ u gu (by rintro rfl; simp at ne))
      (k _ v gv (by rintro rfl; simp at ne))

lemma HasPureGenerators.tensor :
    HasPureGenerators X → HasPureGenerators Y → HasPureGenerators (X ⊗ Y) := by
  rintro ⟨_, s, g, b⟩ ⟨_, t, h, c⟩
  exact ⟨_, _, tensor_generates g h, fun _ _ =>
    support_tensor (fun d => d.1 = 0) (by intros; simp [*]) (b _ _) (c _ _)⟩

lemma PositiveSimple.tensor {x : X.Obj} {y : Y.Obj} (a : PositiveSimple X x)
    (b : PositiveSimple Y y) :
    PositiveSimple (X ⊗ Y) (x, y) where
  low :=
    support_tensor (fun d => d.1 = 0 ∧ 0 ≤ d.2)
      (fun _ _ h k => ⟨by simp [h.1, k.1], add_nonneg h.2 k.2⟩) a.low b.low
  scalar u g := by
    refine Morita.Kunneth.fixedDegree_induction
      (fun u => ∃ c : ℂ, u = c • Morita.crossProduct (X.dg.one x) (Y.dg.one y))
      ⟨0, by simp⟩ ?_ ?_ u g
    · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c+d, by rw [add_smul]⟩
    intro i j v w gv gw e
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    by_cases hw : w = 0
    · exact ⟨0, by simp [hw]⟩
    obtain ⟨f, l⟩ := a.low i v gv hv
    obtain ⟨_, m⟩ := b.low j w gw hw
    have r : (0 : ℤ) = i.2 + j.2 := congrArg Prod.snd e
    obtain rfl : i = 0 := Prod.ext f (show i.2 = 0 by omega)
    obtain rfl : j = 0 := by simpa using e.symm
    obtain ⟨c, rfl⟩ := a.scalar v gv
    obtain ⟨d, rfl⟩ := b.scalar w gw
    exact ⟨d*c, by rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]⟩

end

open DGCat.TensorUnit in
lemma positiveSimple_unit (i : (𝟙_ MarkedDG).Obj) : PositiveSimple (𝟙_ MarkedDG) i where
  low d x g ne := by
    by_cases z : d = 0
    · simp [z]
    obtain ⟨u, l, c, rfl⟩ := scalarComplex.surj_G g
    cases eq_zero_of_degree_ne_zero z l
    exact (ne (scalarComplex.cl_zero _)).elim
  scalar u _ := by
    obtain ⟨c, _, rfl⟩ := scalarComplex.surj u
    refine ⟨c, (scalarComplex.cl_congr ?_).trans (scalarComplex.cl_smul (differential_zero 1) c)⟩
    exact (mul_one (c : ℂ)).symm

lemma NonnegQuantum.pureDegreeZero {C : Cochain} (h : NonnegQuantum C) : PureDegreeZero C :=
  fun d x g n => (h d x g n).1

lemma hasPureGenerators_unit : HasPureGenerators (𝟙_ MarkedDG) :=
  ⟨_, id, fun _ h => h, by rintro ⟨⟩ ⟨⟩; exact (positiveSimple_unit ()).low.pureDegreeZero⟩

private lemma support_iff {C D : Cochain} (P : Degree → Prop)
    (f : Morita.CohomologyMap C D) (b : Function.Bijective f) :
    (∀ d (x : Morita.Cohomology C), Morita.Homogeneous d x → x ≠ 0 → P d) ↔
      (∀ d (x : Morita.Cohomology D), Morita.Homogeneous d x → x ≠ 0 → P d) := by
  constructor <;> intro h d x g n
  · obtain ⟨u, rfl⟩ := b.surjective x
    exact h _ _ (f.reflects_degree b.injective g) (fun z => n (by rw [z, map_zero]))
  · exact h _ _ (f.map_degree g) (fun z => n (b.injective (by rw [z, map_zero])))

lemma positiveSimple_equiv {i : X.Obj} {j : Y.Obj}
    (f : Morita.CohomologyMap (X.dg.homComplex i i) (Y.dg.homComplex j j))
      (b : Function.Bijective f)
    (e : f (X.dg.one i) = Y.dg.one j) :
    PositiveSimple X i ↔ PositiveSimple Y j := by
  have l : NonnegQuantum (X.dg.homComplex i i) ↔ NonnegQuantum (Y.dg.homComplex j j) :=
    support_iff _ f b
  constructor
  · intro h
    refine ⟨l.mp h.low, fun y g => ?_⟩
    obtain ⟨x, rfl⟩ := b.surjective y
    obtain ⟨c, rfl⟩ := h.scalar x (f.reflects_degree b.injective g)
    exact ⟨c, by rw [map_smul, e]⟩
  · intro h
    refine ⟨l.mpr h.low, fun x g => ?_⟩
    obtain ⟨c, p⟩ := h.scalar (f x) (f.map_degree g)
    exact ⟨c, b.injective (by rw [map_smul, e, p])⟩

lemma QuasiFullyFaithful.positiveSimple {f : X ⟶ Y} (h : QuasiFullyFaithful f) (i : X.Obj) :
    PositiveSimple Y (f.obj i) ↔ PositiveSimple X i :=
  (positiveSimple_equiv f.map (h _ _) (f.map_one i)).symm

lemma pureDegreeZero_equiv {C D : Cochain} (f : Morita.CohomologyMap C D)
    (b : Function.Bijective f) :
    PureDegreeZero C ↔ PureDegreeZero D :=
  support_iff _ f b

lemma QuasiFullyFaithful.pureDegreeZero {f : X ⟶ Y} (h : QuasiFullyFaithful f) (i j : X.Obj) :
    PureDegreeZero (Y.dg.homComplex (f.obj i) (f.obj j)) ↔ PureDegreeZero (X.dg.homComplex i j) :=
  (pureDegreeZero_equiv f.map (h _ _)).symm

/-- Isomorphic labels. -/
def IsoObj (i j : X.Obj) : Prop := CohomologyCat.IsoObj (X := X.cohomologyObj) i j

namespace IsoObj
variable {i j k : X.Obj} {a b : Y.Obj}

lemma refl (i : X.Obj) : IsoObj i i :=
  CohomologyCat.IsoObj.refl _

lemma trans : IsoObj i j → IsoObj j k → IsoObj i k :=
  CohomologyCat.IsoObj.trans

lemma symm : IsoObj i j → IsoObj j i :=
  CohomologyCat.IsoObj.symm

lemma map (h : IsoObj i j) (f : X ⟶ Y) :
    IsoObj (f.obj i) (f.obj j) :=
  CohomologyCat.IsoObj.map h f.cohomology

lemma pair : IsoObj i j → IsoObj a b → IsoObj (X := X⊗Y) (i, a) (j, b) :=
  CohomologyCat.IsoObj.pair

lemma positiveSimple (h : IsoObj i j) : PositiveSimple X i → PositiveSimple X j := by
  classical
  let g := fun k => if k = i then j else k
  have t (k) : IsoObj k (g k) := by
    unfold g; split
    · subst k; exact h
    · exact .refl k
  choose p hp using t
  have r := ((𝟙 X : X ⟶ X).comparison_shift g p hp).qff (qff_id _)
  have e := (r.positiveSimple i).mpr
  rw [Hom.shift_obj, show g i = j by simp [g]] at e
  exact e

end IsoObj

lemma QuasiFullyFaithful.isoObj {f : X ⟶ Y} (h : QuasiFullyFaithful f) (i j : X.Obj) :
    IsoObj (f.obj i) (f.obj j) ↔ IsoObj i j :=
  CohomologyCat.QuasiFullyFaithful.isoObj_iff ((cohomology_qff_iff _).mpr h) i j

lemma DKEquivalence.essentiallySurjective {f : X ⟶ Y} (h : DKEquivalence f) (a : Y.Obj) :
    ∃ i, IsoObj (f.obj i) a :=
  let ⟨i, p⟩ := h.cover a; ⟨i, IsoObj.symm p⟩

lemma Morita.hasPureGenerators {f : X ⟶ Y} (m : MarkedDG.Morita f) :
    HasPureGenerators X → HasPureGenerators Y :=
  fun ⟨I, s, g, b⟩ =>
    ⟨I, _, g.transOp f.modelOp m.generates, fun i j => (m.qff.pureDegreeZero (s i) (s j)).mpr
        (b i j)⟩

lemma DKEquivalence.hasPureGenerators {f : X ⟶ Y} (h : DKEquivalence f) :
    HasPureGenerators Y ↔ HasPureGenerators X :=
  ⟨let ⟨_, _, e⟩ := h.invert
   (h.of_comp_left (e.symm.dk (dk_of_iso _))).morita.hasPureGenerators,
   h.morita.hasPureGenerators⟩

open ArrowMonoid ArrowUnit

/-- A path from identity to f preserving the actual comparisons on a generating family. -/
structure BasedComparison {X : MarkedDG} (f : X ⟶ X) where
  cohomology_id : f.cohomology = 𝟙 _
  tag : X.Obj → ArrowUnit X.dg
  comparison : Comparison (𝟙 _) f tag
  basedOnGenerators : ∃ (I : Type) (s : I → X.Obj), X.model.Generates s ∧ ∀ a, tag (s a) = 1

lemma HasPureGenerators.basedComparison (h : HasPureGenerators X) {f : X ⟶ X}
    (e : f.cohomology = 𝟙 _) :
    Nonempty (BasedComparison f) := by
  obtain ⟨I, s, g, b⟩ := h
  have v := CohomologyCat.comparison_one.mpr ((id_cohomology X).trans e.symm)
  obtain ⟨p, t⟩ := v.as_iso
  rw [← t, CohomologyCat.comparison_ofIso] at v
  have d (i) : f.obj i = i := congrArg (fun k => k.obj i) e
  obtain ⟨q, ⟨w, r⟩, _⟩ := comparison_pure Height.cohomological (𝟙 X) f g
    (fun i j => (b i j).line.below)
    (fun i j => by rw [d]; exact (b i j).line.above)
    (fun i => p (s i))
    (fun i j x => (v (s i) (s j) x).eqn.symm)
  exact ⟨⟨e, q, w, I, s, g, fun i => (r i).trans (congrFun t _)⟩⟩

namespace BasedComparison
variable {f : X ⟶ X} (d : BasedComparison f)

lemma cohomology :
    CohomologyCat.Comparison (𝟙 X.cohomologyObj) (𝟙 X.cohomologyObj) d.tag := by
  have h := d.comparison.cohomology
  rwa [d.cohomology_id, id_cohomology] at h

/-- If a defect is scalar at a label, it is identity there. -/
lemma one_of_scalar (i : X.Obj) (c : ℂ)
    (e : (d.tag i : ArrowMonoid X.dg) = ArrowMonoid.tag (c • X.dg.one i)) :
    d.tag i = 1 := by
  apply Units.ext
  rw [e, Units.val_one, ← ArrowMonoid.tag_one i]
  apply congrArg
  by_cases r : c = 1
  · rw [r, one_smul]
  obtain ⟨I, s, g, t⟩ := d.basedOnGenerators
  have zero (a : I) (u : X.dg.cohomHom (s a) i) : u = 0 := by
    have n := d.cohomology.natural (represents_tag u)
    rw [CohomologyCat.id_monoidMap, t, Units.val_one, one_mul, e, ← tag_mul] at n
    have k : u = c • u := by
      nth_rw 1 [tag_inj n]
      rw [map_smul, LinearMap.smul_apply, Morita.id_cohomComp]
    exact (smul_eq_zero.mp (show (c-1) • u = 0 by rw [sub_smul, one_smul, ← k, sub_self])
      ).resolve_left (sub_ne_zero.mpr r)
  exact (g (X.model.yoneda i) (fun a => ⟨fun u v => (zero a u).trans (zero a v).symm⟩) i).allEq _ _

lemma at_positiveSimple {i : X.Obj} (b : PositiveSimple X i) : d.tag i = 1 := by
  obtain ⟨p, t⟩ := d.cohomology.representsIso i
  obtain ⟨c, w⟩ := b.scalar p.val p.degree
  exact d.one_of_scalar i c (by rw [← t, val_ofIso, w])

lemma move {i j : X.Obj} (h : IsoObj i j) (e : d.tag i = 1) :
    d.tag j = 1 := by
  obtain ⟨p, s⟩ := h

  have n := d.cohomology.natural_arrowUnit s
  rw [e, CohomologyCat.id_arrowUnit] at n
  exact mul_left_cancel (n.symm.trans ((one_mul p).trans (mul_one p).symm))

/-- Product test for identity of defects. -/
lemma product
    {f : X ⟶ X} {g : Y ⟶ Y} {h : Z ⟶ Z}
    (a : BasedComparison f) (b : BasedComparison g) (d : BasedComparison h)
    {m : X ⊗ Y ⟶ Z} (op : CoherentScalar m)
    (square : m ≫ h = (f ⊗ₘ g) ≫ m)
    {i : X.Obj} {j : Y.Obj} (ei : a.tag i = 1) (ej : b.tag j = 1) :
    d.tag (m.obj (i, j)) = 1 := by
  have p := d.comparison.pre m
  rw [comp_id, square] at p
  have q := (a.comparison.tensor b.comparison).post m
  rw [id_tensorHom_id, id_comp] at q
  obtain ⟨c, t⟩ := op.scalar_loop (p.trans q.symm)
  specialize t (i, j)
  apply d.one_of_scalar _ c
  simpa only [Pi.mul_apply, Pi.inv_apply, ei, ej, tensorCode_one, map_one, inv_one, mul_one] using t

lemma eq_id (e : ∀ i, d.tag i = 1) : f = 𝟙 X :=
  (comparison_one.mp (d.comparison.congr e)).symm

end BasedComparison

lemma coherentEnd_point {x : X.Obj} (b : PureDegreeZero (X.dg.homComplex x x)) :
    CoherentEnd (X.point x) := by
  obtain ⟨_, _, g, k⟩ := hasPureGenerators_unit
  exact coherentEnd_pure Height.cohomological _ g
    (fun i j => (k i j).line.below)
    (fun _ _ => b.line.above)

end CategoryTheory.DG.MarkedDG

namespace CategoryTheory.DG.MarkedDG
open MarkedDG

variable {I : Type*}

structure GenerationCriterion (C : I → MarkedDG) where
  BinaryGenerator {i j k} : (C i ⊗ C j ⟶ C k) → Prop
  pureGenerators (i) : HasPureGenerators (C i)
  coherentScalar {i j k} {m : C i ⊗ C j ⟶ C k} : BinaryGenerator m → CoherentScalar m
  total (P : ∀ i, (C i).Obj → Prop) :
    (∀ i x, PositiveSimple _ x → P i x) →
    (∀ i x y, IsoObj x y → P i x → P i y) →
    (∀ i j k (m : C i ⊗ C j ⟶ C k), BinaryGenerator m →
      ∀ x y, P i x → P j y → P k (m.obj (x, y))) →
    ∀ i x, P i x

variable {C D : I → MarkedDG}

lemma GenerationCriterion.rigid (d : GenerationCriterion C)
    {f : ∀ i, C i ⟶ C i} (e : ∀ i, (f i).cohomology = 𝟙 _)
    (sq : ∀ i j k (m : C i ⊗ C j ⟶ C k), d.BinaryGenerator m →
      m ≫ f k = (f i ⊗ₘ f j) ≫ m) (i : I) :
    f i = 𝟙 _ := by
  let w (i) := Classical.choice ((d.pureGenerators i).basedComparison (e i))
  exact (w i).eq_id (d.total (fun j x => (w j).tag x = 1)
    (fun j _ => (w j).at_positiveSimple)
    (fun j _ _ => (w j).move)
    (fun i j k m b _ _ =>
      (w i).product (w j) (w k) (d.coherentScalar b) (sq _ _ _ _ b))
    i)

/-- Two enhancements preserving the chosen operations agree if one is fully faithful. -/
theorem GenerationCriterion.unique (d : GenerationCriterion C)
    {f g : ∀ i, C i ⟶ D i} (e : ∀ i, (f i).cohomology = (g i).cohomology)
    (ff : ∀ i, QuasiFullyFaithful (f i))
    (sq : ∀ i j k (m : C i ⊗ C j ⟶ C k), d.BinaryGenerator m →
      ∃ n : D i ⊗ D j ⟶ D k,
        m ≫ f k = (f i ⊗ₘ f j) ≫ n ∧
        m ≫ g k = (g i ⊗ₘ g j) ≫ n)
    (i : I) :
    f i = g i := by
  choose h t s using fun j =>
    (ff j).cohomology_lift ((e j).symm.trans (id_comp _).symm)
  rw [← s i, d.rigid t, id_comp]
  intro i j k m b
  obtain ⟨n, f', g'⟩ := sq _ _ _ m b
  apply (ff k).cancel
  · have u (i x) : (h i).obj x = x := congrArg (fun k => k.obj x) (t i)
    rintro ⟨x, y⟩
    change (h k).obj (m.obj (x, y)) = m.obj ((h i).obj x, (h j).obj y)
    rw [u, u, u]
  · rw [Category.assoc, s, g', Category.assoc, f',
      ← Category.assoc, tensorHom_comp_tensorHom, s, s]

end CategoryTheory.DG.MarkedDG

open OAI.CategoryTheory.DG.MarkedDG

structure CategoryTheory.DG.MarkedDG.MapClass where
  Special {X Y : MarkedDG} : (X ⟶ Y) → Prop
  coherentScalar {X Y : MarkedDG} {f : X ⟶ Y} : Special f → CoherentScalar f
  unit : Special (𝟙 (𝟙_ MarkedDG))
  tensor {X Y U V : MarkedDG} {f : X ⟶ Y} {g : U ⟶ V} :
    Special f → Special g → Special (f ⊗ₘ g)
  pre {X Y Z : MarkedDG} {f : X ⟶ Y} {g : Y ⟶ Z} :
    DKEquivalence f → Special g → Special (f ≫ g)
  reflect {X Y Z : MarkedDG} {f : X ⟶ Y} {g : Y ⟶ Z} :
    Special (f ≫ g) → QuasiFullyFaithful g → Special f
  equivalentArrows {X Y : MarkedDG} {f g : X ⟶ Y} :
    EquivalentArrows f g → Special f → Special g

variable {X Y Z : MarkedDG}

lemma CategoryTheory.DG.MarkedDG.MapClass.post (P : MapClass) {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : P.Special f) (d : DKEquivalence g) : P.Special (f ≫ g) := by
  obtain ⟨k, a, _⟩ := d.invert
  refine P.reflect ?_ (d.of_comp_right (a.symm.dk (dk_of_iso _))).qff
  rw [Category.assoc]
  exact P.equivalentArrows (a.symm.pre _) (by rwa [comp_id])

structure CategoryTheory.DG.MarkedDG.Admissibility (P : MapClass) (X : MarkedDG) where
  Admissible {Y : MarkedDG} : (Y ⟶ X) → Prop
  special {Y : MarkedDG} {f : Y ⟶ X} : Admissible f → P.Special f
  dk {Y : MarkedDG} {f : Y ⟶ X} : DKEquivalence f → Admissible f
  pre {Y Z : MarkedDG} {f : Y ⟶ Z} {g : Z ⟶ X} :
    DKEquivalence f → Admissible g → Admissible (f ≫ g)
  equivalentArrows {Y : MarkedDG} {f g : Y ⟶ X} : EquivalentArrows f g → Admissible f → Admissible g

variable {P : MapClass}

def CategoryTheory.DG.MarkedDG.Admissibility.pull {p : X ⟶ Y} (b : Admissibility P Y)
    (d : DKEquivalence p) :
    Admissibility P X where
  Admissible f := b.Admissible (f ≫ p)
  special h := P.reflect (b.special h) d.qff
  dk t := b.dk (t.comp d)
  pre a h := by rw [Category.assoc]; exact b.pre a h
  equivalentArrows e := b.equivalentArrows (e.post _)

end

end OAI
