import OAI.CategoryTheory.DG.MoritaMultimap
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
A weight records whether a cohomology arrow may have nonzero homological degree. Total weight at
most one eliminates the sign from permuting tensor factors.
-/

/-! External tensor on arbitrary arrows in H of `MarkedDG` is not symmetric. -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open BigradedDG.Morita.BundledCategory BigradedDG.Morita.BundledCategory.Multimap

attribute [local irreducible] Cochain.coh BigradedDG.tensor

namespace WeightedArrow

variable {X Y : MarkedDG} {i j k : X.Obj} {u v w : Y.Obj}

private lemma trivial_cross (d : ℤ) (e : Degree) : koszulSign (0, d) e = 1 := by simp [koszulSign]

lemma pair_mul (a : X.dg.cohomHom j k) (b : X.dg.cohomHom i j) (c : Y.dg.cohomHom v w)
    (d : Y.dg.cohomHom u v)
    (g : HomologicalZero c ∨ HomologicalZero b) :
    MarkedDG.pair (a ⋄ b) (c ⋄ d) = MarkedDG.pair a c ⋄ MarkedDG.pair b d := by
  rcases g with ⟨n,g⟩ | ⟨n,g⟩
  · induction b using (X.dg.homComplex i j).coh.cx.toGrading.induction with
    | A _ _ h k => simpa [MarkedDG.pair, MarkedDG.tensorClass] using congrArg₂ (·+·) h k
    | H _ _ h =>
      have e := Morita.Kunneth.tensor_mul a g h d
      rw [trivial_cross, one_smul] at e
      exact e.symm
  · induction c using (Y.dg.homComplex v w).coh.cx.toGrading.induction with
    | A _ _ h k => simpa [MarkedDG.pair, MarkedDG.tensorClass] using congrArg₂ (·+·) h k
    | H _ _ h =>
      have e := Morita.Kunneth.tensor_mul a h g d
      rw [koszulSign_comm, trivial_cross, one_smul] at e
      exact e.symm

lemma pair_flip (a : X.dg.cohomHom i j) (b : Y.dg.cohomHom u v) (g : HomologicalZero a ∨
      HomologicalZero b) :
    (MarkedDG.swap X Y).hom.map (MarkedDG.pair a b) = MarkedDG.pair b a := by
  rcases g with ⟨n,g⟩ | ⟨n,g⟩
  · induction b using (Y.dg.homComplex u v).coh.cx.toGrading.induction with
    | A _ _ h k => simpa [MarkedDG.pair, MarkedDG.tensorClass] using congrArg₂ (·+·) h k
    | H _ _ h => rw [MarkedDG.swap_pair g h, trivial_cross, one_smul]
  · induction a using (X.dg.homComplex i j).coh.cx.toGrading.induction with
    | A _ _ h k => simpa [MarkedDG.pair, MarkedDG.tensorClass] using congrArg₂ (·+·) h k
    | H _ _ h => rw [MarkedDG.swap_pair h g, koszulSign_comm, trivial_cross, one_smul]

end WeightedArrow

structure WeightedArrow (X : MarkedDG) where
  weight : ℕ
  line : weight ≤ 1 → X.model.BundledHom
  homDegreeZero (h) (z : weight = 0) : HomologicalZero (line h).val

namespace WeightedArrow
variable {X Y : MarkedDG}

lemma ext (p q : WeightedArrow X) (h : p.weight = q.weight)
    (k : ∀ hp hq, p.line hp = q.line hq) : p = q := by
  rcases p with ⟨a, x, z⟩; rcases q with ⟨b, y, w⟩
  cases show a = b from h
  cases show x = y from funext (fun ha => k ha ha)
  rfl

abbrev ofArrow (a : X.model.BundledHom) : WeightedArrow X :=
  ⟨1, fun _ => a, fun _ e => (Nat.noConfusion e)⟩

abbrev id (x : X.Obj) : WeightedArrow X :=
  ⟨0, fun _ => BundledHom.id x, fun _ _ => ⟨0, X.dg.one_degree x⟩⟩

abbrev send (f : X ⟶ Y) (a : X.model.BundledHom) : Y.model.BundledHom :=
  BundledHom.ofHom (f.map a.val)

abbrev tensorArrows (a : X.model.BundledHom) (b : Y.model.BundledHom) : (X ⊗ Y).model.BundledHom :=
  BundledHom.ofHom (MarkedDG.pair a.val b.val)

abbrev map (f : X ⟶ Y) (p : WeightedArrow X) : WeightedArrow Y where
  weight := p.weight
  line h := send f (p.line h)
  homDegreeZero h z := by
    obtain ⟨d, g⟩ := p.homDegreeZero h z
    exact ⟨d, f.map.map_degree g⟩

abbrev pair (p : WeightedArrow X) (q : WeightedArrow Y) : WeightedArrow (X ⊗ Y) where
  weight := p.weight + q.weight
  line _ := tensorArrows (p.line (by omega)) (q.line (by omega))
  homDegreeZero h z := by
    obtain ⟨d, g⟩ := p.homDegreeZero (by omega) (by omega)
    obtain ⟨e, k⟩ := q.homDegreeZero (by omega) (by omega)
    exact ⟨d+e, g.crossProduct k⟩

abbrev laxLabels : LaxLabels.{0} MarkedDG where
  obj := WeightedArrow
  map := map
  map_id _ := ext _ _ rfl (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.id_map _))
  map_comp _ _ _ := ext _ _ rfl (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.comp_map ..))
  unit := id ()
  pair := pair
  map_tensor _ _ _ _ :=
    ext _ _ rfl (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.tensor_pair ..))
  assoc _ _ _ := ext _ _ (add_assoc ..)
    (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.assoc_pair ..))
  left _ := ext _ _ (zero_add _) (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.left_pair _))
  right _ := ext _ _ (add_zero _) (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.right_pair _))
  flip p q := by
    refine ext _ _ (add_comm ..) fun hp hq => ?_
    change p.weight + q.weight ≤ 1 at hp
    let a := p.line (by omega)
    let b := q.line (by omega)
    have g : HomologicalZero a.val ∨ HomologicalZero b.val := by
      rcases show p.weight = 0 ∨ q.weight = 0 by omega with z | z
      · exact .inl (p.homDegreeZero _ z)
      · exact .inr (q.homDegreeZero _ z)
    exact congrArg BundledHom.ofHom (pair_flip _ _ g)

def Represents (p : WeightedArrow X) (a : X.model.BundledHom) : Prop :=
  ∃ h, p.line h = a

lemma Represents.unique {p : WeightedArrow X} {a b} (h : p.Represents a) (k : p.Represents b) :
    a = b :=
  let ⟨_, e⟩ := h
  let ⟨_, g⟩ := k
  e.symm.trans g

lemma Represents.map {p : WeightedArrow X} {a} (h : p.Represents a) (f : X ⟶ Y) :
    (map f p).Represents (send f a) := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l, rfl⟩

lemma Represents.pair {p : WeightedArrow X} {r : WeightedArrow Y} {a b}
    (h : p.Represents a) (k : r.Represents b) (l : p.weight + r.weight ≤ 1) :
    (pair p r).Represents (tensorArrows a b) := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  exact ⟨l, rfl⟩

lemma labelOfObj_eq (x : X.Obj) : laxLabels.labelOfObj x = id x :=
  ext _ _ rfl (fun _ _ => congrArg BundledHom.ofHom (MarkedDG.Hom.map_one _ _))

lemma labelOfObj_represents (x : X.Obj) :
    Represents (laxLabels.labelOfObj x) (BundledHom.id x) := by
  rw [labelOfObj_eq]; exact ⟨Nat.zero_le _, rfl⟩

end WeightedArrow

namespace WeightedArrow
variable {I : Type} [Finite I] {X : I → MarkedDG} {Y Z : MarkedDG}

lemma pair_evalLabels (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (r : SupportedMap (IndexedTensor.choose X).diagram Z) d (p : ∀ i, WeightedArrow (X i)) :
    (q.pair r d).evalLabels laxLabels p = pair (q.evalLabels laxLabels p)
      (r.evalLabels laxLabels p) :=
  SupportedMap.pair_eval ..

lemma weight_evalLabels (q : SupportedMap (IndexedTensor.choose X).diagram Y)
    (p : ∀ i, WeightedArrow (X i)) :
    weight (q.evalLabels laxLabels p) = ∑ᶠ i ∈ q.support, (p i).weight := by
  induction q using Multimap.induction with
  | slot => rw [SupportedMap.var_evalLabels, show ((IndexedTensor.choose X).var _).support = {_} from rfl,
      finsum_mem_singleton]
  | neutral =>
    rw [SupportedMap.evalLabels, SupportedMap.unit_eval, SupportedMap.unit_support,
        finsum_mem_empty]
  | pair q r d h k =>
    rw [pair_evalLabels, SupportedMap.pair_support, finsum_mem_union d (Set.toFinite _)
        (Set.toFinite _),
      ← h, ← k]
  | post q f h =>
    rw [SupportedMap.post_evalLabels, SupportedMap.post_support, ← h]

lemma weight_eval (q : DG.Multimap X Y) (p : ∀ i, WeightedArrow (X i)) :
    weight (q.eval laxLabels p) = ∑ᶠ i, (p i).weight :=
  (weight_evalLabels q.supportedMap p).trans (finsum_mem_univ _)

def CompatibleOnSupport (q : SupportedMap (IndexedTensor.choose X).diagram Y) {f}
    (s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f) : Prop :=
  ∀ {x y : ∀ i, (X i).model} (a : ∀ i, (X i).model.cohomology (x i) (y i))
    (p : ∀ i, WeightedArrow (X i)), weight (q.evalLabels laxLabels p) ≤ 1 →
    (∀ i, (p i).Represents (BundledHom.ofHom (a i))) →
    Represents (q.evalLabels laxLabels p) (BundledHom.ofHom (s.map a))

lemma CompatibleOnSupport.labelOfObj {q : SupportedMap (IndexedTensor.choose X).diagram Y} {f}
    {s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f}
    (k : CompatibleOnSupport q s) (x : ∀ i, (X i).model) :
    BundledHom.ofHom (s.map (fun i => (X i).model.one (x i))) =
      BundledHom.id (q.evalLabels MarkedDG.objectLabels x) := by
  have h := k (fun i => (X i).model.one (x i)) (fun i => laxLabels.labelOfObj (x i))
  rw [q.evalLabels_constObj] at h
  exact (h (Nat.zero_le _) (fun i => labelOfObj_represents _)).unique (labelOfObj_represents _)

lemma CompatibleOnSupport.obj {q : SupportedMap (IndexedTensor.choose X).diagram Y} {f}
    {s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f}
    (k : CompatibleOnSupport q s) :
    f = q.evalLabels MarkedDG.objectLabels :=
  funext (fun x => congrArg BundledHom.src (k.labelOfObj x))

structure GradedOnSupport (q : SupportedMap (IndexedTensor.choose X).diagram Y) {f}
    (s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f) : Prop where
  compatibleOnSupport : CompatibleOnSupport q s
  gr {x y : ∀ i, (X i).model} (a : ∀ i, (X i).model.cohomology (x i) (y i))
      (d : I → Degree) (hd : ∀ i, Morita.Homogeneous (d i) (a i)) :
    Morita.Homogeneous (∑ᶠ i ∈ q.support, d i) (s.map a)
  homDegreeZero {x y : ∀ i, (X i).model} (a : ∀ i, (X i).model.cohomology (x i) (y i))
      (ha : ∀ i ∈ q.support, HomologicalZero (a i)) :
    HomologicalZero (s.map a)
  mul {x y z : ∀ i, (X i).model}
      (a : ∀ i, (X i).model.cohomology (y i) (z i)) (b : ∀ i, (X i).model.cohomology (x i) (y i))
      (h : CommonActive a b) :
    s.map (fun i => a i ⋄ b i) = s.map a ⋄ s.map b

private lemma gradedOnSupport_exists (q : SupportedMap (IndexedTensor.choose X).diagram Y) :
    ∃ f, ∃ s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f,
      GradedOnSupport q s := by
  induction q using Multimap.induction with
  | slot i =>
    refine ⟨_, .proj _ i, ?_, ?_, ?_, fun _ _ _ => rfl⟩
    · intro _ _ a p l t
      rw [SupportedMap.var_evalLabels]
      exact t i
    · intro _ _ a d g
      rw [show ((IndexedTensor.choose X).var i).support = {i} from rfl, finsum_mem_singleton]
      exact g i
    · exact fun a h => h i (Set.mem_singleton i)
  | neutral =>
    refine ⟨fun _ => (), ⟨fun _ => Morita.scalarAlgebra.one ()⟩, ?_, ?_, ?_, ?_⟩
    · intro _ _ a p l t
      rw [SupportedMap.evalLabels, SupportedMap.unit_eval]
      exact ⟨Nat.zero_le _, rfl⟩
    · intro _ _ a d g
      rw [SupportedMap.unit_support, finsum_mem_empty]
      exact Morita.scalarAlgebra.one_degree ()
    · exact fun _ _ => ⟨0, Morita.scalarAlgebra.one_degree ()⟩
    · exact fun _ _ _ => (Morita.id_cohomComp (Morita.scalarAlgebra.one ())).symm
  | pair q r d h k =>
    obtain ⟨f, s, h⟩ := h
    obtain ⟨g, t, k⟩ := k
    refine ⟨fun x => (f x, g x), ⟨fun a => MarkedDG.pair (s.map a) (t.map a)⟩,
      ?_, ?_, ?_, ?_⟩
    · intro _ _ a p l tell
      rw [pair_evalLabels] at l ⊢
      change weight (q.evalLabels laxLabels p) + weight (r.evalLabels laxLabels p) ≤ 1 at l
      have v :=
        (h.compatibleOnSupport a p (by omega) tell).pair (k.compatibleOnSupport a p (by omega) tell)
          l
      exact v
    · intro _ _ a e hd
      rw [SupportedMap.pair_support, finsum_mem_union d (Set.toFinite _) (Set.toFinite _)]
      exact (h.gr a e hd).crossProduct (k.gr a e hd)
    · intro _ _ a ha
      obtain ⟨e, y⟩ := h.homDegreeZero a (fun i hi => ha i (.inl hi))
      obtain ⟨j, z⟩ := k.homDegreeZero a (fun i hi => ha i (.inr hi))
      exact ⟨e+j, y.crossProduct z⟩
    · intro _ _ _ a b c
      dsimp only
      rw [h.mul a b c, k.mul a b c]
      apply pair_mul
      by_cases v : ∀ i ∈ r.support, HomologicalZero (a i)
      · exact .inl (k.homDegreeZero _ v)
      right
      apply h.homDegreeZero
      push Not at v
      obtain ⟨j, hj, z⟩ := v
      intro i hi
      by_contra w
      have : i = j := c (fun t => w t.2) (fun t => z t.1)
      exact Set.disjoint_left.mp d hi (this.symm ▸ hj)
  | post q g h =>
    obtain ⟨f, s, h⟩ := h
    refine ⟨fun x => g.obj (f x), ⟨fun a => g.map (s.map a)⟩, ?_, ?_, ?_, ?_⟩
    · intro _ _ a p l t
      rw [SupportedMap.post_evalLabels] at l ⊢
      have v := (h.compatibleOnSupport a p l t).map g
      exact v
    · exact fun a d hd => g.map.map_degree (h.gr a d hd)
    · intro _ _ a ha
      obtain ⟨e, y⟩ := h.homDegreeZero a ha
      exact ⟨e, g.map.map_degree y⟩
    · intro _ _ _ a b c
      dsimp only
      rw [h.mul a b c]
      exact g.map_mul _ _

lemma gradedOnSupport_multimap (q : DG.Multimap X Y) :
    ∃ s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model q.obj,
      GradedOnSupport q.supportedMap s := by
  obtain ⟨f, s, h⟩ := gradedOnSupport_exists q.supportedMap
  rw [← show f = q.obj from CompatibleOnSupport.obj h.compatibleOnSupport]
  exact ⟨s, h⟩

end WeightedArrow
namespace Multimap

open WeightedArrow

variable {I : Type} [Finite I] {X T : I → MarkedDG} {Y Z : MarkedDG}

def mapOnHom (q : DG.Multimap X Y) :
    Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model q.obj :=
  (gradedOnSupport_multimap q).choose

lemma gradedOnSupport (q : DG.Multimap X Y) : GradedOnSupport q.supportedMap q.mapOnHom :=
  (gradedOnSupport_multimap q).choose_spec

structure CompatibleEvaluation (q : DG.Multimap X Y) {f}
    (s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f) : Prop where
  eval_spec {x y : ∀ i, (X i).model} (a : ∀ i, (X i).model.cohomology (x i) (y i))
    (p : ∀ i, WeightedArrow (X i)) (l : weight (q.eval laxLabels p) ≤ 1)
    (t : ∀ i, (p i).Represents (BundledHom.ofHom (a i))) :
    Represents (q.eval laxLabels p) (BundledHom.ofHom (s.map a))

lemma compatibleEvaluation (q : DG.Multimap X Y) : q.CompatibleEvaluation q.mapOnHom :=
  ⟨q.gradedOnSupport.compatibleOnSupport⟩

lemma compatibleEvaluation_var [Subsingleton I] (i : I) :
    (var X i).CompatibleEvaluation (.proj _ i) := by
  constructor
  intro _ _ a p l t
  rw [var_eval]
  exact t i

namespace CompatibleEvaluation

variable {q : DG.Multimap X Y} {f} {s : Morita.BundledCategory.Multimap
    (fun i => (X i).model) Y.model f}

lemma compatibleOnSupport (k : q.CompatibleEvaluation s) : CompatibleOnSupport q.supportedMap s :=
  k.eval_spec

lemma obj (k : q.CompatibleEvaluation s) : f = q.obj :=
  CompatibleOnSupport.obj k.compatibleOnSupport

lemma post (k : q.CompatibleEvaluation s) (g : Y.model ⥤ₕ Z.model) :
    (q.post g.marked).CompatibleEvaluation (s.post g) := by
  constructor
  intro _ _ a p l t
  rw [post_eval] at l ⊢
  have v := (k.eval_spec a p l t).map g.marked
  exact v

lemma pre (k : q.CompatibleEvaluation s) (g : ∀ i, (T i).model ⥤ₕ (X i).model) :
    (q.pre (fun i => (g i).marked)).CompatibleEvaluation (s.pre g) := by
  constructor
  intro _ _ a p l t
  rw [pre_eval] at l ⊢
  apply k.eval_spec (fun i => (g i).mapCohomology (a i)) _ l
  intro i
  have v := (t i).map (g i).marked
  exact v

private lemma each (f : I → ℕ) (i : I) : f i ≤ ∑ᶠ j, f j := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma subst (k : q.CompatibleEvaluation s)
    {K : Type} [Finite K] {D : K → MarkedDG} {L : I → Type} [∀ i, Finite (L i)]
    (r : ∀ i, L i → K) (h : Split r)
    {u : ∀ i, DG.Multimap (fun j => D (r i j)) (X i)}
    {g : ∀ i, (∀ j, (D (r i j)).model) → (X i).model}
    {v : ∀ i, Morita.BundledCategory.Multimap (fun j => (D (r i j)).model) (X i).model (g i)}
    (w : ∀ i, (u i).CompatibleEvaluation (v i)) :
    (q.subst r u h).CompatibleEvaluation (s.subst (T := fun d => (D d).model) r v) := by
  constructor
  intro _ _ a p l t
  rw [subst_eval] at l ⊢
  apply k.eval_spec (fun i => (v i).map (fun j => a (r i j))) _ l
  intro i
  rw [weight_eval] at l
  exact (w i).eval_spec _ _ ((each _ i).trans l) (fun j => t (r i j))

end CompatibleEvaluation
end Multimap

namespace WeightedArrow
variable {I : Type} {X : I → MarkedDG}

lemma exists_weightedFamily {x y : ∀ i, (X i).model} {a : ∀ i, (X i).model.cohomology (x i) (y i)}
    (h : SingleActive a) :
    ∃ p : ∀ i, WeightedArrow (X i),
      (∑ᶠ i, (p i).weight) ≤ 1 ∧ (∀ i, (p i).Represents (BundledHom.ofHom (a i))) := by
  classical
  let c (i : I) := if HomologicalZero (a i) then 0 else 1
  have hc (i) : c i ≤ 1 := by unfold c; split <;> decide
  let p (i : I) : WeightedArrow (X i) :=
    ⟨c i, fun _ => BundledHom.ofHom (a i), fun _ z => by
      change HomologicalZero (a i); by_contra n; simp [c, n] at z⟩
  refine ⟨p, ?_, fun i => ⟨hc i, rfl⟩⟩
  change (∑ᶠ i, c i) ≤ 1
  by_cases b : ∀ i, HomologicalZero (a i)
  · simp [c, b]
  push Not at b
  obtain ⟨i, n⟩ := b
  rw [finsum_eq_single _ i]
  · exact hc i
  intro j ne
  have hj : HomologicalZero (a j) := by_contradiction (fun nj => ne (h nj n))
  simp [c, hj]

end WeightedArrow

end

end OAI.CategoryTheory.DG

/-! An operation in `MarkedDG` acts on H (`mapOnHom`, here equipped with laws as
`gradedOperation`). -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open BigradedDG.Morita.BundledCategory BigradedDG.Morita.BundledCategory.Multimap

attribute [local irreducible] Cochain.coh BigradedDG.tensor

namespace MarkedDG

variable {X Y : MarkedDG}

/-- A representative arrow over the desired object function. -/
def readdress (a : X ⟶ Y) {f} (h : a.obj = f) : Morita.QuasiFunctor X.dg Y.dg f :=
  h ▸ a.rep

lemma readdress_marked (a : X ⟶ Y) {f} (h : a.obj = f) :
    (readdress a h).markedMap = a := by
  cases h
  exact rep_marked a

end MarkedDG
namespace Multimap

variable {I : Type} [Finite I] {X : I → MarkedDG} {Y : MarkedDG}
open WeightedArrow

abbrev tensorOperation (X : I → MarkedDG) : DG.Multimap X (tensorObj X) := ⟨𝟙 _⟩

lemma CompatibleEvaluation.eq_map {q : DG.Multimap X Y} {f}
    {s t : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f}
    (h : q.CompatibleEvaluation s) (k : q.CompatibleEvaluation t)
    {x y : ∀ i, (X i).model} {a : ∀ i, (X i).model.cohomology (x i) (y i)}
    (g : SingleActive a) : s.map a = t.map a := by
  obtain ⟨p, l, d⟩ := exists_weightedFamily (X := X) g
  rw [← weight_eval q p] at l
  exact BundledHom.ofHom_inj ((h.eval_spec a p l d).unique (k.eval_spec a p l d))

lemma CompatibleEvaluation.factor {q : DG.Multimap X Y} {s : Morita.BundledCategory.Multimap
      (fun i => (X i).model) Y.model q.obj}
    (h : q.CompatibleEvaluation s)
    {x y : ∀ i, (X i).model} {a : ∀ i, (X i).model.cohomology (x i) (y i)}
    (g : SingleActive a) :
    s.map a = q.hom.modelOp.mapCohomology ((tensorOperation X).mapOnHom.map a) := by
  have k := (tensorOperation X).compatibleEvaluation.post q.hom.modelOp
  rw [show (tensorOperation X).post q.hom.modelOp.marked = q from
    Multimap.ext ((id_comp _).trans (MarkedDG.modelOp_marked q.hom))] at k
  exact h.eq_map k g

/-- Enhanced equivalence gives isomorphic action on H. -/
def EquivalentArrows.compareActions {p q : DG.Multimap X Y} {f g}
    {s : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model f}
    {t : Morita.BundledCategory.Multimap (fun i => (X i).model) Y.model g}
    (e : p.EquivalentArrows q) (h : p.CompatibleEvaluation s) (k : q.CompatibleEvaluation t) :
    PartialNatIso s t := by
  cases h.obj.symm
  cases k.obj.symm
  let d := ((MarkedDG.equivalentArrows_rep p.hom q.hom).mp e).some
  let m := CohomologyNatIso.ofDerivedIso p.hom.modelOp q.hom.modelOp d
  exact ⟨fun x => m.app (tensorObject X x), fun a ha => by
    rw [h.factor ha, k.factor ha]
    exact m.naturality _⟩

namespace Slice
variable {i : I} (q : DG.Multimap X Y) (k : FixSlots (fun j => (X j).model) i)

def side (j : I) : SupportedMap (IndexedTensor.choose (fun _ : Unit => X i)).diagram (X j) := by
  classical
  exact if h : j = i then
    Eq.mpr (congrArg (fun j => SupportedMap _ (X j)) h)
      ((IndexedTensor.choose (fun _ : Unit => X i)).var ())
  else
    .constObj _ (k.otherSlots j h).choose

omit [Finite I] in
lemma side_here : side k i = (IndexedTensor.choose (fun _ : Unit => X i)).var () := by
  unfold side; rw [dite_eq_left rfl]; rfl

omit [Finite I] in
lemma side_there (j : I) (h : j ≠ i) :
    side k j = .constObj _ (k.otherSlots j h).choose := by
  unfold side; rw [dite_eq_right h]

def specializeSlot : DG.Multimap (fun _ : Unit => X i) Y := by
  refine ofSupportedMap (q.substituteSupported (side k) ?_) ?_
  · intro j l ne
    by_cases e : j = i
    · rw [side_there k l (fun h => ne (e.trans h.symm)), SupportedMap.constObj_support]
      simp
    · rw [side_there k j e, SupportedMap.constObj_support]
      simp
  · rw [substituteSupported_support]
    apply Set.eq_univ_of_forall
    intro _
    apply Set.mem_iUnion.mpr
    exact ⟨i, by rw [side_here]; rfl⟩

universe v
lemma specializeSlot_eval (F : LaxLabels.{v} MarkedDG) (p : F.obj (X i)) :
    (specializeSlot q k).eval F (fun _ => p) =
      q.eval F (fun j => (side k j).evalLabels F (fun _ => p)) := by
  rw [specializeSlot, ofSupportedMap_eval, substituteSupported_eval]

lemma specializeSlot_single {A : Unit → MarkedDG} (r : DG.Multimap A Y) :
    specializeSlot r (.single _) = r := by
  apply ext_eval
  intro F x
  rw [specializeSlot_eval (p := x ())]
  congr 1
  funext j
  cases j
  rw [side_here, SupportedMap.var_evalLabels]

lemma action {x y} (a : (X i).model.cohomology x y) :
    BundledHom.ofHom ((specializeSlot q k).unary.map a) =
      BundledHom.ofHom (q.mapOnHom.map (k.send a)) := by
  let p := WeightedArrow.ofArrow (BundledHom.ofHom a)
  have u : Represents (laxLabels.map (specializeSlot q k).unary p)
      (BundledHom.ofHom ((specializeSlot q k).unary.map a)) := ⟨le_rfl, rfl⟩
  rw [unary_eval, specializeSlot_eval] at u
  refine u.unique (q.compatibleEvaluation.eval_spec (k.send a) _ u.choose ?_)
  intro j
  by_cases h : j = i
  · subst j
    rw [side_here, SupportedMap.var_evalLabels, k.activeSlot]
    exact ⟨le_rfl, rfl⟩
  · rw [side_there k j h, SupportedMap.constObj_evalLabels, (k.otherSlots j h).choose_spec a]
    exact labelOfObj_represents _

lemma obj : (specializeSlot q k).unary.obj = (fun x => q.obj (k.args x)) :=
  funext (fun x => congrArg BundledHom.src (action q k ((X i).model.one x)))

def arrow := MarkedDG.readdress _ (Slice.obj q k)

lemma arrow_marked : (arrow q k).markedMap = (specializeSlot q k).unary :=
  MarkedDG.readdress_marked ..

lemma arrow_h {x y} (a : (X i).model.cohomology x y) :
    (arrow q k).mapCohomology a = q.mapOnHom.map (k.send a) := by
  have e :
      BundledHom.ofHom ((arrow q k).markedMap.map a) = BundledHom.ofHom
        (q.mapOnHom.map (k.send a)) := by
    rw [arrow_marked]
    exact action ..
  exact BundledHom.ofHom_inj e

end Slice

/-- Action on H. -/
abbrev gradedOperation (q : DG.Multimap X Y) :
    GradedMultimap (fun i => (X i).model) Y.model q.obj where
  toMultimap := q.mapOnHom
  map_one x := BundledHom.ofHom_inj (CompatibleOnSupport.labelOfObj q.compatibleEvaluation.compatibleOnSupport x)
  gr_sum {x y a} _ d hd := by
    rw [← finsum_mem_univ]
    exact q.gradedOnSupport.gr a d hd
  map_mul := q.gradedOnSupport.mul
  arrow := Slice.arrow q
  arrow_h := Slice.arrow_h q

lemma gradedOperation_unary {A : Unit → MarkedDG} (q : DG.Multimap A Y) :
    q.gradedOperation.unary.marked = q.unary := by
  apply (Slice.arrow_marked q (.single _)).trans
  exact congrArg unary (Slice.specializeSlot_single q)

variable {B : Bool → MarkedDG} (q : DG.Multimap B Y)

lemma binary_action {x x' y y'}
    (a : (B false).model.cohomology x x') (b : (B true).model.cohomology y y')
      (h : HomologicalZero a ∨ HomologicalZero b) :
    BundledHom.ofHom (q.binary.map (MarkedDG.pair a b)) =
      BundledHom.ofHom (q.mapOnHom.map (x := binaryFamily x y) (y := binaryFamily x' y')
          (binaryFamily a b)) := by
  let u : ∀ i, (B i).model := binaryFamily x y
  let v : ∀ i, (B i).model := binaryFamily x' y'
  let c : ∀ i, (B i).model.cohomology (u i) (v i) := binaryFamily a b
  have g : SingleActive c := by
    rcases h with ha | hb
    · exact singleActive_at true (by rintro (_|_) n; exact ha; exact (n rfl).elim)
    · exact singleActive_at false (by rintro (_|_) n; exact (n rfl).elim; exact hb)
  obtain ⟨p, l, t⟩ := exists_weightedFamily (X := B) g
  rw [← weight_eval q] at l
  have u := q.compatibleEvaluation.eval_spec c p l t
  have e : laxLabels.map q.binary (laxLabels.pair (p false) (p true)) = q.eval laxLabels p := by
    rw [binary_eval]
    congr 1; funext i; cases i <;> rfl
  rw [← e] at u l
  have v := ((t false).pair (t true) l).map q.binary
  exact v.unique u

private lemma place_binary :
    q.binary.obj = (fun z => q.obj (binaryFamily z.1 z.2)) :=
  funext (fun z => q.binary_obj z.1 z.2)

def gradedOperationPair : q.gradedOperation.toMultimap.Binary where
  arrow := MarkedDG.readdress _ (place_binary q)
  arrow_h {x y x' y'} a b h := by
    let r := MarkedDG.readdress _ (place_binary q)
    have e : BundledHom.ofHom (r.markedMap.map (MarkedDG.pair a b)) =
        BundledHom.ofHom (q.mapOnHom.map (x := binaryFamily x y) (y := binaryFamily x' y') (binaryFamily a b)) := by
      rw [show r.markedMap = q.binary from MarkedDG.readdress_marked ..]
      exact q.binary_action a b h
    exact BundledHom.ofHom_inj e

lemma gradedOperationPair_marked : q.gradedOperationPair.arrow.markedMap = q.binary :=
  MarkedDG.readdress_marked _ (place_binary q)

end Multimap

end

end OAI.CategoryTheory.DG
