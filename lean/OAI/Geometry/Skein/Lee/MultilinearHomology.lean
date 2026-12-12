import OAI.Geometry.Skein.Khovanov.Saddle
import OAI.Geometry.Skein.Lee.ElementaryMovies
import OAI.Geometry.Skein.Lee.TensorHomology

/-!
Lists of homogeneous cycles represent tensor classes. Substitution into a disjoint union acts on
these classes one factor at a time.
-/

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open Function
open scoped Matrix

open Movie

/-- Assemble certified movie comparisons in the closed tensor calculus. -/
inductive Operation : FilteredComplex → FilteredComplex → Type 1
  | direct {X Y : FilteredComplex} (d:ℤ) (m:X.Matrices Y) : X.IsChainMap Y d m → Operation X Y
  | layout {X Y : FilteredComplex} : X.BasisIso Y → Operation X Y
  | unit (X : FilteredComplex) : Operation X X
  | film {U : ReferenceComplex} {P P' : ClosedComplex} {X Y : FilteredComplex} {q : ℤ} :
      Realization U P X → Realization U P' Y → Sequence P P' q → Operation X Y
  | comp {X Y Z : FilteredComplex} : Operation X Y → Operation Y Z → Operation X Z
  | tensor {X X' Y Y' : FilteredComplex} :
      Operation X X' → Operation Y Y' → Operation (X.tensor Y) (X'.tensor Y')

namespace Operation
variable {X X' Y Y' Z : FilteredComplex}

def deg : ∀ {X Y}, Operation X Y → ℤ
  | _,_, .direct d _ _ => d
  | _,_, .layout _ => 0
  | _,_, .unit _ => 0
  | _,_, @film _ _ _ _ _ q a b _ => a.shift + q - b.shift
  | _,_, .comp f g => deg f + deg g
  | _,_, .tensor f g => deg f + deg g

def eval (E : EventMaps) : ∀ {X Y : FilteredComplex}, Operation X Y → X.Matrices Y
  | _,_, .direct _ m _ => m
  | _,_, .layout t => t.matrix
  | _,_, .unit _ => 1
  | _,_, .film a b p => a.inBasis b.toBasisMaps (p.eval E)
  | _,_, .comp f g => eval E g * eval E f
  | _,_, .tensor f g => GradedBasis.gradedTensor 0 (eval E f) (eval E g)

theorem isMap (E : EventMaps) (u : E.Admissible) (p : Operation X Y) :
    X.IsChainMap Y p.deg (p.eval E) := by
  induction p with
  | direct _ _ h => exact h
  | layout t => exact t.isMap
  | unit => exact FilteredComplex.one _
  | film a b p => exact a.isChainMap_inBasis b (p.hom E u)
  | comp _ _ i j => exact j.mul i
  | tensor _ _ i j => exact i.tensor j

variable (E : EventMaps)

def chainMap (x : Operation X Y) : X.Chains →ₗ[ℂ] Y.Chains := X.gradedMap Y x.deg (x.eval E)

variable (u : E.Admissible)
include u

lemma comp_take (x : Operation X Y) (y : Operation Y Z) (b) :
    (x.comp y).chainMap E b = y.chainMap E (x.chainMap E b) :=
  (y.isMap E u).compose (x.isMap E u) _

lemma tensor_take (x : Operation X X') (y : Operation Y Y') (a b) :
    (x.tensor y).chainMap E (X.pair Y a b) = X'.pair Y' (x.chainMap E a) (y.chainMap E b) :=
  (x.isMap E u).pair (y.isMap E u) ..
omit u
@[simp] lemma unit_take (a : X.Chains) : (unit X).chainMap E a = a :=
  FilteredComplex.gradedMap_one ..

lemma layout_take (t : X.BasisIso Y) : (layout t).chainMap E = X.gradedMap Y 0 t.matrix := rfl

include u

def homologyMap (x : Operation X Y) : X.ChainsModBoundaries →ₗ[ℂ] Y.ChainsModBoundaries :=
  (x.isMap E u).map

lemma map_cls (x : Operation X Y) (b : X.Chains) :
    x.homologyMap E u (X.cls b) = Y.cls (x.chainMap E b) :=
  (x.isMap E u).map_cls ..

lemma map_mem_homology (x : Operation X Y) {t z} (v : z ∈ X.homology t) :
    x.homologyMap E u z ∈ Y.homology (t + quantumShift x.deg) := by
  obtain ⟨a, b, rfl⟩ := X.mem_homology_iff.mp v; rw [map_cls]; exact
    Y.mem_homology_iff.mpr ⟨_, (x.isMap E u).cycle b, rfl⟩

omit u in
def Homotopic (x y : Operation X Y) : Prop := ∀E, E.Admissible →
    x.deg = y.deg ∧ X.Homotopic Y x.deg (x.eval E) (y.eval E)

lemma Homotopic.valid {x y : Operation X Y} (z : x.Homotopic y) :
   x.deg = y.deg ∧ X.Homotopic Y x.deg (x.eval E) (y.eval E) := z E u

lemma Homotopic.eq_homologyClass {x y : Operation X Y} (z : x.Homotopic y) (b : X.Chains)
    (c : X.differential b = 0) :
    Y.cls (x.chainMap E b) = Y.cls (y.chainMap E b) := by
  obtain ⟨p, z⟩ := z E u
  unfold chainMap; have v := z.cls c; rwa [← p]

def SurjectiveOnHomology (x : Operation X Y) : Prop :=
  ∀E, (u : E.Admissible)→∀ {t z}, z ∈ Y.homology t →
    ∃ a ∈ X.homology (t-quantumShift x.deg), x.homologyMap E u a = z

end Operation

end

/-! ## Sending through disjoint unions -/

end OAI.Geometry.Skein.Lee.Khovanov

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section
open scoped BigOperators

variable {ι : Type} (f : ι→ FilteredComplex)

/-- Right associated with trailing unit. -/
@[reducible] def tensorList : List ι → FilteredComplex
 | []=>FilteredComplex.unitComplex
 | a::l => (f a).tensor (tensorList l)

variable {f} {l m n : List ι} {a : ι}

/-- List of homogeneous cycle inputs. -/
structure CycleInput (f : ι→FilteredComplex) (a : ι) where
  degree : Bidegree
  vector : (f a).Chains
  isCycle : (f a).Cycle degree vector

inductive CycleList (f : ι → FilteredComplex) : List ι → Type where
 | nil : CycleList f []
 | cons {l : List ι} {a : ι} (x : CycleInput f a) (r : CycleList f l) : CycleList f (a::l)

namespace CycleList

def app (y : CycleList f m) : {l : List ι}→ CycleList f l → CycleList f (l ++ m)
 | [], .nil => y
 | _::_, .cons x r => cons x (app y r)

def concat (a : CycleList f l) (b : CycleList f m) := app b a

@[simp] lemma cat_cons (x : CycleInput f a) (u : CycleList f l) (y : CycleList f m) :
    concat (cons x u) y = cons x (concat u y) := rfl

def grade : {l : List ι}→ CycleList f l→ Bidegree
  | _, nil => 0
  | _, cons x r => x.degree + grade r

def tensorVector : {l : List ι}→ CycleList f l→ (tensorList f l).Chains
  | _, nil => FilteredComplex.vacuum
  | a::l, cons x r => FilteredComplex.pair (f a) (tensorList f l) x.vector (tensorVector r)

theorem isCycle (x : CycleList f l) : (tensorList f l).Cycle x.grade x.tensorVector := by
  induction x with
  | nil => exact FilteredComplex.vacuum_isCycle
  | cons x _ w => exact x.isCycle.pair w

end CycleList
namespace CycleInput

def move {b} (E : Movie.EventMaps) (g : E.Admissible)
    (h : Operation (f a) (f b)) (x : CycleInput f a) :
    CycleInput f b :=
  ⟨x.degree+quantumShift h.deg, h.chainMap E x.vector, (h.isMap E g).cycle x.isCycle⟩

def applyList {b} (E : Movie.EventMaps) (g : E.Admissible)
    (h : Operation (tensorList f l) (f b)) (x : CycleList f l) : CycleInput f b :=
  ⟨x.grade+quantumShift h.deg, h.chainMap E x.tensorVector, (h.isMap E g).cycle x.isCycle⟩

end CycleInput
namespace Operation

variable (f)

def prependIdentities : (m : List ι) → Operation (tensorList f l) (tensorList f n) →
                  Operation (tensorList f (m++l)) (tensorList f (m++n))
 | [], q => q
 | b::r,q => tensor (unit (f b)) (prependIdentities r q)

@[simp] lemma behind_deg (m : List ι) (z : Operation (tensorList f l) (tensorList f n)) :
    (prependIdentities f m z).deg = z.deg := by
  induction m <;> simp_all [prependIdentities, deg]

def rotate (a b : ι) (l) :
    Operation (tensorList f (a::b::l)) (tensorList f (b::a::l)) :=
  (layout (FilteredComplex.BasisIso.assoc _ _ _).symm).comp <|
    ((layout (FilteredComplex.BasisIso.exchange (f a) (f b))).tensor (.unit (tensorList f l))).comp <|
      (layout (FilteredComplex.BasisIso.assoc _ _ _))

def splitList (m : List ι) : (l : List ι)→ Operation (tensorList f (l++m))
                          ((tensorList f l).tensor (tensorList f m))
 | [] => layout (FilteredComplex.BasisIso.left _).symm
 | a::l => ((unit (f a)).tensor (splitList m l)).comp
     (layout (FilteredComplex.BasisIso.assoc _ _ _).symm)

@[simp] lemma halve_deg (l m) : (splitList f m l).deg = 0 := by
  induction l <;> simp_all [splitList, deg]

def plug (p r) {k : ι} (x : Operation (tensorList f l) (f k)) :
    Operation (tensorList f (p++(l++r))) (tensorList f (p++k::r)) :=
  prependIdentities f p ((splitList f r l).comp <| x.tensor (unit (tensorList f r)))

@[simp] lemma plug_deg (p r) {k} (x : Operation (tensorList f l) (f k)) :
    (plug f p r x).deg=x.deg := by simp [plug,deg]

variable (E : Movie.EventMaps) (u : E.Admissible)
include u
open CycleList

private theorem send_back {k : ℂ} (x : CycleList f l) (y : CycleList f n)
    (q : Operation (tensorList f l) (tensorList f n)) (t : q.chainMap E x.tensorVector =
        k • y.tensorVector)
    (w : CycleList f m) :
    (prependIdentities f m q).chainMap E (concat w x).tensorVector =
      k • (concat w y).tensorVector := by
  induction w with
  | nil => exact t
  | cons a b ih =>
    erw [cat_cons, CycleList.tensorVector.eq_2, prependIdentities, tensor_take _ u, cat_cons, ih,
        unit_take, FilteredComplex.pair_smulR]
    rfl

lemma flip_action {b} (w : CycleList f m) (x : CycleInput f a) (y : CycleInput f b)
    (z : CycleList f l) :
    (prependIdentities f m (rotate f a b l)).chainMap E
      (concat w (cons x (cons y z))).tensorVector =
      Complexes.χ (x.degree.1 * y.degree.1) • (concat w (cons y (cons x z))).tensorVector := by
  refine send_back _ _ u _ _ _ ?_ _
  simp only [tensorVector]
  rw [rotate, comp_take _ u, comp_take _ u, layout_take, layout_take,
      FilteredComplex.BasisIso.assoc_rev, tensor_take E u,
    layout_take, FilteredComplex.BasisIso.exchange_pair _ _ x.isCycle.1 y.isCycle.1, unit_take, FilteredComplex.pair_smulL,
    map_smul]
  exact congrArg _ (FilteredComplex.BasisIso.assoc_pair ..)

lemma split_action (x : CycleList f l) (y : CycleList f m) :
    (splitList f m l).chainMap E (x.concat y).tensorVector = FilteredComplex.pair _ _ x.tensorVector
      y.tensorVector := by
  induction x with
  | nil => exact FilteredComplex.BasisIso.left_rev ..
  | cons x b ih =>
    erw [cat_cons, tensorVector.eq_2]
    rw [splitList]
    erw [comp_take E u]
    refine Eq.trans (congrArg (DFunLike.coe _) (tensor_take E u (unit _) _ _ _)) ?_
    rw [unit_take, ih]
    exact FilteredComplex.BasisIso.assoc_rev ..

lemma plug_action {r : List ι}
    (h : Operation (tensorList f l) (f a)) (i : CycleList f m) (x : CycleList f l)
      (w : CycleList f r) :
    (plug f m r h).chainMap E (i.concat (x.concat w)).tensorVector =
        (i.concat (cons (CycleInput.applyList E u h x) w)).tensorVector := by
  suffices t : ((splitList f r l).comp
      (h.tensor (unit (tensorList f r)))).chainMap E (x.concat w).tensorVector =
    (cons (CycleInput.applyList E u h x) w).tensorVector by
    have g := send_back _ E u _ (cons (CycleInput.applyList E u h x) w) _
      (t.trans (one_smul ℂ _).symm) i
    rw [one_smul] at g; exact g
  rw [comp_take E u, split_action _ E u, tensor_take E u, unit_take]
  rfl

end Operation

end

end OAI.Geometry.Skein.Lee.Khovanov

namespace OAI.Geometry.Skein.Lee.Khovanov

noncomputable section

namespace FilteredComplex
variable (X : FilteredComplex) (t : Bidegree)

/-- Convenience linear section. -/
private theorem exists_lift :
    ∃ s : X.homology t →ₗ[ℂ] X.Chains,
      ∀ x, X.Cycle t (s x) ∧ X.cls (s x) = x.val := by
  let f : X.cycles t→ₗ[ℂ]X.homology t :=
    (X.cls.domRestrict _).codRestrict _ (fun x => X.mem_homology_iff.mpr ⟨x.val, x.prop, rfl⟩)
  have e : Function.Surjective f := by
    intro x; obtain ⟨y, i, e⟩ := X.mem_homology_iff.mp x.prop; exact ⟨⟨_, i⟩, Subtype.ext e⟩
  obtain ⟨v, u⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr e)
  exact ⟨(X.cycles t).subtype.comp v, fun x => ⟨(v x).prop, congrArg Subtype.val
        (LinearMap.congr_fun u x)⟩⟩

def cycleRep := Classical.choose (exists_lift X t)

lemma isCycle_cycleRep (x) : X.Cycle t (cycleRep X t x) :=
  ((exists_lift X t).choose_spec x).1

lemma cycleRep_class (x) : X.cls (cycleRep X t x) = x.val :=
  ((exists_lift X t).choose_spec x).2

end FilteredComplex

variable {ι : Type} {n : ℕ} {f : ι→FilteredComplex} {b : Fin n→ι} {l : List ι}
namespace CycleInput
variable {i : ι}

def homologyClass (x : CycleInput f i) : (f i).homology x.degree :=
  ⟨_, (f i).mem_homology_iff.mpr ⟨_, x.isCycle, rfl⟩⟩

def entry (x : CycleInput f i) : (t : Bidegree) × (f i).homology t :=
  ⟨_, x.homologyClass⟩

lemma eq {i} {p q : CycleInput f i} (e : p.entry = q.entry) :
    p.degree = q.degree ∧ (f i).cls p.vector = (f i).cls q.vector :=
  ⟨congrArg Sigma.fst e, congrArg (fun x => (Sigma.snd x).val) e⟩

end CycleInput

structure Entry (f : ι→FilteredComplex) where
  i : ι
  label : (t : Bidegree) × (f i).homology t

namespace CycleList

def entries : ∀ {l}, CycleList f l → List (Entry f)
 | _,nil=>[]
 | i::_, cons x r => .mk i x.entry :: entries r

@[simp] lemma entries_cons {i} (a : CycleInput f i) (x : CycleList f l) :
    entries (cons a x) = .mk i a.entry :: x.entries := rfl

@[simp] lemma entries_concat {m} (x : CycleList f l) (y : CycleList f m) :
    (concat x y).entries = x.entries++y.entries := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih]

theorem sum_degrees (x : CycleList f l) :
    (x.entries.map fun p => p.label.1).sum = x.grade := by
  induction x <;> simp [entries, grade, CycleInput.entry, *]

lemma eq_class {x y : CycleList f l} (h : x.entries = y.entries) :
    (tensorList f l).cls x.tensorVector = (tensorList f l).cls y.tensorVector := by
  induction x with
  | nil => cases y; rfl
  | @cons l i p x ih =>
    cases y; rename_i q y
    rw [entries_cons, entries_cons, List.cons.injEq, Entry.mk.injEq] at h
    obtain ⟨t, k⟩ := CycleInput.eq (eq_of_heq h.1.2)
    exact (FilteredComplex.pair_cls_homotopicL p.isCycle (t.symm ▸ q.isCycle) k x.isCycle).trans
      (FilteredComplex.pair_cls_homotopicR q.isCycle (ih h.2))

def ofFamily {j : Fin n →Bidegree} (x : ∀ i, (f (b i)).homology (j i)) :
    List (Entry f) :=
  List.ofFn fun i => ⟨b i, j i, x i⟩

def Default : ∀ {l}, CycleList f l→Prop
  | _,nil=>True
  | i::_,cons x y=> x.vector= (f i).cycleRep x.degree x.homologyClass ∧ Default y

lemma ext_v {x y : CycleList f l} (a : x.Default) (e : y.Default) (t : x.entries = y.entries) :
    x.tensorVector = y.tensorVector := by
  induction x with
  | nil => cases y; rfl
  | cons x l ih =>
    cases y; rename_i p q
    rw [entries_cons, entries_cons, List.cons.injEq, Entry.mk.injEq] at t
    have d : x.entry = p.entry := eq_of_heq t.1.2
    have h := congrArg (fun w => FilteredComplex.cycleRep _ _ w.snd) d
    rw [Default] at a e
    dsimp only [CycleInput.entry] at h
    rw [tensorVector, tensorVector, show x.vector = p.vector from a.1.trans (h.trans e.1.symm),
        ih a.2 e.2 t.2]

theorem existsList (z : List (Entry f)) :
    ∃ x : CycleList f (z.map Entry.i), x.entries = z ∧ x.Default := by
  induction z with
  | nil => exact ⟨nil,rfl,trivial⟩
  | cons z l ih =>
    obtain ⟨x, t, a⟩ := ih
    obtain ⟨i, j, m⟩ := z
    let p := (⟨j, _, (f i).isCycle_cycleRep j m⟩ : CycleInput f i)
    have e : p.homologyClass = m := Subtype.ext ((f i).cycleRep_class j m)
    refine ⟨cons p x, ?_, ?_⟩
    · erw [entries_cons, t]; rw [CycleInput.entry, e]
    · have : Default (cons p x) :=
        ⟨by rw [e], a⟩
      exact this

theorem existsPi {j : Fin n →Bidegree} (x : ∀ i, (f (b i)).homology (j i)) :
    ∃ y : CycleList f (List.ofFn b), y.entries = ofFamily x ∧ y.Default := by
  have v := existsList (ofFamily x)
  rwa [show (ofFamily x).map Entry.i = List.ofFn b by simp [ofFamily, List.map_ofFn]; rfl] at v

def chooseCycles {j : Fin n →Bidegree} (x : ∀ i, (f (b i)).homology (j i)) :=
  Classical.choose (existsPi x)

theorem entries_chooseCycles {j : Fin n →Bidegree} (x : ∀ i, (f (b i)).homology (j i)) :
    (chooseCycles x).entries = ofFamily x := (Classical.choose_spec (existsPi x)).1

variable (f)

def shift {m l : List ι} (p : l = m) : (tensorList f l).Chains →ₗ[ℂ](tensorList f m).Chains :=
  p ▸ LinearMap.id

def tensorRepresentative {b : Fin n→ι} {j : Fin n→Bidegree}
    (x : ∀ i, (f (b i)).homology (j i)) :=
    (chooseCycles x).tensorVector

lemma tensorRepresentative_eq {j : Fin n→Bidegree} {x : ∀ i, (f (b i)).homology (j i)}
    {r : List ι} (k : r = List.ofFn b) (w : CycleList f r)
    (v : w.entries = ofFamily x) (e : w.Default) :
    tensorRepresentative f x = shift f k w.tensorVector := by
  subst r
  exact ext_v (Classical.choose_spec (existsPi x)).2 e ((entries_chooseCycles x).trans v.symm)

lemma tensorRepresentative_cons {b : Fin (n+1)→ι} {j : Fin (n+1)→Bidegree}
    (x : ∀ i, (f (b i)).homology (j i)) :
    tensorRepresentative f x = shift f (List.ofFn_succ (f := b)).symm
      (FilteredComplex.pair _ _ ((f _).cycleRep _ (x 0)) (tensorRepresentative f
            (fun i => x i.succ))) := by
  let p : CycleInput f (b 0) := ⟨_, _, (f (b 0)).isCycle_cycleRep (j 0) (x 0)⟩
  have y : p.homologyClass = x 0 := Subtype.ext ((f _).cycleRep_class _ _)
  let tail : ∀ i : Fin n, _ := fun i => x i.succ
  exact tensorRepresentative_eq _ List.ofFn_succ.symm (cons p (chooseCycles tail))
    (by rw [entries_cons, CycleInput.entry, y, entries_chooseCycles]; unfold ofFamily; rw [List.ofFn_succ (n := n)])
    ⟨by rw [y]; try rfl, Classical.choose_spec (existsPi tail)|>.2⟩

open Function

lemma tensorRepresentative_linear {b : Fin n→ι} {j : Fin n→Bidegree}
    (x : ∀ i, (f (b i)).homology (j i)) (i) (c d : ℂ) (v w) :
    tensorRepresentative f (update x i (c • v + d • w)) = c • tensorRepresentative f
      (update x i v) +
      d • tensorRepresentative f (update x i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [tensorRepresentative_cons, tensorRepresentative_cons, tensorRepresentative_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [update_self, update_of_ne (Fin.succ_ne_zero _),
        map_add, map_smul, FilteredComplex.pair_addL, FilteredComplex.pair_smulL]
    | succ i =>
      simp only [update_of_ne (Fin.succ_ne_zero _).symm]
      have U (z) : (fun t : Fin n => update x i.succ z t.succ) =
          update (fun t : Fin n => x t.succ) i z := by
        ext t
        by_cases h : t = i; subst t; simp
        rw [update_of_ne (fun e => h (Fin.succ_injective _ e)), update_of_ne h]
      simp only [U, ih, map_add, map_smul, FilteredComplex.pair_addR, FilteredComplex.pair_smulR]

def tensorCycles (b : Fin n→ι) (j : Fin n→Bidegree) :
    MultilinearMap ℂ (fun i => (f (b i)).homology (j i))
      (tensorList f (List.ofFn b)).Chains where
 toFun := tensorRepresentative f
 map_update_add' x i a b := by
   rename_i o
   rw [Subsingleton.elim o (instDecidableEqFin _)]
   simpa using tensorRepresentative_linear f x i 1 1 a b
 map_update_smul' x i c a := by
   rename_i o
   rw [Subsingleton.elim o (instDecidableEqFin _)]
   simpa using tensorRepresentative_linear f x i c 0 a a

lemma tensorCycles_isCycle {b : Fin n→ι} {j : Fin n→Bidegree}
    (x : ∀ i, (f (b i)).homology (j i)) :
    (tensorList f (List.ofFn b)).Cycle (∑ i, j i) (tensorCycles f b j x) :=
  (show ∑ i, j i = (chooseCycles x).grade by
    rw [← sum_degrees, entries_chooseCycles, ofFamily, List.map_ofFn, List.sum_ofFn]
    rfl) ▸ (chooseCycles x).isCycle

end CycleList

end

end OAI.Geometry.Skein.Lee.Khovanov

namespace OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex

noncomputable section
open Function

variable {X : FilteredComplex} (Y : FilteredComplex) {x : X.Chains} {p}

/-- Descent of tensoring with cycle. -/
def tensorClass (v : X.Cycle p x) : Y.ChainsModBoundaries →ₗ[ℂ] (X.tensor Y).ChainsModBoundaries :=
  Submodule.liftQ _
    ((X.tensor Y).cls.comp
       (show Y.Chains →ₗ[ℂ] _ from
       { toFun := FilteredComplex.pair X Y x
         map_add' := pair_addR _ _ _
         map_smul' := fun c => pair_smulR X Y c x }))
    (fun _ e => pair_cls_zeroR v (Submodule.Quotient.mk_eq_zero _|>.mpr e))

variable {ι : Type} (f : ι→FilteredComplex)
open CycleInput CycleList

theorem listSpan (l : List ι)
    {t : Bidegree} {S : Submodule ℂ (tensorList f l).ChainsModBoundaries}
    (e : ∀ x : CycleList f l, x.grade = t → (tensorList f l).cls x.tensorVector ∈ S) :
    (tensorList f l).homology t ≤ S := by
  induction l generalizing t with
  | nil =>
    intro y h; obtain ⟨x, v, rfl⟩ := (tensorList f []).mem_homology_iff.mp h
    by_cases j : 0 = t; swap
    · have := funext (fun a => v.1 a j); rw [show x = 0 from this, map_zero]; exact S.zero_mem
    have u : x = x () • vacuum := by ext ⟨⟩; simp [vacuum]
    rw (occs := .pos [1]) [u]
    rw [map_smul]
    exact S.smul_mem _ (e .nil j)
  | cons a l ih =>
    apply span_pairs
    intro p q x y v w d
    obtain rfl := d
    refine ih (t := q) (S := S.comap (tensorClass _ v)) ?_
      (show (tensorList f l).cls y ∈ _ from (tensorList f l).mem_homology_iff.mpr ⟨_, w, rfl⟩)
    intro y u
    exact e (.cons ⟨_, _, v⟩ y) (congrArg (p+·) u)

end

end OAI.Geometry.Skein.Lee.Khovanov.FilteredComplex
