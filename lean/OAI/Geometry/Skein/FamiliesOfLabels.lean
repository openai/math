import OAI.CategoryTheory.DG.Specialization
import OAI.Geometry.Skein.CompositionEnhancement

/-!
Families of labels detect equality of supported operations and record pointwise isomorphisms.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

namespace CategoryTheory.DG.MarkedDG

lemma empty_ext {X Y : MarkedDG} (h : IsEmpty X.Obj) (f g : X ⟶ Y) : f = g := by
  induction f using induction with | named f F =>
  induction g using induction with | named g G =>
  obtain rfl : f = g := Subsingleton.elim _ _
  rw [marked_eq]
  have m : BigradedDG.Morita.BimoduleMap F.bimodule G.bimodule :=
    ⟨⟨fun _ i => isEmptyElim i, ?_, ?_⟩⟩
  · exact ⟨⟨m.toDerivedIso (fun i => isEmptyElim i), fun i => isEmptyElim i⟩⟩
  all_goals intros; exfalso; exact h.false (by assumption)

lemma empty_comparison {X Y : MarkedDG} (h : IsEmpty X.Obj) (f g : X ⟶ Y) (p) :
    Comparison f g p := by
  rw [show p = 1 from Subsingleton.elim _ _, comparison_one]
  exact empty_ext h f g

end CategoryTheory.DG.MarkedDG

namespace CategoryTheory.DG.SubsetDiagram

open MarkedDG

variable {I : Type}
variable (R : SubsetDiagram I MarkedDG) (x : (R.obj Set.univ).Obj)

private lemma complements (s : Set I) : DisjointUnion Set.univ s sᶜ :=
  ⟨disjoint_compl_right, Set.union_compl_self _⟩

private def projectObj (s : Set I) : (R.obj s).Obj :=
  ((R.decompose (complements s)).obj x).1

private lemma projectObj_left {s a b : Set I} (p : DisjointUnion s a b) :
    ((R.decompose p).obj (R.projectObj x s)).1 = R.projectObj x a := by
  have q : DisjointUnion aᶜ b sᶜ := by
    have := Set.disjoint_left.mp p.disj
    rw [← p.union_eq]
    constructor
    · exact disjoint_compl_right.mono_left Set.subset_union_right
    · ext i
      specialize this (a := i)
      simp; tauto
  exact congrArg (fun f => (f.obj x).1)
    (R.decompose_coassoc (complements s) (complements a) p q)

def inputOfObj : objectLabels.Input R where
  get := R.projectObj x
  unit := rfl
  decompose {s a b} p := by
    apply Prod.ext (R.projectObj_left x p)
    have t := R.projectObj_left x p.flip
    rw [R.decompose_flip] at t
    exact t

lemma get_surjective (h : R.Strong) (ne : Nonempty (objectLabels.Input R))
    (s) : Function.Surjective (fun y : objectLabels.Input R => y.get s) := by
  intro j
  have := h (complements s)
  obtain ⟨y⟩ := ne

  let k := (j, y.get sᶜ)
  let e := asIso (R.decompose (complements s))
  exact ⟨R.inputOfObj (e.inv.obj k), congrArg (fun f => (f.obj k).1) e.inv_hom_id⟩

end CategoryTheory.DG.SubsetDiagram

namespace Geometry.Skein.DiskEnhancement

open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowUnit

structure LabelFamily extends LaxLabels.{1} MarkedDG where
  Parameters : Type
  live : Nonempty Parameters
  valueAt {X} (a : obj X) (i : Parameters) : X.Obj
  valueAt_map {X Y} (f : X ⟶ Y) (a : obj X) (i) : valueAt (map f a) i = f.obj (valueAt a i)
  valueAt_pair {X Y} (a : obj X) (b : obj Y) (i) :
    valueAt (pair a b) i = (valueAt a i, valueAt b i)
  RelatedBy {X} (a b : obj X) (p : Parameters → ArrowUnit X.dg) : Prop
  onNames {X} {a b : obj X} {p} : RelatedBy a b p → ∀ i, RepresentsIso (valueAt a i) (valueAt b i) (p i)
  one {X} {a b : obj X} : RelatedBy a b 1 ↔ a = b
  symm {X} {a b : obj X} {p} : RelatedBy a b p → RelatedBy b a p⁻¹
  trans {X} {a b c : obj X} {p q} : RelatedBy a b p → RelatedBy b c q → RelatedBy a c (p * q)
  post {X Y} (f : X ⟶ Y) {a b : obj X} {p} :
    RelatedBy a b p → RelatedBy (map f a) (map f b) (fun i => f.arrowUnit (p i))
  tensor {X Y} {a b : obj X} {c d : obj Y} {p q} :
    RelatedBy a b p → RelatedBy c d q →
      RelatedBy (pair a c) (pair b d) (fun i => tensorCode (valueAt a i) (valueAt c i) (p i) (q i))
  eval {X Y} {f g : X ⟶ Y} {p} :
    Comparison f g p → ∀ a, RelatedBy (map f a) (map g a) (fun i => p (valueAt a i))

  reflect {X Y} {f : X ⟶ Y} (ff : QuasiFullyFaithful f) {a b : obj X} :
    (∀ i, valueAt a i = valueAt b i) → map f a = map f b → a = b

namespace LabelFamily

variable {I : Type} {X Y : MarkedDG}

lemma valueAt_lit (F : LabelFamily) (x : X.Obj) (i) :
    F.valueAt (labelOfObj F.toLaxLabels x) i = x := by
  rw [labelOfObj, F.valueAt_map]; rfl

lemma valueAt_pureLabel (F : LabelFamily) (x : X.Obj) (i) : F.valueAt (F.labelOfObj x) i = x :=
  F.valueAt_lit x i

namespace Table

variable (R : SubsetDiagram I MarkedDG)

abbrev Δ := objectLabels.Input R

open OAI.CategoryTheory.DG.SupportedMap

structure ModelObject (X : MarkedDG) where
  table : R.partialLabel.obj X
  g : Δ R → X.Obj
  ok (q : SupportedMap R X) (e : table = q.partialLabel) (i) : g i = q.eval i

variable {R}

lemma ext {a b : ModelObject R X} (t : a.table = b.table) (g : ∀ i, a.g i = b.g i) : a = b := by
  cases a; cases b; congr; exact funext g

def ofSupportedMap (q : SupportedMap R X) : ModelObject R X :=
  ⟨q.partialLabel, q.eval, fun r e => by obtain rfl := (partialLabel_inj q r).mp e; intro; rfl⟩

def run (f : X ⟶ Y) (a : ModelObject R X) : ModelObject R Y :=
  ⟨R.partialLabel.map f a.table, fun i => f.obj (a.g i), by
    intro q e i
    induction h : a.table using partialLabel_cases with
    | dead => rw [h,SubsetDiagram.map_noneLabel] at e; exact (q.noneLabel_ne_partialLabel e).elim
    | alive r =>
      rw [h, partialLabel_map, partialLabel_inj] at e
      rw [← e, post_eval, a.ok r h]
      rfl⟩

def zip (a : ModelObject R X) (b : ModelObject R Y) : ModelObject R (X ⊗ Y) :=
  ⟨R.partialLabel.pair a.table b.table, fun i => (a.g i, b.g i), by
    intro q e i
    induction h : a.table using partialLabel_cases with
    | dead => rw [h] at e; exact (q.noneLabel_ne_partialLabel e).elim
    | alive r =>
      induction k : b.table using partialLabel_cases with
      | dead => simp [k] at e
      | alive s =>
        rw [h, k] at e
        by_cases d : Disjoint r.support s.support
        · rw [partialLabel_pair _ _ d, partialLabel_inj] at e
          rw [← e, pair_eval, a.ok r h, b.ok s k]
          rfl
        · simp [partialLabel_pair_noneLabel _ _ d] at e⟩

variable (R)

def laxLabels : LaxLabels.{1} MarkedDG where
  obj := ModelObject R
  map := run
  pair := zip
  unit := ofSupportedMap (SupportedMap.unit R)
  map_id _ := Table.ext (R.partialLabel.map_id _) (fun _ => rfl)
  map_comp _ _ _ := Table.ext (R.partialLabel.map_comp ..) (fun _ => rfl)
  map_tensor _ _ _ _ := Table.ext (R.partialLabel.map_tensor ..) (fun _ => rfl)

  left _ := Table.ext (R.partialLabel.left _) (fun _ => rfl)
  right _ := Table.ext (R.partialLabel.right _) (fun _ => rfl)
  flip _ _ := Table.ext (R.partialLabel.flip ..) (fun _ => rfl)
  assoc _ _ _ := Table.ext (R.partialLabel.assoc ..) (fun _ => rfl)

def universalLabels : (laxLabels R).Input R where
  get s := ofSupportedMap (var R s)
  unit := Table.ext R.generic.unit (fun _ => rfl)
  decompose p := Table.ext (R.generic.decompose p) (fun i => i.decompose p)

variable {R}

def tableOfMap {s : Set I} (f : R.obj s ⟶ X) :=
  (SupportedMap.mk s f).partialLabel

inductive Match (p : Δ R → ArrowUnit X.dg) :
    R.partialLabel.obj X → R.partialLabel.obj X → Prop where
| dead : Match p (R.noneLabel X) (R.noneLabel X)
| live {s : Set I} {f g : R.obj s ⟶ X} {t}
    (v : Comparison f g t) (h : ∀ i, p i = t (i.get s)) : Match p (tableOfMap f) (tableOfMap g)

variable {p q : Δ R → ArrowUnit X.dg} {a b c : R.partialLabel.obj X}

lemma Match.symm (h : Match p a b) : Match p⁻¹ b a := by
  cases h with
  | dead => exact .dead
  | live v e => exact .live v.symm (fun i => congrArg Inv.inv (e i))

lemma Match.trans' (h : Match p a b)
    (d) (k : Match q d c) (e : b = d) : Match (p*q) a c := by
  cases h with
  | dead => cases k with
    | dead => exact .dead
    | live => simp [tableOfMap] at e
  | live v r => cases k with
    | dead => simp [tableOfMap] at e
    | live w u =>
      rw [tableOfMap, tableOfMap, partialLabel_inj] at e
      cases e
      exact .live (v.trans w) (by simp [r, u])

lemma Match.post (f : X ⟶ Y) (h : Match p a b) :
    Match (fun i => f.arrowUnit (p i)) (R.partialLabel.map f a) (R.partialLabel.map f b) := by
  cases h with
  | dead => exact .dead
  | live v e => exact .live (v.post f) (fun i => congrArg f.arrowUnit (e i))

lemma Match.tensor {l r : R.partialLabel.obj Y} {t : Δ R → ArrowUnit Y.dg}
    (h : Match p a b) (k : Match t l r)
    (x : Δ R → X.Obj) (y : Δ R → Y.Obj)
    (hx : ∀ u : SupportedMap R X, a = u.partialLabel → ∀ i, x i = u.eval i)
    (hy : ∀ u : SupportedMap R Y, l = u.partialLabel → ∀ i, y i = u.eval i) :
    Match (fun i => tensorCode (x i) (y i) (p i) (t i))
      (R.partialLabel.pair a l) (R.partialLabel.pair b r) := by
  cases h with
  | dead => exact .dead
  | @live s f g _ v e =>
    cases k with
    | dead => rw [SubsetDiagram.pair_noneLabel,SubsetDiagram.pair_noneLabel]; exact .dead
    | @live u j m _ w e' =>
      unfold tableOfMap
      by_cases d : Disjoint s u
      · have cut : DisjointUnion _ s u := ⟨d, rfl⟩
        rw [partialLabel_pair _ _ d, partialLabel_pair _ _ d]
        apply Match.live ((v.tensor w).pre (R.decompose cut))

        intro i
        have cut' : (R.decompose cut).obj (i.get _) = (i.get s, i.get u) := i.decompose cut
        rw [cut', e, e', hx ⟨s, f⟩ rfl, hy ⟨u, j⟩ rfl]
        rfl
      · rw [partialLabel_pair_noneLabel _ _ d, partialLabel_pair_noneLabel _ _ d]
        exact .dead

lemma Match.eval {f g : X ⟶ Y} {t} (v : Comparison f g t) (m : ModelObject R X) :
    Match (fun i => t (m.g i)) (R.partialLabel.map f m.table) (R.partialLabel.map g m.table) := by
  induction e : m.table using partialLabel_cases with
  | dead => exact .dead
  | alive u => exact .live (v.pre u.map) fun i => congrArg t (m.ok u e i)

variable (h : R.Strong) (ne : Nonempty (Δ R))
include h ne

lemma match_one : Match 1 a b ↔ a = b := by
  constructor
  · intro e
    cases e with
    | dead => rfl
    | @live s f g t v r =>
      apply congrArg tableOfMap
      rw [← comparison_one]
      exact v.congr fun j => by
        obtain ⟨i, rfl⟩ := R.get_surjective h ne s j
        exact (r i).symm
  · rintro rfl
    induction a using partialLabel_cases with
    | dead => exact .dead
    | alive u => cases u; exact .live (Comparison.refl _) (fun _ => rfl)

lemma reflect {f : X ⟶ Y} (ff : QuasiFullyFaithful f) {z w : ModelObject R X}
    (eg : ∀ i, z.g i = w.g i) (er : run f z = run f w) : z = w := by
  refine Table.ext ?_ eg
  have e : R.partialLabel.map f z.table = R.partialLabel.map f w.table :=
    congrArg ModelObject.table er
  induction ez : z.table using partialLabel_cases <;>
    induction ew : w.table using partialLabel_cases
  case alive.alive u v =>
    rw [ez, ew, partialLabel_map, partialLabel_map, partialLabel_inj] at e
    obtain ⟨s, j⟩ := u
    obtain ⟨s', k⟩ := v
    obtain rfl : s = s' := congrArg SupportedMap.support e
    have e' : j ≫ f = k ≫ f := by simpa [SupportedMap.post] using e
    have o (i : (R.obj s).Obj) : j.obj i = k.obj i := by
      obtain ⟨d, rfl⟩ := R.get_surjective h ne s i
      exact (z.ok _ ez d).symm.trans ((eg d).trans (w.ok _ ew d))
    rw [ff.cancel o e']
  case dead.dead => rfl
  all_goals simp [ez, ew, partialLabel_map] at e

variable (R) in
def test : LabelFamily where
  toLaxLabels := laxLabels R
  Parameters := Δ R
  live := ne
  valueAt := ModelObject.g
  valueAt_map _ _ _ := rfl
  valueAt_pair _ _ _ := rfl
  RelatedBy z w t := (∀ i, RepresentsIso (z.g i) (w.g i) (t i)) ∧ Match t z.table w.table
  onNames v := v.1
  one := ⟨fun v => Table.ext ((match_one h ne).mp v.2) (fun i => representsIso_one.mp (v.1 i)), by
    rintro rfl
    exact ⟨fun _ => representsIso_one.mpr rfl, (match_one h ne).mpr rfl⟩⟩

  symm v := ⟨fun i => (v.1 i).inv, v.2.symm⟩
  trans v w := ⟨fun i => (v.1 i).mul (w.1 i), v.2.trans' _ w.2 rfl⟩
  tensor {X Y a b c d p q} v w :=
    ⟨fun i => (v.1 i).tensorCode (w.1 i), v.2.tensor w.2 _ _ a.ok c.ok⟩
  post {X Y} f {a b p} v := ⟨fun i => f.representsIso (v.1 i), v.2.post f⟩
  eval v z := ⟨fun _ => v.representsIso _, Match.eval v z⟩
  reflect := reflect h ne

lemma Match.uncover (m : Match p a b)
    {s} {f g : R.obj s ⟶ X} {t : (R.obj s).Obj → ArrowUnit X.dg}
    (ea : a = tableOfMap f) (eb : b = tableOfMap g) (e : ∀ i, p i = t (i.get s)) :
    Comparison f g t := by
  cases m with
  | dead => simp [tableOfMap] at ea
  | live v r =>
    rw [tableOfMap, tableOfMap, partialLabel_inj] at ea eb
    cases ea
    cases eb
    exact v.congr fun j => by
      obtain ⟨i, rfl⟩ := R.get_surjective h ne _ j
      exact (r i).symm.trans (e i)

end Table

variable {R : SubsetDiagram I MarkedDG}

open Table in

lemma detect_on (h : R.Strong) (ne : Nonempty (objectLabels.Input R))
    {s} {f g : R.obj s ⟶ X} {p}
    (k : ∀ (F : LabelFamily) (a : F.toLaxLabels.Input R),
      F.RelatedBy (F.map f (a.get s)) (F.map g (a.get s))
        (fun i => p (F.valueAt (a.get s) i))) :
    Comparison f g p := by
  have m := (k (test R h ne) (universalLabels R)).2
  refine m.uncover h ne ?_ ?_ (fun _ => rfl)
  · exact (SupportedMap.mk s f).eval_generic
  · exact (SupportedMap.mk s g).eval_generic

lemma detect_univ (h : R.Strong)
    {f g : R.obj Set.univ ⟶ X} {p}
    (k : ∀ (F : LabelFamily) (a : F.toLaxLabels.Input R),
      F.RelatedBy (F.map f (a.get Set.univ)) (F.map g (a.get Set.univ))
        (fun i => p (F.valueAt (a.get Set.univ) i))) :
    Comparison f g p := by
  rcases isEmpty_or_nonempty (R.obj Set.univ).Obj with e|⟨⟨x⟩⟩
  · exact empty_comparison e ..
  exact detect_on h ⟨R.inputOfObj x⟩ k

lemma supportedMap_ext (h : R.Strong) (ne : Nonempty (objectLabels.Input R))
    {q r : SupportedMap R X} (e : q.support = r.support)
    (k : ∀ (F : LabelFamily) (a : F.toLaxLabels.Input R), q.eval a = r.eval a) :
    q = r := by

  refine SupportedMap.ext e (comparison_one.mp (detect_on h ne ?_))
  intro F a
  apply F.one.mpr
  rw [← q.eval_atSupport e a, k]
  rfl

variable {Z : MarkedDG}

lemma detect_iso (h : R.Strong) (e : R.obj Set.univ ≅ Y)
    {f g : Y ⟶ X} {p}
    (k : ∀ (F : LabelFamily) (a : F.toLaxLabels.Input R),
      let b := F.map e.hom (a.get Set.univ)
      F.RelatedBy (F.map f b) (F.map g b) (fun i => p (F.valueAt b i))) :
    Comparison f g p := by
  have v : Comparison (e.hom ≫ f) (e.hom ≫ g) (fun x => p (e.hom.obj x)) := by
    apply detect_univ h
    intro F a
    simp only [LaxLabels.map_comp]
    simpa only [F.valueAt_map] using k F a
  replace v := v.pre e.inv
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at v
  exact v.congr fun i => congrArg p (congrArg (fun f => f.obj i) e.inv_hom_id)

lemma detect {f g : Y ⟶ X} {p}
    (k : ∀ (F : LabelFamily) (b : F.obj Y),
      F.RelatedBy (F.map f b) (F.map g b) (fun i => p (F.valueAt b i))) :
    Comparison f g p :=
  detect_iso (IndexedTensor.choose _).strong (Multimap.single (fun _ : Unit => Y) ()) fun F _ =>
    k F _

lemma detect_pair {f g : Y ⊗ Z ⟶ X} {p}
    (k : ∀ (F : LabelFamily) (a : F.obj Y) (b : F.obj Z),
      F.RelatedBy (F.map f (F.pair a b)) (F.map g (F.pair a b))
        (fun i => p (F.valueAt a i, F.valueAt b i))) :
    Comparison f g p := by
  let B : Bool → MarkedDG := Multimap.binaryFamily Y Z
  refine detect_iso (IndexedTensor.choose B).strong (Multimap.binaryFamilyIso B) ?_
  intro F a
  dsimp only
  rw [← (IndexedTensor.choose B).input_eta a, Multimap.binaryFamilyIso_hom_eval]
  simp only [F.valueAt_pair]
  apply k

lemma atom_ext {f g : Y ⟶ X}
    (k : ∀ (F : LabelFamily) (b : F.obj Y), F.map f b = F.map g b) : f = g :=
  comparison_one.mp (detect fun F b => F.one.mpr (k F b))

lemma pair_ext {f g : Y ⊗ Z ⟶ X}
    (k : ∀ (F : LabelFamily) (a : F.obj Y) (b : F.obj Z),
      F.map f (F.pair a b) = F.map g (F.pair a b)) :
    f = g :=
  comparison_one.mp (detect_pair fun F a b => F.one.mpr (k F a b))

variable {F : LabelFamily}

lemma RelatedBy.congr {a b : F.obj X} {p q} (v : F.RelatedBy a b p) (e : ∀ i, p i = q i) :
    F.RelatedBy a b q :=
  funext e ▸ v

lemma RelatedBy.eq {a b c : F.obj X} {p} (v : F.RelatedBy a b p) (w : F.RelatedBy a c p) :
    b = c :=
  F.one.mp ((F.trans (F.symm v) w).congr fun _ => inv_mul_cancel _)

lemma pureLabel_relatedBy (F : LabelFamily) {x y : X.Obj} {p} (s : RepresentsIso x y p) :
    F.RelatedBy (F.labelOfObj x) (F.labelOfObj y) (fun _ => p) :=
  F.eval (comparison_ground (p := fun _ => p) s) F.unit

def evalInputs (F : LabelFamily) (a : F.toLaxLabels.Input R) (i : F.Parameters) :
    objectLabels.Input R where
  get s := F.valueAt (a.get s) i
  unit := rfl
  decompose p := by rw [objectLabels_map,← F.valueAt_map,a.decompose,F.valueAt_pair]; rfl

lemma valueAt_eval (q : SupportedMap R X) (a : F.toLaxLabels.Input R) (i) :
    F.valueAt (q.eval a) i = q.eval (F.evalInputs a i) :=
  F.valueAt_map ..

variable [Finite I] {U : I → MarkedDG}

lemma evalInputs_input (B : IndexedTensor U) (a : ∀ j, F.obj (U j)) (i) :
    F.evalInputs (B.input a) i = B.input (fun j => F.valueAt (a j) i) := by
  apply B.input_ext
  intro j
  rw [← valueAt_eval]
  simp

lemma valueAt_evalLabels (q : SupportedMap (IndexedTensor.choose U).diagram X)
    (a : ∀ j, F.obj (U j)) (i) :
    F.valueAt (q.evalLabels F.toLaxLabels a) i = q.evalLabels objectLabels
      (fun j => F.valueAt (a j) i) := by
  rw [SupportedMap.evalLabels, valueAt_eval, evalInputs_input]

lemma evalLabels_ext (ne : ∀ j, Nonempty (U j).Obj)
    {q r : SupportedMap (IndexedTensor.choose U).diagram X} (e : q.support = r.support)
    (k : ∀ (F : LabelFamily) a, q.evalLabels F.toLaxLabels a = r.evalLabels F.toLaxLabels a) :
    q = r := by
  apply supportedMap_ext (IndexedTensor.choose U).strong _ e
  · intro F a
    rw [← (IndexedTensor.choose U).input_eta a]
    exact k ..
  · exact ⟨(IndexedTensor.choose U).input (fun j => Classical.choice (ne j))⟩

end LabelFamily

namespace DGModel

variable {X Y : CohomologyCat} {T : MarkedDG}

def RelatedBy (A : DGModel X) (F : LabelFamily) (a b : F.obj A.cat)
    (p : F.Parameters → ArrowUnit X.dg) : Prop :=
  F.RelatedBy a b (fun i => A.link.inv.arrowUnit (p i))

variable {A : DGModel X} {B : DGModel Y} {F : LabelFamily}

lemma LiftsComparison.eval {f g : T ⟶ A.cat} {t} (v : LiftsComparison A f g t)
    (F : LabelFamily) (a : F.obj T) :
    A.RelatedBy F (F.map f a) (F.map g a) (fun i => t (F.valueAt a i)) :=
  F.eval v a

namespace RelatedBy
variable {a b c : F.obj A.cat} {p q : F.Parameters → ArrowUnit X.dg}

lemma congr (v : A.RelatedBy F a b p) (e : ∀ i, p i = q i) : A.RelatedBy F a b q :=
  funext e ▸ v

lemma symm (v : A.RelatedBy F a b p) : A.RelatedBy F b a p⁻¹ :=
  (F.symm v).congr fun _ => (map_inv _ _).symm

lemma trans (v : A.RelatedBy F a b p) (w : A.RelatedBy F b c q) : A.RelatedBy F a c (p * q) :=
  (F.trans v w).congr fun _ => (map_mul _ _ _).symm

lemma eq (v : A.RelatedBy F a b p) (w : A.RelatedBy F a c p) : b = c :=
  LabelFamily.RelatedBy.eq v w

lemma one : A.RelatedBy F a b 1 ↔ a = b := by
  simp only [RelatedBy, Pi.one_apply, map_one]
  exact F.one

lemma onNames (v : A.RelatedBy F a b p) (i) :
    RepresentsIso (F.valueAt a i) (F.valueAt b i) (p i) := by
  have h := A.link.hom.representsIso (F.onNames v i)
  rw [A.label, ← CohomologyCat.comp_arrowUnit, A.link.inv_hom_id, CohomologyCat.id_arrowUnit] at h
  exact h

lemma post (v : A.RelatedBy F a b p) {f φ} (e : Over A B f φ) :
    B.RelatedBy F (F.map f a) (F.map f b) (fun i => φ.arrowUnit (p i)) :=
  (F.post f v).congr fun _ => e.color _

lemma pair (v : A.RelatedBy F a b p) {d e r} (w : B.RelatedBy F d e r) :
    (A.box B).RelatedBy F (F.pair a d) (F.pair b e)
      (fun i => tensorCode (F.valueAt a i) (F.valueAt d i) (p i) (r i)) := by
  refine (F.tensor v w).congr fun i => ?_
  have t := CohomologyCat.tensorHom_arrowUnit A.link.inv B.link.inv (v.onNames i) (w.onNames i)
  rw [A.label_inv, B.label_inv] at t
  exact t.symm

end RelatedBy

lemma Over.valueAt {f φ} (e : Over A B f φ) (a : F.obj A.cat) (i) :
    F.valueAt (F.map f a) i = φ.obj (F.valueAt a i) := by
  rw [F.valueAt_map, e.obj]

end DGModel
end Geometry.Skein.DiskEnhancement

end

end OAI

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped OAI.CategoryTheory.BigradedDG.Morita
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {A B C D : Morita.BundledCategory} {T : LabelFamily}

structure IndexedFamily (T : LabelFamily) (A : Morita.BundledCategory) where
  family : T.obj A.underlying.indexed
  label : T.Parameters → A
  comparisonTag : ∀ i, T.valueAt family i = label i

namespace IndexedFamily

abbrev onLabels (F : A ⥤₀ B) : A.underlying.indexed ⟶ B.underlying.indexed :=
  (Morita.toQuasiFunctor F).markedMap

open OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.DG.ArrowUnit

lemma onLabels_color (F : A ⥤₀ B) {x y} (p : A.Iso x y) :
    (onLabels F).arrowUnit (ofIso p) = ofIso (p.mapFunctor F) := by
  apply Units.ext
  rw [arrowUnit_val _ (val_ofIso p), val_ofIso]
  exact congrArg ArrowMonoid.tag ((marked_map (Morita.toQuasiFunctor F) p.val).trans
      (Morita.toQuasiFunctor_cohomology F x y p.val))

def constantLabel (T : LabelFamily) (A : Morita.BundledCategory) (x : A) : IndexedFamily T A where
  family := T.labelOfObj x
  label _ := x
  comparisonTag _ := T.valueAt_pureLabel ..

def mapFamily (F : A ⥤₀ B) (a : IndexedFamily T A) : IndexedFamily T B where
  family := T.map (onLabels F) a.family
  label i := F.obj (a.label i)
  comparisonTag i := by rw [T.valueAt_map,a.comparisonTag]; rfl

def pair (a : IndexedFamily T A) (b : IndexedFamily T B) : IndexedFamily T (A.tensorProduct B) where
  family := T.pair a.family b.family
  label i := (a.label i, b.label i)
  comparisonTag i := by rw [T.valueAt_pair,a.comparisonTag,b.comparisonTag]

def both (F : A.tensorProduct B ⥤₀ C) (a : IndexedFamily T A) (b : IndexedFamily T B) :=
  mapFamily F (IndexedFamily.pair a b)

abbrev PointwiseIso (a b : IndexedFamily T A) :=
  ∀ i, A.Iso (a.label i) (b.label i)

def Step (a b : IndexedFamily T A) (p : PointwiseIso a b) : Prop :=
  T.RelatedBy a.family b.family (fun i => ofIso (p i))

variable {a b c : IndexedFamily T A} {p : PointwiseIso a b}

namespace Step

lemma at_here (T : LabelFamily) {x y} (p : A.Iso x y) :
    Step (constantLabel T A x) (constantLabel T A y) (fun _ => p) :=
  T.pureLabel_relatedBy (X := A.underlying.indexed) (representsIso_ofIso p)

lemma refl (a : IndexedFamily T A) : Step a a (fun _ => .refl _ _) :=
  (T.one.mpr (Eq.refl a.family)).congr (fun _ => (ofIso_refl _).symm)

lemma symm (s : Step a b p) : Step b a (fun i => (p i).symm) :=
  (T.symm s).congr (fun _ => (ofIso_symm _).symm)

lemma trans {q : PointwiseIso b c} (s : Step a b p) (t : Step b c q) :
    Step a c (fun i => (p i).trans (q i)) :=
  (T.trans s t).congr (fun _ => (ofIso_trans ..).symm)

lemma congr {q} (s : Step a b p) (e : ∀ i, p i = q i) :
    Step a b q := funext e ▸ s

lemma mapFamily (F : A ⥤₀ B) (s : Step a b p) :
    Step (IndexedFamily.mapFamily F a) (IndexedFamily.mapFamily F b)
      (fun i => (p i).mapFunctor F) :=
  (T.post (onLabels F) s).congr (fun _ => onLabels_color ..)

lemma pair {c d : IndexedFamily T B} {q : PointwiseIso c d}
    (s : Step a b p) (t : Step c d q) :
    Step (IndexedFamily.pair a c) (IndexedFamily.pair b d) (fun i => (p i).tensor (q i)) :=
  (T.tensor s t).congr (fun i => by rw [a.comparisonTag, c.comparisonTag, tensorCode_ofIso])

lemma both {c d : IndexedFamily T B} {q : PointwiseIso c d}
    (F : A.tensorProduct B ⥤₀ C)
    (s : Step a b p) (t : Step c d q) :
    Step (IndexedFamily.both F a c) (IndexedFamily.both F b d)
      (fun i => Morita.CohomologyIso.onPair F (p i) (q i)) :=
  (s.pair t).mapFamily F

end Step

/-- Evaluate a layout step, given stone equations. -/
lemma path {F G : A ⥤₀ B} (η : ∀ x, B.Iso (F.obj x) (G.obj x))
    (v : Comparison (onLabels F) (onLabels G) (fun x => ofIso (η x)))
    (a : IndexedFamily T A) (l r : IndexedFamily T B)
    (α : l.family = T.map (onLabels F) a.family)
    (β : r.family = T.map (onLabels G) a.family) :
    T.RelatedBy l.family r.family (fun i => ofIso (η (a.label i))) := by
  rw [α, β]
  exact (T.eval v a.family).congr (fun i => by rw [a.comparisonTag])

end IndexedFamily

end

end OAI.Geometry.Skein.DiskEnhancement
